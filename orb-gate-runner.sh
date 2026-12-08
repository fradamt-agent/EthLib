#!/usr/bin/env bash
set -euo pipefail
repo=$1 base=$2 head=$3 topic=$4 selected=$5 pr_body=$6
export MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3
RUN_DIR=${RUN_DIR:-$HOME/gate-run-$selected}; JOB_SCRATCH=${JOB_SCRATCH:-$HOME/gate-scratch}; mkdir -p "$RUN_DIR" "$JOB_SCRATCH"
export RAYON_NUM_THREADS=2 UV_PYTHON=3.12
run() {
    local name=$1 rc=0; shift
    printf '%q ' "$@" >> "$out/commands"; printf '\n' >> "$out/commands"
    "$@" >"$out/$name.log" 2>&1 || rc=$?
    printf '%s\t%s\n' "$name" "$rc" | tee -a "$out/status.tsv"
}
gate() (
    phase=$1 expected=$2 compare=$3
    cd "$repo"
    out=$RUN_DIR/$phase
    mkdir -p "$out" .lake/packages
    test "$(git rev-parse HEAD)" = "$expected"
    git show -s --format='%H %P %T %s' > "$out/revision"
    export UV_PROJECT_ENVIRONMENT="$JOB_SCRATCH/venv-$phase"
    cp "$0" "$RUN_DIR/runner.sh"

    run layout python3 scripts/check_lean_layout.py --base "$compare" --github
    run wrap python3 scripts/check_lean_layout.py --all --rule wrap --github
    run writing python3 scripts/check_writing.py --base "$compare" --github
    commit=$expected
    if [[ $phase == head ]]; then commit=$topic; fi
    run commit-writing bash -o pipefail -c 'git log -1 --format=%B "$1" | python3 scripts/check_writing.py --stdin commits --github' -- "$commit"
    run description-writing bash -ec 'python3 scripts/check_writing.py --stdin description --github < "$1"' -- "$pr_body"
    run diff git diff --check "$compare" HEAD
    for n in check_layers check_fork_cap check_comment_code check_lean_commands check_fixture_pins check_python_boundary check_raises check_docstrings; do
        run "$n" python3 "scripts/$n.py"
    done
    run beacon-api-hashes bash -ec 'cd tests/consensus/beacon_api; sha256sum -c SHA256SUMS'
    run beacon-api-upstream bash -euo pipefail -c '
        cd tests/consensus/beacon_api
        [ -d $HOME/beacon-APIs.git ] || git clone -q --bare https://github.com/ethereum/beacon-APIs.git $HOME/beacon-APIs.git
        pin=$(awk "NR==1{print \$NF}" SHA256SUMS)
        printf "Pin: %s\n" "$pin"
        while read -r hash path; do
            actual=$(git --git-dir=$HOME/beacon-APIs.git show "$pin:$path" | sha256sum)
            test "${actual%% *}" = "$hash" || { echo "$path: upstream hash mismatch"; exit 1; }
            echo "$path: OK"
        done < <(grep -v "^#" SHA256SUMS)'
    run pycomments python3 scripts/check_python_comments.py --all --github
    for n in release_manifest soundness_facts generate_unicode_nfkd generate_bip39_wordlist; do
        run "$n" python3 "scripts/$n.py" --check
    done
    run shards python3 scripts/proof_shards.py check
    run theorem-baseline python3 scripts/check_theorems_baseline.py --base "$compare"
    run parity-plan bash -o pipefail -c 'git diff --name-only "$1" HEAD | python3 scripts/parity_sample.py "$2" 200' -- "$compare" "$commit"

    run lock uv lock --check
    run lint-env uv sync --locked --python 3.12 --extra test --group lint --no-install-project
    run ty uv run --no-sync ty check
    run ty310 uv run --no-sync ty check --python-version 3.10 bindings/python/ethlib
    run lint uv run --no-sync ruff check --no-fix --show-fixes
    run format uv run --no-sync ruff format --check
    run spell bash -o pipefail -c 'git ls-files -z "*.py" | xargs -0 uv run --no-sync codespell'
    run unittest uv run --no-sync python -m unittest discover -s scripts
    run vectors python3 tests/cryptography/check_vectors.py
    run vector-tests python3 -m unittest tests/cryptography/test_check_vectors.py

    run build lake build --wfail
    run exports lake build --wfail EthLib Exports
    run mathlib-cache python3 scripts/mathlib_cache.py check-log "$out/build.log" "$out/exports.log"
    run target-module lake build --wfail EthLib.Consensus.BeaconApi.Debug EthLib.Consensus.Proofs.BeaconApi.Debug EthLib.Consensus.Proofs
    for shard in base-ser-net crypto-core execution consensus-forkchoice consensus-rest; do
        run "proofs-$shard" bash -ec 'listed=$(python3 scripts/proof_shards.py targets "$1"); read -r -a targets <<< "$listed"; ((${#targets[@]})); lake build --wfail "${targets[@]}"' -- "$shard"
    done
    if awk '$1 == "exports" && $2 == 0 {ok=1} END {exit !ok}' "$out/status.tsv"; then
        run gen-bindings lake exe gen-bindings --check
        run bindings env ETHLIB_SKIP_LAKE=1 uv sync --frozen --extra test --group lint
    fi
    run checker-targets lake build --wfail KernelVectors Exports:shared known-answers check-decls check-accessors rule-history check-theorems proof-coverage CheckAccessorsTest RuleHistoryTest CheckTheoremsTest CheckTheoremsAttributesTest ProofCoverageTest gas-coverage
    run decl-fixture-target lake build CheckDeclsTest
    run decls lake exe check-decls
    run coverage lake exe proof-coverage --check
    suite_args=()
    if awk '$1 == "bindings" && $2 == 0 {ok=1} END {exit !ok}' "$out/status.tsv"; then suite_args+=(--with-bindings); fi
    run suite env LAKE_ARTIFACT_CACHE=false python3 scripts/run_build_checks.py --workers 2 "${suite_args[@]}"
    run downstream bash -ec 'cd tests/downstream; lake build --wfail'
    run kernel-guard bash -ec '! grep -rnE "native_decide|\+native|bv_decide|ofReduceBool|implemented_by|@\[extern|\baxiom\b" tests/kernel'
    run kernel-memory bash -o pipefail -c 'find tests/kernel -name "*.lean" -print0 | sort -z | xargs -0 -r python3 scripts/check_memory.py --warn-gib 2 --fail-gib 2 --fail-cpu-seconds 20 --summary "$1"' -- "$out/kernel-memory.md"
    run changed-memory bash -o pipefail -c 'git diff --name-only --diff-filter=AMR -z "$1" HEAD -- EthLib.lean "EthLib/*.lean" | xargs -0 -r python3 scripts/check_memory.py --summary "$2"' -- "$compare" "$out/changed-memory.md"

    if ((${#suite_args[@]})); then
        run pytest uv run --no-sync pytest -n 2 --dist worksteal --durations=25
        run python-parity-local uv run --no-sync pytest -m 'not archive' bindings/python/tests/parity -q
        # CI does not run the full consensus replay over the release archives on PRs.
        export ETHLIB_ARCHIVES="$RUN_DIR/archives"
        run consensus-catalogue timeout 300 uv run --no-sync pytest -m archive bindings/python/tests/parity/test_consensus.py -k 'not test_case'
        run gas-coverage timeout 300 env ETHLIB_REQUIRE_GAS_COVERAGE=1 uv run --no-sync pytest bindings/python/tests/parity/test_gas_coverage.py
        run history-archives timeout 300 uv run --no-sync pytest -m archive bindings/python/tests/history
        run kzg-archive timeout 120 uv run --no-sync pytest -m archive bindings/python/tests/kzg/test_trusted_setup.py
        if grep -qx 'run=true' "$out/parity-plan.log"; then
            run execution-parity timeout 600 env ETHLIB_PARITY_SHARD="$(sed -n 's/^shard=//p' "$out/parity-plan.log")" uv run --no-sync pytest -n 2 --dist worksteal -m archive bindings/python/tests/parity/test_execution.py
        fi
        for py in 3.10 3.11 3.13 3.14 3.14t; do
            run "bindings-$py" env UV_PYTHON="$py" UV_PROJECT_ENVIRONMENT="$JOB_SCRATCH/venv-$phase-$py" ETHLIB_SKIP_LAKE=1 uv sync --frozen --extra test
            if awk -v check="bindings-$py" '$1 == check && $2 == 0 {ok=1} END {exit !ok}' "$out/status.tsv"; then
                run "pytest-$py" env -u ETHLIB_ARCHIVES UV_PYTHON="$py" UV_PROJECT_ENVIRONMENT="$JOB_SCRATCH/venv-$phase-$py" uv run --no-sync pytest -n 2 --dist worksteal --durations=25
            fi
        done
    fi
    run vector-diff git diff --exit-code -- tests/cryptography
    run clean git diff --exit-code HEAD
)
case "$selected" in
    base) gate base "$base" "$(git -C "$repo/main" rev-parse "$base^1")" ;;
    head) gate head "$head" "$base" ;;
    *) exit 2 ;;
esac
touch "$RUN_DIR/finished"
