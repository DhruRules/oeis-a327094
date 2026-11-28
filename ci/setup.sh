#!/usr/bin/env bash
set -euo pipefail
test "${GITHUB_REPOSITORY}" = DhruRules/oeis-a327094
test "${RUNNER_ENVIRONMENT}" = github-hosted
test "${RUNNER_OS}" = Linux

repo_root="$GITHUB_WORKSPACE"
project="$RUNNER_TEMP/a327094-source"
toolchain="$RUNNER_TEMP/a327094-toolchain"
mkdir -p "$project" "$toolchain"
python3 "$repo_root/ci/source.py" "$repo_root/proof-source.zip" "$project"
(cd "$project" && sha256sum --quiet --check SHA256SUMS)
test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.33.1

# The standard ephemeral runner sometimes ships Android and .NET SDKs occupying
# space needed by the pinned Lean and Mathlib distributions.
if [ "$(df -Pk "$RUNNER_TEMP" | awk 'NR==2 {print $4}')" -lt 23000000 ]; then
  sudo rm -rf -- /usr/local/lib/android/sdk /usr/share/dotnet
fi
tarball="$RUNNER_TEMP/a327094-toolchain.tar.zst"
curl -fsSL --retry 4 --retry-all-errors \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst \
  --output "$tarball"
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $tarball" | sha256sum --check
tar --zstd --extract --file="$tarball" --strip-components=1 --directory="$toolchain"
rm -- "$tarball"
export PATH="$toolchain/bin:$PATH"
echo "$toolchain/bin" >> "$GITHUB_PATH"
echo "PROOF_PROJECT=$project" >> "$GITHUB_ENV"
lean --version
cd "$project"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake exe cache get Mathlib.Tactic Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases \
  Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Image Mathlib.Data.Finset.Max \
  Mathlib.Data.Finset.Prod Mathlib.Data.Int.Basic Mathlib.Data.Int.Interval Mathlib.Data.Nat.Find
df -h "$RUNNER_TEMP"
