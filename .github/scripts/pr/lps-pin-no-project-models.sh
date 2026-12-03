set -euo pipefail
case "$REPIN" in true|false) ;; *)
  echo "::error::the plan answered checker_repin '$REPIN', neither true nor false"; exit 1 ;; esac
named=$(python - <<'PY'
import glob
import yaml
for path in sorted(glob.glob("projects/*/project.yaml") + glob.glob("projects/*/*/harness.yaml")):
    with open(path, "rb") as f:
        text = f.read()
    if path.endswith("/harness.yaml") and b"semantics" not in text and b"images" not in text:
        continue
    data = yaml.load(text, Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader))
    if isinstance(data, dict) and ("semantics" in data or "images" in data):
        print(path)
PY
)
[ -z "$named" ] || {
  echo "::error::the base's tools have no tools/oft/ci/project-models, so nothing this job trusts can hold a project's or a harness's own model, and this change names one in ${named//$'\n'/, }"
  exit 1; }
[ "$REPIN" = false ] || [ "$GITHUB_REPOSITORY" = theorem-labs/oss-verify-proofs ] || {
  echo "::error::release.yaml's images.checker moves, and the base's tools have no tools/oft/ci/project-models, whose rollback rule holds that image to this change's toolchain/checker.Dockerfile"
  exit 1; }
echo "the base's tools have no project-models action, no project.yaml or harness.yaml names a model or a checker image, and no rollback rule applies: nothing for it to hold"
