# The base checks both committed input sets before the overlay can treat an omission as a deletion. It narrows by
# the interface this script needs, named here: a guard that implements another, or answers anything but true, stops.
guard=base/tools/publish/checkout_inputs.py
if [ -e "$guard" ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  python3 base/tools/publish/pr_checkout.py route
fi
# the commits whose statement files the check compiles, read before any tool runs (statements_committed)
echo "base_sha=$(git -C base rev-parse HEAD)" >> "$GITHUB_OUTPUT"
echo "head_sha=$(git -C head rev-parse HEAD)" >> "$GITHUB_OUTPUT"
if [ "$KIND" = release ]; then
  # a release pull request brings new facts; they were checked against the base's rendering
  echo "work=$GITHUB_WORKSPACE/head" >> "$GITHUB_OUTPUT"
else
  # This change's proofs, counterexamples and findings replace the base's, in either layout: each folder
  # proofs/, counterexamples/, findings/, projects/<p>/<h>/proofs/, projects/<p>/<h>/counterexamples/ and
  # projects/<p>/<h>/findings/, and each projects/<p>/unpatched.yaml, that head or base has.  So does its
  # shared proof library, common/, which a proof may depend on (tools/oft/layout.py is_change), and so does the
  # model's dev/gateway-model/theories/, which a whole program's proof library may name
  # (tools/oft/dependencies.py): the key of such a unit holds the change's model, so its check reads that.
  # What the change deleted is deleted.  Nothing else under projects/ is copied: the statements stay the
  # base's.
  # The next step writes the tree's generated files, and a link would carry a write out of the tree; a link on
  # the way to a folder under projects/, or at dev/ or dev/gateway-model/, would have this copy take what it
  # points at.
  if [ -e head/projects ] || [ -L head/projects ]; then
    links="$(find head/projects -maxdepth 2 -type l)"
    [ -z "$links" ] || { echo "::error::symbolic links on the way to the change's folders: $links"; exit 1; }
  fi
  for d in head/dev head/dev/gateway-model; do
    [ ! -L "$d" ] || { echo "::error::symbolic links on the way to the change's folders: $d"; exit 1; }
  done
  shopt -s nullglob
  declare -A roots=()
  for side in head base; do
    for r in "$side"/{proofs,counterexamples,findings,common} "$side"/projects/*/*/{proofs,counterexamples,findings} \
             "$side"/projects/*/unpatched.yaml "$side"/dev/gateway-model/theories; do
      if [ -e "$r" ] || [ -L "$r" ]; then roots["${r#"$side"/}"]=1; fi
    done
  done
  for r in "${!roots[@]}"; do
    if [ -e "head/$r" ] || [ -L "head/$r" ]; then
      links="$(find "head/$r" -type l)"
      [ -z "$links" ] || { echo "::error::symbolic links in $r: $links"; exit 1; }
    fi
    rm -rf -- "base/$r"
    if [ -e "head/$r" ]; then
      mkdir -p -- "$(dirname -- "base/$r")"
      cp -a -- "head/$r" "base/$r"
    fi
  done
  echo "work=$GITHUB_WORKSPACE/base" >> "$GITHUB_OUTPUT"
fi
# The job's token, which actions/checkout persisted in head/.git/config as an http extraheader.  The fetch
# and the worktree above are the last of this job to need it; base/ is a worktree of head/.git, so the two
# trees the steps below read hold no credential while the check runs this change's code.
git -C head config --unset-all http.https://github.com/.extraheader 2> /dev/null || true
