"""The facts of units whose projects alone are at TREE, in the files that `oft check --facts-to` writes of a whole tree.

    retained_facts.py --root TREE --out DIR UNIT...

writes DIR/<project>/<harness>.yaml of each UNIT, <project>/<harness>. It exits 1 and writes nothing where the facts do
not load or hold no such unit. `oft` and its packages come from PYTHONPATH.

`oft check` refuses such a TREE, since it holds release.yaml's counts to the whole tree. A unit's facts hold nothing of
another unit (facts.unit_facts), so this checks no rule of the tree; //buck2/rules/release:retained_units compares its
files with those of the whole cut."""
import argparse
import os
import sys

from oft import check, facts, layout, yamlio


def main(argv=None):
    a = argparse.ArgumentParser(prog="retained_facts.py")
    a.add_argument("--root", required=True)
    a.add_argument("--out", required=True)
    a.add_argument("units", nargs="+", metavar="UNIT")
    args = a.parse_args(argv)
    tree = facts.load(args.root, jobs=1)
    found, errors = {}, [str(e) for e in tree.errors]
    for unit in args.units:
        project, harness = layout.split_unit(unit)
        held = tree.projects[project].harnesses.get(harness) if project in tree.projects else None
        if held is None:
            errors.append("%s: no such unit" % unit)
        found[unit] = held
    if errors:
        sys.exit("\n".join("retained_facts.py: %s" % e for e in errors))
    for unit, harness in found.items():
        path = check.facts_file(args.out, unit)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(yamlio.dump(facts.unit_facts(tree, harness)))


if __name__ == "__main__":
    main()
