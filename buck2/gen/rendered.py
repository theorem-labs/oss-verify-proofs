"""Compare generated files through the generator API under audit.py."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))

from oft import facts, generate, layout  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True)
    args = parser.parse_args()
    # The audit forbids subprocesses; neither rendering nor a declared facts tree needs one.
    facts.cpus = lambda: 1
    layout._git = lambda *args, **kwargs: None
    return generate.run(args.root, check=True, shared=False)


if __name__ == "__main__":
    raise SystemExit(main())
