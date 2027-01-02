"""The facts action's program: `python3 -m oft.check`, with its arguments, but for the writer of the facts files, which
is PyYAML's C writer with yamlio's own rules. It takes about a third of the time of PyYAML's Python writer, which
yamlio.py keeps, since each unit's check reads that file: an edit there runs every one of them again.

A text can stand in another form than yamlio.dump gives it, such as one with a sign beyond U+FFFF, which the C writer
writes as an escape. It reads back as the same text."""
import runpy

import yaml

from oft import yamlio


class Dumper(yaml.CSafeDumper):
    ignore_aliases = yamlio._Dumper.ignore_aliases
    yaml_representers = yamlio._Dumper.yaml_representers


if __name__ == "__main__":
    yamlio._Dumper = Dumper
    runpy.run_module("oft.check", run_name="__main__", alter_sys=True)
