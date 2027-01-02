"""The memory class of each Rocq action of a unit, the service's runner shape that runs it: memory_class(unit, file),
where unit is the unit's folder from the root, projects/<project>/<harness>, and file the path of the .v file that a
compile compiles, or None for the unit's checks; and proof_gib(unit), the GiB that one proof of the unit's build check
may take, or None.

An entry is keyed in one of four forms, each reaching its own actions:
- a .v file's path: that file's compile;
- a unit's folder with CHECKS after it: the unit's checks alone, so that its compiles keep their class and their keys;
- a unit's folder: each compile of the unit that has no entry of its own, and the unit's checks where it has no
  CHECKS entry;
- a unit's folder with PROOF_GIB after it: no class but G, a whole number of GiB, with which the unit's build check
  runs as many of its proofs at once as its CPUs and its memory at G GiB a proof allow (unit_check.py, proof_jobs);
  a unit with no such entry runs them one at a time.
Else an action takes DEFAULT_CLASS. An entry is set only where a measured peak calls for a class other than the
default, or for a G. Each entry is one line inside the one marked block, which the release cut removes, so every
release ships the frame alone, which gives every action the default class and every check one proof at a time: this
file is read by Starlark and by Python's exec alike.
"""

MEMORY_CLASSES = {
}

DEFAULT_CLASS = "std"

CHECKS = ":checks"

PROOF_GIB = ":proof_gib"

def memory_class(unit, file = None):
    """The class of file's compile in unit, or of unit's checks where file is None."""
    if file == None:
        if unit + CHECKS in MEMORY_CLASSES:
            return MEMORY_CLASSES[unit + CHECKS]
    elif file in MEMORY_CLASSES:
        return MEMORY_CLASSES[file]
    return MEMORY_CLASSES.get(unit, DEFAULT_CLASS)

def proof_gib(unit):
    """G of unit's build check, or None."""
    return MEMORY_CLASSES.get(unit + PROOF_GIB)
