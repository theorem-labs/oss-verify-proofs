"""What layer 1 of the group census (groups.py) hands layer 2, and what both read alike (README.md, "The group
census", step 4).

Layer 1 counts a (statement, candidate) pair when the candidate covers the statement (`Pair`, in the form of the
statement it is read from: FORMS), and reads the dune files of the census's revision (DUNE_FILES, `dune_paths`,
`dune_entry`) that layer 2 binds a verdict job's source commit by too.  Layer 2 (dev/stream/budgetwit-layer2/layer2.py)
runs only in the internal repository: groups.py loads it by its path only where a layer-2 option is given, and
layer2.py takes these from here, as tools.budgetwit.pairs, so that each has one definition.  This module imports
nothing of either."""
from dataclasses import dataclass


class Stop(ValueError):
    """Layer 2 cannot go on, and the census stops (exit status 2)."""


#: The full paths the probe names lps's modules (as LinuxProcessSemantics installs them) and the core theory by, which
#: groups.py's FULL_CONFIGS and FULL_LIMITS name a premise's configuration and limit under.
LPS = "LinuxProcessSemantics.LinuxProcessSem"
RUN = LPS + ".Run."
CORE = "OSSVerify.Core"
#: The forms of a premise a candidate covers (groups.py's `existential` and `universal` read them).
EXISTENTIAL, UNIVERSAL = "existential", "universal"
FORMS = (EXISTENTIAL, UNIVERSAL)
#: The files dune reads rules and settings from (tools/oft/layout.py's DUNE_FILES): a directory's `dune` (or its
#: `dune-file`, under a dune-project's `(accept_alternative_dune_file_name)`), and a project's or a workspace's root
#: files.
DUNE_FILES = ("dune", "dune-file", "dune-project", "dune-workspace")


@dataclass(frozen=True)
class Pair:
    """One (statement, candidate) pair layer 1 counts, as its probe checks it: the unit (project, harness); the
    statement's id; the candidate's file (its path in the repository), line and theorem; the logical name of the
    candidate's file (`module`, which the probe requires) and the witness's full kernel name; the form of the premise
    the candidate covers (FORMS); the logical name of the harness's theory and that of the unit's proofs/lib
    (`library`), which job B maps A's .vo files to; the premise's image and the control's, another image of the
    harness; lps's input predicate and refusal relation; the configuration's full name (None for
    `run_budget_refused`, which takes none); the limit's full name; and, for the probe's statement check (with the
    statement's name in Statements.v, `name`), the shape of theories/Shapes.v its definition applies and the role of
    each argument of the shape (`slots`: "img", "lim" or "cfg", the premise's image, limit or configuration, which
    the census read, or "_" for one it did not)."""
    unit: tuple
    statement: str
    file: str
    line: int
    theorem: str
    module: str
    kernel: str
    form: str
    harness: str
    library: str
    image: str
    control: str
    predicate: str
    relation: str
    cfg: object
    limit: str
    shape: str
    slots: tuple

    @property
    def name(self):
        """The statement's name in Statements.v: the last part of its id."""
        return self.statement.rsplit("/", 1)[1]

    @property
    def key(self):
        """What the index names the pair by: its unit, statement, file, line and theorem."""
        return ("/".join(self.unit), self.statement, self.file, str(self.line), self.theorem)


def unrun(pair):
    """Why the statement of `pair` is unread where layer 2 did not run (no --layer2-jobs): no verdict job decides the
    pair (groups.py's `decide`)."""
    return f"layer 2 has no result for {pair.theorem}: no --layer2-jobs were given"


def dune_paths(unit):
    """(the dune files of the directories above a unit's (project, harness) harness directory: the repository's root,
    projects/ and projects/<p>/; those of the directory of its binaries, projects/<p>/bin/<h>/, where a rule may write
    the ELF file its images/dune reads), each of DUNE_FILES: the dune files outside projects/<p>/<h> that its build
    reads, which layer 1 reads at the census's revision (groups.py's `read_units`) and its key holds at a verdict
    job's source commit (layer2.py's `keys`)."""
    above = [parent + name for parent in ("", "projects/", f"projects/{unit[0]}/") for name in DUNE_FILES]
    return above, [f"projects/{unit[0]}/bin/{unit[1]}/{name}" for name in DUNE_FILES]


def dune_entry(entry):
    """(its `<mode> <type> <object>`, its path, whether it is a dune file of DUNE_FILES) of the `git ls-tree -r -z`
    entry `entry` (bytes, no NUL) of what dune reads anywhere in the repository that may change a unit's build: a dune
    file, a symbolic link (mode 120000) or a submodule (160000); else None.  The one filter of both readers of the
    whole revision, so that they read the same entries: groups.py's `repository_refused`, which reads each at the
    census's revision, and layer2.py's `repository_dunes`, which hashes each at a verdict job's source commit."""
    meta, _, path = entry.partition(b"\t")
    if not path:
        return None
    dune = path.rsplit(b"/", 1)[-1].decode("utf8", errors="replace") in DUNE_FILES
    return (meta, path, dune) if dune or meta.startswith((b"120000", b"160000")) else None
