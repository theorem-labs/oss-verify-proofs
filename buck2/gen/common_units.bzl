# The units that build whose proofs use the shared proof library common/ (tools/oft/unitpaths.py,
# uses_common), while common/ holds a .v file, each with its checker and the infix of the names of the root's
# targets that it builds against (-every-model at another model than release.yaml's), as
# buck2/gen/projects.py writes them: the root BUCK compiles common/ under these alone, as only the view of such
# a unit compiles it, and the generator's --check fails on any other text. Each entry is one line inside a
# marked block, which the release cut empties.
COMMON_UNITS = {
}
