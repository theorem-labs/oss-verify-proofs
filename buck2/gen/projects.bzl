# The project packages that have a build file, as buck2/gen/projects.py writes them from the facts:
# buck2/gen/BUCK's targets take each project by its label, since an attribute takes labels alone and never
# the pattern //projects/..., and the generator's --check fails on any other text. Each entry is one line
# inside a marked block, which the release cut empties.
PROJECTS = [
]
