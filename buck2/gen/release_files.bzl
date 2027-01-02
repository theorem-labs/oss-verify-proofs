# The release files that no project has, [file, sha256, bytes], and the upstream files of each source archive that
# has a table of them, as buck2/gen/projects.py writes them from release.yaml and the tables: the generator's
# --check fails on any other text. Each entry is one line inside a marked block, which the release cut removes, as
# a release holds no scan of its files.
RELEASE_FILES = {
}

UPSTREAM = {
}
