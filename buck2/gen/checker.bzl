# release.yaml's checker, as buck2/gen/projects.py writes it: the facts action and the golden checks run
# oft's Python in its toolchain, and the generator's --check fails on any other text.
RELEASE_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:7033a7562df39cd1b7f7cf5399c26673c52dd1f86c9b2c3d38a93e4f35869a7f"
