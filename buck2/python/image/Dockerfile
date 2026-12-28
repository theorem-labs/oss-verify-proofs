# syntax=docker/dockerfile:1.27.1@sha256:4edf897a3ffa55b89f906fc8cc78afdb3f1834cc9c7083565e611a8a7d5fe99e
# OSS Verify's test image: the image of the Buck2 test actions of the Python tools on the shared build service, which
# tests_image in the tree's local Buck2 configuration names by digest, and of the shared pool's other actions: the golden
# checks of the projects' build files, the dune and exception checks and the image-token checks. Its C toolchain is
# pinned by version (TOOLCHAIN), as the Rocq actions' launcher builds in this image if the person declines the mirror,
# from stage 1's main pull request until the checker pull request moves it onto checker, and if the launcher cannot
# move onto checker, from the move of shared on, for good; otherwise only ExceptionList's `cc -static` uses it.
# buildpack-deps:noble with the Ubuntu packages those actions run and pgvector, a user for each id a runner gives an
# action, and an /etc/hosts. It adds no program that the repository pins (gitleaks, Go, shellcheck, uv), and it holds
# no third-party Python package: each enters the action that needs it from the repository's own pin, so a test of a
# group that lacks a package fails where it imports it.
# .github/workflows/images.yml builds it with this folder as the build context, and pushes it to
# ghcr.io/theorem-labs/oss-verify-tests:
#
#   docker build -f buck2/python/image/Dockerfile buck2/python/image/
#
# Every input is pinned: the base image by digest, Ubuntu's packages and the git-core PPA by the dated snapshot
# UBUNTU_SNAPSHOT of snapshot.ubuntu.com and snapshot.ppa.launchpadcontent.net, the C toolchain by each package's version
# at the snapshot TOOLCHAIN_SNAPSHOT, and pgvector by the SHA-256 of its release tarball. UBUNTU_SNAPSHOT moves with
# UBUNTU, to a time after the new base's build, because apt does not downgrade a package UBUNTU holds; TOOLCHAIN_SNAPSHOT
# stays, and the toolchain's versions with it.
ARG UBUNTU=buildpack-deps:noble@sha256:95775b359277925d6ddb41faf9d36b86c56d7f5c1141b80bb8107be119e54c5c
ARG UBUNTU_SNAPSHOT=20261217T000000Z
# PostgreSQL's major version, which names its packages and folders, and the pgvector release built against it
ARG PG_MAJOR=16
ARG PGVECTOR_VERSION=0.8.7

# Ubuntu's archive as it was at UBUNTU_SNAPSHOT, and nothing newer, in place of the base's own source: apt then reads
# no index of the live archive, from which it would take any newer version of a package. apt checks every index
# against the archive's signing key, which the base image carries. Each later stage starts from this one and takes its
# shell, so every RUN of the file stops at its first failing command, at a name it never set and in a pipe.
FROM ${UBUNTU} AS ubuntu
ARG UBUNTU_SNAPSHOT
SHELL ["/bin/bash", "-euo", "pipefail", "-c"]
RUN printf '%s\n' 'Types: deb' "URIs: https://snapshot.ubuntu.com/ubuntu/${UBUNTU_SNAPSHOT:?}/" \
      'Suites: noble noble-updates noble-backports noble-security' 'Components: main universe restricted multiverse' \
      'Check-Valid-Until: no' 'Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg' \
      > /etc/apt/sources.list.d/ubuntu.sources

# pgvector PGVECTOR_VERSION for the image's PostgreSQL PG_MAJOR, built in a stage of its own so that the image takes no
# build tool. noble's PostgreSQL 16 pgvector package is 0.6.0, which has no halfvec type, and the repository's dev/stream
# tests make halfvec columns; the PostgreSQL that those tests read in pr.yml is pgvector/pgvector's image, which builds
# 0.8.7 from its source against PostgreSQL 16. The source is the release tarball of the tag v0.8.7 (commit
# f37c13f68b57d2c3472b2214fbcff699d6d34876), checked by its SHA-256, which a new PGVECTOR_VERSION changes too. pg_config
# and PGXS are in postgresql-client-PG_MAJOR, and the server's headers in postgresql-server-dev-PG_MAJOR of the same
# version, the snapshot's version of the image's postgresql-PG_MAJOR. apt installs the first and only downloads the
# second, which dpkg-deb unpacks: its dependencies clang-17 and llvm-17-dev, 127 MB to download, serve only the JIT
# bitcode, which `with_llvm=no` leaves out. `OPTFLAGS=` drops pgvector's default -march=native, so vector.so runs on every
# x86-64 runner. The headers' version goes to /server-dev-version, which the image's check holds equal to its
# postgresql-PG_MAJOR's.
FROM ubuntu AS pgvector
ARG PG_MAJOR PGVECTOR_VERSION
RUN export DEBIAN_FRONTEND=noninteractive; \
    apt-get -o APT::Update::Error-Mode=any update; \
    apt-get install -y --no-install-recommends "postgresql-client-$PG_MAJOR"; \
    cd /tmp; \
    apt-get download "postgresql-server-dev-$PG_MAJOR=$(dpkg-query -W -f='${Version}' "postgresql-client-$PG_MAJOR")"; \
    dpkg-deb -x "postgresql-server-dev-${PG_MAJOR}"_*.deb /; \
    dpkg-deb -f "postgresql-server-dev-${PG_MAJOR}"_*.deb Version > /server-dev-version; \
    curl -fsSL -o pgvector.tar.gz "https://github.com/pgvector/pgvector/archive/refs/tags/v$PGVECTOR_VERSION.tar.gz"; \
    echo 'cac0b10c360f05b2d521200105ba3697e773d4cd3731f5a915a7e37ebe0bea85  pgvector.tar.gz' | sha256sum --check --strict -; \
    mkdir pgvector; \
    tar -xzf pgvector.tar.gz -C pgvector --strip-components=1; \
    make -C pgvector -j"$(nproc)" PG_CONFIG="/usr/lib/postgresql/$PG_MAJOR/bin/pg_config" with_llvm=no OPTFLAGS= \
      DESTDIR=/pgvector install

FROM ubuntu
ARG UBUNTU_SNAPSHOT PG_MAJOR PGVECTOR_VERSION

# The launcher's C toolchain, each package by its name and the version the image holds, which the image's check holds
# it to: gcc and cpp, whose links give /usr/bin/cc, gcc and cpp, gcc-13 and cpp-13 with their drivers and compilers,
# libgcc-13-dev, binutils with its assembler and linker, libc6-dev with linux-libc-dev, libc6 at libc6-dev's version,
# each library that cc1, as and ld load, and libgprofng0, of which the link loads nothing: binutils-x86-64-linux-gnu
# needs it, and it needs libbinutils at its own version, so apt can neither keep a newer one that the base holds nor
# remove it. The apt step installs them from TOOLCHAIN_SNAPSHOT alone, which a repin of UBUNTU and UBUNTU_SNAPSHOT
# leaves in place, and downgrades one the base holds newer, so that each keeps its version when the base or the other
# packages move. A package of the base outside the record that needs a recorded package at its own version (g++-13 of
# gcc-13, zlib1g-dev of zlib1g, libgmp-dev of libgmp10) cannot stay through that downgrade, and apt removes it with
# each package that needs it; the step's autoremove then removes each package that only those needed. The step writes
# each package that the install and its autoremove removed, with the version it had, to
# /usr/share/oss-verify-tests/toolchain-removed and prints it, and the image's check prints that file; the step fails
# where they removed a package that it names.
ARG TOOLCHAIN_SNAPSHOT=20261217T000000Z
ARG TOOLCHAIN="\
    binutils=2.42-4ubuntu2.12 binutils-common=2.42-4ubuntu2.12 binutils-x86-64-linux-gnu=2.42-4ubuntu2.12 \
    cpp=4:13.2.0-7ubuntu1 cpp-13=13.3.0-6ubuntu2~24.04.2 cpp-13-x86-64-linux-gnu=13.3.0-6ubuntu2~24.04.2 \
    cpp-x86-64-linux-gnu=4:13.2.0-7ubuntu1 gcc=4:13.2.0-7ubuntu1 gcc-13=13.3.0-6ubuntu2~24.04.2 \
    gcc-13-base=13.3.0-6ubuntu2~24.04.2 gcc-13-x86-64-linux-gnu=13.3.0-6ubuntu2~24.04.2 \
    gcc-x86-64-linux-gnu=4:13.2.0-7ubuntu1 libbinutils=2.42-4ubuntu2.12 libc-dev-bin=2.39-0ubuntu8.13 \
    libc6=2.39-0ubuntu8.13 libc6-dev=2.39-0ubuntu8.13 libctf0=2.42-4ubuntu2.12 \
    libgcc-13-dev=13.3.0-6ubuntu2~24.04.2 libgmp10=2:6.3.0+dfsg-2ubuntu6.1 libgprofng0=2.42-4ubuntu2.12 \
    libisl23=0.26-3build1.1 libjansson4=2.14-2build2 libmpc3=1.3.1-1build1.1 libmpfr6=4.2.1-1build1.1 \
    libsframe1=2.42-4ubuntu2.12 libzstd1=1.5.5+dfsg2-2ubuntu0.1 linux-libc-dev=6.8.0-155.155 \
    zlib1g=1:1.3.dfsg-3.1ubuntu2.3"

# The packages the repository's tests and the shared pool's actions run: first the others at UBUNTU_SNAPSHOT's version,
# then, after the removal of the third-party Python packages below, the C toolchain (TOOLCHAIN) from its snapshot alone,
# which no later install moves, so that the toolchain's record of what it removed holds nothing that the removal of the
# third-party Python packages takes on any base. python3 is the interpreter of the lock's wheels, a test that needs
# PostgreSQL with pgvector starts its own server, systemd gives systemctl, which a test runs on a root of its own with
# no systemd running, llvm-18 gives llvm-objdump-18 and llvm-nm-18, and gpgv checks the signature of a Debian
# snapshot's InRelease in the publishing gate runner's tests (tools/publish/tests/test_gate_job_image_runner.py). The
# step names each one they need, also one UBUNTU already holds, so that a new UBUNTU that drops it still gets it.
# PostgreSQL makes no cluster of its own, since a test makes its cluster under /tmp as the action's user. Ubuntu puts
# PostgreSQL's programs in /usr/lib/postgresql/PG_MAJOR/bin and puts on PATH only a wrapper of its clients, which looks
# for a cluster, so the step links the programs a test runs into /usr/local/bin. It links /usr/bin/python3 there too:
# the shared pool's golden checks run the image's CPython as /usr/local/bin/python3.
# git comes from the git-core PPA at the same snapshot, as GitHub's runners take it. noble's git 2.43 knows no
# `git --no-lazy-fetch`, stops at `--end-of-options` after reset's options, and, with lazy fetching off
# (GIT_NO_LAZY_FETCH=1, which the tests' git calls set), stops with "could not fetch ... from promisor remote" at an
# object that a partial clone lacks, where later git reports the object missing; the tests rely on all three. The PPA's
# source names its dated snapshot URL. Its Signed-By names the key file git-core-ppa.asc, bound from the build context,
# and that key's fingerprint, F911AB184317630C59970973E363C90F8F1B6217, the signing_key_fingerprint that Launchpad's API
# gives for ~git-core/+archive/ubuntu/ppa, so apt reads no other keyring for it and accepts only that key's signature. A
# preference keeps every other package of the PPA from being installed. apt reads the source and the preference as its
# Dir::Etc::SourceList and Dir::Etc::Preferences in this step alone, and the image keeps neither file, nor the
# toolchain's source.
# The image holds no third-party Python package, so a test whose group lacks one fails where it imports it.
# third-party.py, bound from the build context, lists each module, package and .pth file in a folder of python3's path
# for third-party packages (/usr/lib/python3/dist-packages, /usr/local/lib/python3.12/dist-packages and the like), and
# the step removes each package that holds one, and with it each package that needs one: in the base image that UBUNTU
# names, python3-packaging, mercurial and mercurial-common, and the packages that need them. The step fails where the
# removal takes a package the step names or the toolchain records.
RUN --mount=type=bind,source=git-core-ppa.asc,target=/tmp/git-core-ppa.asc \
    --mount=type=bind,source=third-party.py,target=/tmp/third-party.py \
    export DEBIAN_FRONTEND=noninteractive; \
    read -ra pinned <<< "$TOOLCHAIN"; \
    packages=(python3 "postgresql-$PG_MAJOR" \
      git jq zstd openssl patch ripgrep dash util-linux xz-utils bzip2 pigz systemd llvm-18 gpgv); \
    installed() { dpkg-query -W -f='${db:Status-Status} ${Package} ${Version}\n' | sed -n 's/^installed //p' | LC_ALL=C sort; }; \
    gone() { installed | LC_ALL=C join -v1 "$1" -; }; \
    held() { while read -r name _; do case " ${packages[*]} ${pinned[*]%%=*} " in *" $name "*) echo "$1 took $name, which the image's actions run" >&2; exit 1 ;; esac; done; }; \
    ppa=/tmp/git-core-ppa.sources; \
    printf '%s\n' 'Types: deb' "URIs: https://snapshot.ppa.launchpadcontent.net/git-core/ppa/ubuntu/$UBUNTU_SNAPSHOT/" \
      'Suites: noble' 'Components: main' \
      'Signed-By: /tmp/git-core-ppa.asc F911AB184317630C59970973E363C90F8F1B6217' > "$ppa"; \
    pin=/tmp/git-core-ppa.pref; \
    printf '%s\n' 'Package: *' 'Pin: release o=LP-PPA-git-core' 'Pin-Priority: -1' '' \
      'Package: git git-man' 'Pin: release o=LP-PPA-git-core' 'Pin-Priority: 500' > "$pin"; \
    mkdir -p /etc/postgresql-common/createcluster.d; \
    printf 'create_main_cluster = false\n' > /etc/postgresql-common/createcluster.d/oss-verify-tests.conf; \
    apt=(-o "Dir::Etc::SourceList=$ppa" -o "Dir::Etc::Preferences=$pin"); \
    apt-get "${apt[@]}" -o APT::Update::Error-Mode=any update; \
    apt-get "${apt[@]}" install -y --no-install-recommends "${packages[@]}"; \
    third_party="$(python3 /tmp/third-party.py list | xargs -r dpkg -S | sed 's/: .*//; s/, /\n/g' | sort -u)"; \
    echo "the packages that put third-party Python on python3's path: ${third_party//$'\n'/ }"; \
    installed > /tmp/installed; \
    [ -z "$third_party" ] || apt-get purge -y --auto-remove $third_party; \
    gone /tmp/installed | held "removing the third-party Python packages"; \
    toolchain=/tmp/toolchain.sources; \
    printf '%s\n' 'Types: deb' "URIs: https://snapshot.ubuntu.com/ubuntu/${TOOLCHAIN_SNAPSHOT:?}/" \
      'Suites: noble noble-updates noble-security' 'Components: main' \
      'Check-Valid-Until: no' 'Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg' > "$toolchain"; \
    parts="$(mktemp -d)"; \
    tapt=(-o "Dir::Etc::SourceList=$toolchain" -o "Dir::Etc::SourceParts=$parts"); \
    installed > /tmp/installed; \
    apt-get "${tapt[@]}" -o APT::Update::Error-Mode=any update; \
    apt-get "${tapt[@]}" install -y --no-install-recommends --allow-downgrades "${pinned[@]}"; \
    apt-get "${tapt[@]}" autoremove -y; \
    removed=/usr/share/oss-verify-tests/toolchain-removed; \
    mkdir -p "${removed%/*}"; \
    gone /tmp/installed > "$removed"; \
    if [ -s "$removed" ]; then sed "s/^/the toolchain's install removed /" "$removed"; else echo "the toolchain's install removed no package"; fi; \
    held "the toolchain's install" < "$removed"; \
    rm -rf /var/lib/apt/lists/* "$ppa" "$pin" "$toolchain" "$parts" /tmp/installed; \
    test ! -e "/var/lib/postgresql/$PG_MAJOR/main"; \
    for program in initdb pg_ctl postgres psql; do ln -s "/usr/lib/postgresql/$PG_MAJOR/bin/$program" /usr/local/bin/; done; \
    ln -s /usr/bin/python3 /usr/local/bin/python3

# pgvector's module and its extension's control and SQL files, from the stage pgvector.
COPY --from=pgvector /pgvector/usr/lib/postgresql/${PG_MAJOR}/lib/vector.so /usr/lib/postgresql/${PG_MAJOR}/lib/
COPY --from=pgvector /pgvector/usr/share/postgresql/${PG_MAJOR}/extension/ /usr/share/postgresql/${PG_MAJOR}/extension/

# A user and a group for each id a runner runs its action as, since PostgreSQL's initdb stops when it cannot look up the
# user it runs as. The home is /tmp, the action's own scratch. RUNNER_UID_BASE and MAX_RUNNERS are the first id and the
# number of runners of the build service's action sandbox, so the image serves every runner index a pool may have.
ARG RUNNER_UID_BASE=3000
ARG MAX_RUNNERS=80
RUN for i in $(seq 0 $((MAX_RUNNERS - 1))); do \
      id="$((RUNNER_UID_BASE + i))"; \
      groupadd --gid "$id" "runner-$i"; \
      useradd --uid "$id" --gid "$id" --home-dir /tmp --no-create-home --shell /usr/sbin/nologin "runner-$i"; \
    done

# The build service's action sandbox binds its fixed loopback /etc/hosts over the image's own file, and gives an image
# with no such file no /etc/hosts. Docker writes /etc/hosts when a container starts, so the Docker Hub image holds no
# such file, and in its actions the C library cannot resolve localhost. The file's lines are the sandbox's own, but for
# its host name.
COPY hosts /etc/hosts

# The image's checks, with no network, each as an action runs: as each runner's id, with PATH alone in its environment
# as a test runs, or with no PATH as the shared pool runs its other actions. Each failure fails the build:
#   - pgvector was built against the headers of the image's own postgresql-PG_MAJOR version;
#   - the C toolchain: /usr/bin/cc leads to gcc-13's driver; each package TOOLCHAIN records is installed at the version
#     it records, which the check prints, or the check names the package and both versions; the check prints each
#     package that the toolchain's install removed, as /usr/share/oss-verify-tests/toolchain-removed lists it; and each
#     program that `cc -static -v` runs, the linker that collect2 runs and its plugin, each library they load and the
#     static C library and libgcc that the link takes is a file of a package TOOLCHAIN records;
#   - the id names its runner's user and group, whose home is /tmp;
#   - python3 is 3.12;
#   - git is 2.44 or later; in a repository of its own, `--end-of-options` after reset's options and
#     `git --no-lazy-fetch` run; in a blobless clone over file://, with GIT_NO_LAZY_FETCH=1, `cat-file --batch-check`
#     reports a blob missing, and without it git fetches the blob lazily and prints it. A chain of partial clones would
#     tell no git apart: upload-pack fetches nothing lazily unless GIT_NO_LAZY_FETCH=0 is set, in 2.43 and in later git
#     alike;
#   - initdb makes a cluster under /tmp, postgres serves it on 127.0.0.1, and there CREATE EXTENSION vector makes
#     pgvector PGVECTOR_VERSION, and a halfvec column is made, filled and read with the extension's distance operator;
#   - git, jq, zstd, openssl, patch, rg, readelf, dash, flock, xz, bzip2, pigz, systemctl, llvm-objdump-18,
#     llvm-nm-18, gpgv, cc, find, sed and sort run;
#   - as the shared pool runs an action: cc builds static.c, bound from the build context, by the launcher's command,
#     into a program with no dynamic section, which runs; find, sed and `LC_ALL=C sort` list a tree's .v
#     files as the image-token scan does, in the C locale's byte order (B.v before a/b.v); /usr/local/bin/python3,
#     run as the golden checks run it, is 3.12 with /usr as its prefix, and finds git, which the golden checks run,
#     with no PATH;
#   - python3 and /usr/local/bin/python3, each run as an action runs it, find no module, package or .pth file in a
#     folder of the path for third-party packages (dist-packages or site-packages; third-party.py check): the image
#     holds no third-party Python package.
RUN --network=none --mount=type=bind,from=pgvector,source=/server-dev-version,target=/tmp/server-dev-version \
    --mount=type=bind,source=third-party.py,target=/tmp/third-party.py \
    --mount=type=bind,source=static.c,target=/tmp/static.c \
    action() { setpriv --reuid "$id" --regid "$id" --clear-groups env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin "$@"; }; \
    shared() { setpriv --reuid "$id" --regid "$id" --clear-groups env -i OSSV_SHARED_EPOCH=0 "$@"; }; \
    golden=(/usr/bin/env PYTHONSAFEPATH=1 PYTHONDONTWRITEBYTECODE=1 HOME=/tmp /usr/local/bin/python3 -B); \
    built="$(cat /tmp/server-dev-version)"; \
    server="$(dpkg-query -W -f='${Version}' "postgresql-$PG_MAJOR")"; \
    [ "$built" = "$server" ] || { echo "pgvector was built against postgresql-server-dev-$PG_MAJOR $built, and the image's postgresql-$PG_MAJOR is $server" >&2; exit 1; }; \
    driver="$(readlink -f /usr/bin/cc)"; \
    [ "$driver" = /usr/bin/x86_64-linux-gnu-gcc-13 ] || { echo "/usr/bin/cc leads to $driver, not gcc-13's driver /usr/bin/x86_64-linux-gnu-gcc-13" >&2; exit 1; }; \
    for pinned in $TOOLCHAIN; do \
      name="${pinned%%=*}" want="${pinned#*=}"; \
      got="$(dpkg-query -W -f='${db:Status-Status} ${Version}' "$name" 2> /dev/null)" || got="not installed"; \
      [ "$got" = "installed $want" ] || { echo "the launcher's toolchain: the image holds $name ${got#installed }, and the Dockerfile records $want" >&2; exit 1; }; \
      echo "the launcher's toolchain: $name $want"; \
    done; \
    removed="$(cat /usr/share/oss-verify-tests/toolchain-removed)"; \
    if [ -n "$removed" ]; then printf '%s\n' "$removed" | sed "s/^/the launcher's toolchain: its install removed /"; else echo "the launcher's toolchain: its install removed no package"; fi; \
    cc_dir="$(mktemp -d)"; \
    env -i PATH=/usr/local/bin:/usr/bin:/bin /usr/bin/cc -static -O2 -Wall -Werror -v -o "$cc_dir/static" /tmp/static.c 2> "$cc_dir/cc.log" || { cat "$cc_dir/cc.log" >&2; exit 1; }; \
    ran=("$driver"); \
    for p in $(sed -n 's/^ \([^ ]*\) .*/\1/p' "$cc_dir/cc.log") "$(/usr/bin/cc -print-prog-name=ld)"; do ran+=("$(env -i PATH=/usr/local/bin:/usr/bin:/bin /bin/sh -c 'command -v "$1"' sh "$p")"); done; \
    ran+=($(sed -n 's/.* -plugin \([^ ]*\) .*/\1/p' "$cc_dir/cc.log")); \
    used=("${ran[@]}"); \
    for p in "${ran[@]}"; do used+=($(ldd "$p" | sed -n 's|.* => \(/[^ ]*\) .*|\1|p; s|^\t\(/[^ ]*\) .*|\1|p')); done; \
    for f in libc.a libgcc.a libgcc_eh.a; do used+=("$(/usr/bin/cc -print-file-name="$f")"); done; \
    for p in $(readlink -f "${used[@]}" | sort -u); do \
      owner="$(dpkg -S "$p" 2> /dev/null || dpkg -S "${p#/usr}" 2> /dev/null)" || owner="no package: "; \
      owner="${owner%%: *}"; \
      case " $TOOLCHAIN " in \
        *" ${owner%:*}="*) echo "the launcher's toolchain: cc -static runs or loads $p, of ${owner%:*}" ;; \
        *) echo "the launcher's toolchain: cc -static runs or loads $p, of ${owner%:*}, a package the Dockerfile records no version of" >&2; exit 1 ;; \
      esac; \
    done; \
    rm -rf "$cc_dir"; \
    programs='git --version; jq --version; zstd --version; openssl version; patch --version | sed -n 1p; rg --version | sed -n 1p; readelf --version | sed -n 1p; dash -c "echo dash runs"; flock --version; xz --version | sed -n 1p; bzip2 --help 2>&1 | sed -n 1p; pigz --version 2>&1; systemctl --version | sed -n 1p; llvm-objdump-18 --version | sed -n "/LLVM version/p"; llvm-nm-18 --version | sed -n "/LLVM version/p"; gpgv --version | sed -n 1p; cc --version | sed -n 1p; find --version | sed -n 1p; sed --version | sed -n 1p; sort --version | sed -n 1p'; \
    for i in $(seq 0 $((MAX_RUNNERS - 1))); do \
      id="$((RUNNER_UID_BASE + i))"; \
      want="runner-$i:x:$id:$id::/tmp:/usr/sbin/nologin"; \
      got="$(getent passwd "$id")" || got="no passwd entry"; \
      [ "$got" = "$want" ] || { echo "uid $id: $got, want $want" >&2; exit 1; }; \
      want="runner-$i:x:$id:"; \
      got="$(getent group "$id")" || got="no group entry"; \
      [ "$got" = "$want" ] || { echo "gid $id: $got, want $want" >&2; exit 1; }; \
      got="$(action python3 --version)"; \
      case "$got" in "Python 3.12."*) ;; *) echo "uid $id: python3 is $got, want 3.12" >&2; exit 1 ;; esac; \
      got="$(action git --version)"; \
      [ "$(printf '%s\n' 2.44 "${got#git version }" | sort -V | sed -n 1p)" = 2.44 ] || { echo "uid $id: $got, want 2.44 or later" >&2; exit 1; }; \
      got="$(action sh -euc ' \
        d="$(mktemp -d /tmp/git.XXXXXX)"; \
        git -c init.defaultBranch=main init -q "$d/src"; \
        printf "lazy\n" > "$d/src/f"; \
        git -C "$d/src" add f; \
        git -C "$d/src" -c user.name=check -c user.email=check@invalid commit -q -m check; \
        git -C "$d/src" reset -q --hard --end-of-options HEAD; \
        git -C "$d/src" config uploadpack.allowFilter true; \
        git -C "$d/src" config uploadpack.allowAnySHA1InWant true; \
        blob="$(git -C "$d/src" rev-parse HEAD:f)"; \
        git clone -q --no-checkout --filter=blob:none "file://$d/src" "$d/clone"; \
        git --no-lazy-fetch -C "$d/clone" rev-parse -q --verify "HEAD^{commit}" > /dev/null; \
        got="$(printf "%s\n" "$blob" | GIT_NO_LAZY_FETCH=1 git -C "$d/clone" cat-file --batch-check)"; \
        [ "$got" = "$blob missing" ] || { echo "with lazy fetching off, cat-file --batch-check printed \"$got\", want \"$blob missing\"" >&2; exit 1; }; \
        git -C "$d/clone" cat-file -p "$blob"; \
        rm -rf "$d"')"; \
      [ "$got" = lazy ] || { echo "uid $id: git's lazy fetch printed '$got', want 'lazy'" >&2; exit 1; }; \
      got="$(action sh -euc ' \
        d="$(mktemp -d /tmp/pg.XXXXXX)"; \
        initdb --no-sync --no-instructions --auth=trust -D "$d/data" > "$d/initdb.log" || { cat "$d/initdb.log" >&2; exit 1; }; \
        pg_ctl -D "$d/data" -l "$d/server.log" -w -o "-c listen_addresses=127.0.0.1 -c port=54329 -c unix_socket_directories=$d" start > /dev/null || { cat "$d/server.log" >&2; exit 1; }; \
        psql -X -h 127.0.0.1 -p 54329 -d postgres -v ON_ERROR_STOP=1 -Atq -c "CREATE EXTENSION vector" -c "CREATE TABLE h (e halfvec(2))" -c "INSERT INTO h VALUES (array[1,2]::halfvec)" -c "SELECT current_user, extversion, e <-> array[4,6]::halfvec FROM h, pg_extension WHERE extname = '\''vector'\''"; \
        pg_ctl -D "$d/data" -w -m fast stop > /dev/null; \
        rm -rf "$d"')"; \
      [ "$got" = "runner-$i|$PGVECTOR_VERSION|5" ] || { echo "uid $id: PostgreSQL answered '$got', want 'runner-$i|$PGVECTOR_VERSION|5'" >&2; exit 1; }; \
      got="$(shared /bin/sh -euc ' \
        d="$(mktemp -d /tmp/shared.XXXXXX)"; \
        cd "$d"; \
        env PATH=/usr/local/bin:/usr/bin:/bin /usr/bin/cc -static -O2 -Wall -Werror -o static /tmp/static.c; \
        LC_ALL=C readelf -d static | grep -qxF "There is no dynamic section in this file." || { echo "cc -static wrote a program with a dynamic section" >&2; exit 1; }; \
        ./static; \
        mkdir -p v/a; \
        : > v/a/b.v; : > v/B.v; : > v/c.v; : > v/d.txt; \
        list="$(mktemp)"; \
        cd v; \
        find . -type f -name "*.v" | sed "s|^\./||" | LC_ALL=C sort > "$list"; \
        cat "$list"; \
        rm -rf "$d" "$list"')"; \
      [ "$got" = $'static 7\nB.v\na/b.v\nc.v' ] || { echo "uid $id: the shared pool's static build and scan printed '$got', want 'static 7', 'B.v', 'a/b.v' and 'c.v'" >&2; exit 1; }; \
      got="$(shared "${golden[@]}" -c 'import subprocess, sys; subprocess.run(["git", "--version"], check=True, capture_output=True); print("%d.%d %s" % (*sys.version_info[:2], sys.prefix))')"; \
      [ "$got" = "3.12 /usr" ] || { echo "uid $id: /usr/local/bin/python3, run as the golden checks run it, printed '$got', want '3.12 /usr'" >&2; exit 1; }; \
      action bash -euo pipefail -c "$programs" > /dev/null; \
    done; \
    action python3 --version; \
    action postgres --version; \
    action bash -euo pipefail -c "$programs"; \
    action python3 /tmp/third-party.py check; \
    shared "${golden[@]}" /tmp/third-party.py check; \
    echo "ids $RUNNER_UID_BASE to $id: each resolves, runs python3 3.12, runs git 2.44 or later with a lazy fetch, serves PostgreSQL with pgvector $PGVECTOR_VERSION and halfvec on 127.0.0.1 and runs each program; with no PATH, each builds and runs a static C program with the launcher's flags, lists .v files as the token scan does, and runs /usr/local/bin/python3 3.12 from /usr, which finds git; python3 and /usr/local/bin/python3 find no third-party Python"
