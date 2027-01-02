"""The files from outside the tree that the tool tests read, as data: OUTSIDE maps each row's name to ("public", URL,
SHA-256, size, unpack), a download from a host that the store step's code names, unpack True for an archive that an
action unpacks before the test reads it, or to ("client", size) for a client file of client_pins.py's FILES that is no
public release, today remotetool alone, whose tool is the row's name: FILES gives its SHA-256 and its path, so that each
client pin keeps its one copy, and the row gives its size, which FILES lacks, and after it, once there is one, the URL
of its public copy, of a host as a public row's. A test target takes a row by its name, and the CI command's fetch reads
this file as data and puts each row that the build service's store lacks: a public row from its URL, whose SHA-256 and
size decide, and a client row from its path on the machine that runs the step, else, in a merge group, from its public
copy or, where it names none, from our pre-release pinned-inputs-v1, which someone must have put it into by hand, and in
any other run from cas_client.py's cached copy, where its SHA-256 and size are the pin's. Where a pin of the
tree holds a file by its hash alone, the store step ties the row to that pin, and its check holds the two equal. The Go
module files are those that a Go build of a test fetches from proxy.golang.org, which the test lays as a file module
proxy. A name is a row here or a set of commit_inputs.bzl's ARCHIVE_SETS, never both. The buck2 row is the x86_64
archive because the tool-test actions run in the pinned x86_64 tests image, even when the store step's host has another
machine architecture. The jj row is the x86_64 musl release archive; a test that runs jj lays it unpacked and runs its
./jj member. The grpcurl row is the release archive of the grpcurl that client_pins.py pins (outside.py's HASH_PINS),
which its test lays unpacked. The btd row is the release archive of the program that run.py pins, which its test lays
unpacked too."""

OUTSIDE = {
    "btd": (
        "public",
        "https://github.com/facebookincubator/buck2-change-detector/releases/download/2026-10-15/btd-x86_64-unknown-linux-musl.tar.gz",
        "140d9449c99affdd58c264c3873f9b67fa5ca10de100cbbeae64991bd5c5d526",
        2191091,
        True,
    ),
    "buck2": (
        "public",
        "https://github.com/theorem-labs/buck2/releases/download/release%2F2026-12-24.1/buck2-x86_64-unknown-linux-gnu.zst",
        "63a8fdc77688a7c0d6dd1ea187395d757c46f978cbfac594d2300533648954d0",
        43560941,
        False,
    ),
    "crane": (
        "public",
        "https://github.com/google/go-containerregistry/releases/download/v0.22.1/go-containerregistry_Linux_x86_64.tar.gz",
        "0ab7a1d6932a213aed964ce97666c3077fe691c8606413674a8b3e0b9ec4cda0",
        16496784,
        True,
    ),
    "gh-asset": (
        "public",
        "https://github.com/cli/cli/releases/download/v2.103.3/gh_2.103.3_linux_amd64.tar.gz",
        "4c806978ffce1cec70853302a56d70ac6da4f19bae7adca4e1a8ab00633dd91d",
        15031972,
        False,
    ),
    "gh-aw": (
        "public",
        "https://github.com/github/gh-aw/releases/download/v1.4.8/linux-amd64",
        "706ecc3eb412d19e0fa4059c87bf8e18c945e61d1e599792697e76886a567826",
        55873696,
        False,
    ),
    "gitleaks-asset": (
        "public",
        "https://github.com/gitleaks/gitleaks/releases/download/v8.30.1/gitleaks_8.30.1_linux_x64.tar.gz",
        "551f6fc83ea457d62a0d98237cbad105af8d557003051f41f3e7ca7b3f2470eb",
        8230402,
        False,
    ),
    "go-archive": (
        "public",
        "https://go.dev/dl/go1.26.8.linux-amd64.tar.gz",
        "d0f743b33e8d8945e6b1f432edd15785c70507121d6e2a723b21285eddf8b57b",
        66897291,
        False,
    ),
    "gopkg.in/yaml.v3/@v/v3.0.1.info": (
        "public",
        "https://proxy.golang.org/gopkg.in/yaml.v3/@v/v3.0.1.info",
        "0cdb0c9ac8c3b25dbd420a86ab27debfa469a8b48ee10560224704c2852ac6c0",
        50,
        False,
    ),
    "gopkg.in/yaml.v3/@v/v3.0.1.mod": (
        "public",
        "https://proxy.golang.org/gopkg.in/yaml.v3/@v/v3.0.1.mod",
        "21579860a20306fcf43b1bd234d1fba319499c77611b71c05f9bf3ba90dab939",
        95,
        False,
    ),
    "gopkg.in/yaml.v3/@v/v3.0.1.zip": (
        "public",
        "https://proxy.golang.org/gopkg.in/yaml.v3/@v/v3.0.1.zip",
        "aab8fbc4e6300ea08e6afe1caea18a21c90c79f489f52c53e2f20431f1a9a015",
        104623,
        False,
    ),
    "gripmock": (
        "public",
        "https://github.com/bavix/gripmock/releases/download/v3.24.1/gripmock-slim_3.24.1_linux_amd64.tar.gz",
        "ba05dcc54166897ce4e2adc509713d11a548090d02d6cc0a76ff18fb357da666",
        18644771,
        True,
    ),
    "grpcurl": (
        "public",
        "https://github.com/fullstorydev/grpcurl/releases/download/v1.9.4/grpcurl_1.9.4_linux_x86_64.tar.gz",
        "97e13d58d2733a0e62cd2571d1d5f0c02823f0d25282f08bddedf1ad9c5d1736",
        9968722,
        True,
    ),
    "hatchling-1.33.0-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/32/64/4afe5dd77b2939a93e8c9513f8082dbd049ecba9c1484a379a0f6ae29d6b/hatchling-1.33.0-py3-none-any.whl",
        "415290b84f464d2884303fca8974d38e7b85579069fab02a15db0828fbb1446d",
        78750,
        False,
    ),
    "idna-3.20-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/58/a2/bb081bab032533a855d44de1d56f8e8426114ff1ba5d1f07a438a0a654f8/idna-3.20-py3-none-any.whl",
        "ab7ae7122974553370f0bdb919e1a960b2cd1bc1ef0276416d896db81c14582c",
        69583,
        False,
    ),
    "image-debian-keyring": (
        "public",
        "https://snapshot.ubuntu.com/ubuntu/20261217T000000Z/pool/universe/d/debian-archive-keyring/debian-archive-keyring_2023.4ubuntu1_all.deb",
        "569ff79d0f53744f46ef22cc5f88b88180f95a21fd03c065d416b8de4d58efa0",
        168308,
        False,
    ),
    "image-gpgv": (
        "public",
        "https://snapshot.ubuntu.com/ubuntu/20261217T000000Z/pool/main/g/gnupg2/gpgv_2.4.4-2ubuntu17_amd64.deb",
        "59303f676f8002f2c82698ba76037f8dab4debad2c19619bf4d78bb817201a27",
        157184,
        False,
    ),
    "image-lz4": (
        "public",
        "https://snapshot.ubuntu.com/ubuntu/20261217T000000Z/pool/universe/l/lz4/lz4_1.9.4-1build1_amd64.deb",
        "934d9c51171b6ced1bcbbbb0b76e3db9e8eafd4ce788642f96a1163981b68c8a",
        93784,
        False,
    ),
    "jj": (
        "public",
        "https://github.com/jj-vcs/jj/releases/download/v0.46.0/jj-v0.46.0-x86_64-unknown-linux-musl.tar.gz",
        "fce0271158e665ceb82dc66c5eb95b1728649094e9133074f3b5baece345fc08",
        11110358,
        True,
    ),
    "packaging-26.3-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/63/34/ba1c580383c9eada3711951fef0795c80b829a078d72188184bcab9dd527/packaging-26.3-py3-none-any.whl",
        "d7193f7c8e4e93f444fde0262bf90af30e16fa0ad0ad44cb553c87339b23cd1c",
        129956,
        False,
    ),
    "pathspec-1.1.1-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/f1/d9/7fb5aa316bc299258e68c73ba3bddbc499654a07f151cba08f6153988714/pathspec-1.1.1-py3-none-any.whl",
        "a00ce642f577bf7f473932318056212bc4f8bfdf53128c78bbd5af0b9b20b189",
        57328,
        False,
    ),
    "pluggy-1.7.0-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/40/9e/2b38731e0fc536806f16490e1a12d7f0dc2a1235aa8cc07bcc75416a7daa/pluggy-1.7.0-py3-none-any.whl",
        "7dd7b0d8832ba3cb632c306926ded123429211b83641b35dc5c41ad2d34f9bec",
        27082,
        False,
    ),
    "pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl": (
        "public",
        "https://files.pythonhosted.org/packages/8b/9d/b3589d3877982d4f2329302ef98a8026e7f4443c765c46cfecc8858c6b4b/pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl",
        "ba1cc08a7ccde2d2ec775841541641e4548226580ab850948cbfda66a1befcdc",
        807870,
        False,
    ),
    "pyyaml-6.0.3-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl": (
        "public",
        "https://files.pythonhosted.org/packages/74/27/e5b8f34d02d9995b80abcef563ea1f8b56d20134d8f4e5e81733b1feceb2/pyyaml-6.0.3-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl",
        "0f29edc409a6392443abf94b9cf89ce99889a1dd5376d94316ae5145dfedd5d6",
        801626,
        False,
    ),
    "remotetool": ("client", 23278543),
    "shellcheck": (
        "public",
        "https://github.com/koalaman/shellcheck/releases/download/v0.11.0/shellcheck-v0.11.0.linux.x86_64.tar.xz",
        "8c3be12b05d5c177a04c29e3c78ce89ac86f1595681cab149b65b97c4e227198",
        2559196,
        True,
    ),
    "tomlkit-0.15.3-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/c3/49/6b0a22e69c844c0b18cb66c206bdd791693d0cf845badc5f84e6448f2192/tomlkit-0.15.3-py3-none-any.whl",
        "a83ce6de3b648e68dd9b50aabadad749ba823eb58b1d026f3c0a283c4767a9c1",
        55467,
        False,
    ),
    "trove_classifiers-2026.9.21.13-py3-none-any.whl": (
        "public",
        "https://files.pythonhosted.org/packages/30/81/0da8afb52a71d0a4f2bd3152357b1a441e393b286374802b9d3addab4ab5/trove_classifiers-2026.9.21.13-py3-none-any.whl",
        "8b1ff4f9c191b1040b71c37f1e445ab99732911e3cd91de52838453a854d7a17",
        14232,
        False,
    ),
    "uv": (
        "public",
        "https://files.pythonhosted.org/packages/5c/43/0688ff5142934238f2812e348f4a24e09b57d48bfb38dd8f850325a0d9de/uv-0.13.6-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl",
        "22759b8895e1103578de6fb4cd27e94b4399d021023378d29f01333717751fba",
        17333810,
        False,
    ),
}
