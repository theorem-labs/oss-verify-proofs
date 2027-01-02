"""The wheels of tools/oft/requirements.txt that the checker image's CPython 3.12 takes, as data: each by its file
name, SHA-256 and size, as PyPI's JSON gives them for the hash that the requirements file pins. The PYDEPS action takes
each from the build service's store by its digest, and a CI command reads this file as data and writes each wheel that
the store lacks, so it holds literals alone."""

WHEELS = [
    {"file": "idna-3.20-py3-none-any.whl", "sha256": "ab7ae7122974553370f0bdb919e1a960b2cd1bc1ef0276416d896db81c14582c", "size": 69583},
    {"file": "pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", "sha256": "ba1cc08a7ccde2d2ec775841541641e4548226580ab850948cbfda66a1befcdc", "size": 807870},
]
