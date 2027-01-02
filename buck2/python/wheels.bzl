"""The wheels of buck2/python/uv.lock that the test image's CPython 3.12 takes, as data: each by its file name,
SHA-256 and size, one for each package version that a group of the lock reaches. buck2/python/wheels.py writes this
file from the lock, and the CI command's fetch reads it as data (run.py's WHEEL_PIN_FILES), so it holds literals
alone."""

WHEELS = [
    {"file": "capstone-5.0.9-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", "sha256": "273fd8d747d2e35c88f91450be51a603ecfaafb00d96d9f315dcb8689c86193e", "size": 1485316},
    {"file": "execnet-2.1.2-py3-none-any.whl", "sha256": "67fba928dd5a544b783f6056f449e5e3931a5c378b128bc18501f7ea79e296ec", "size": 40708},
    {"file": "google_crc32c-1.9.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", "sha256": "3abb18297d9ef0ab120531838be0e6d68c9fa876570e11c229c48f2edac23ce7", "size": 36347},
    {"file": "idna-3.20-py3-none-any.whl", "sha256": "ab7ae7122974553370f0bdb919e1a960b2cd1bc1ef0276416d896db81c14582c", "size": 69583},
    {"file": "iniconfig-2.3.1-py3-none-any.whl", "sha256": "9121e2c1fdb355232495be3194c8dfe87ccc2d5dee45947b78e68f499790d7a7", "size": 7552},
    {"file": "markdown_it_py-4.4.0-py3-none-any.whl", "sha256": "54aabf22be5c222fb6267aa11bed4c616658c7cee1ba0dc9bd87a1e3258395ad", "size": 100181},
    {"file": "mdurl-0.1.2-py3-none-any.whl", "sha256": "84008a41e51615a49fc9966191ff91509e3c40b939176e643fd50a5c2196b8f8", "size": 9979},
    {"file": "packaging-26.3-py3-none-any.whl", "sha256": "d7193f7c8e4e93f444fde0262bf90af30e16fa0ad0ad44cb553c87339b23cd1c", "size": 129956},
    {"file": "pip-26.3.1-py3-none-any.whl", "sha256": "5a08f47025d7d2502ca1434017098ba9ad26ab253cbfde8065aa4accc0d22afb", "size": 1951159},
    {"file": "pluggy-1.7.0-py3-none-any.whl", "sha256": "7dd7b0d8832ba3cb632c306926ded123429211b83641b35dc5c41ad2d34f9bec", "size": 27082},
    {"file": "pyelftools-0.33-py3-none-any.whl", "sha256": "f215ad5f47d3f1373a21496a6c9e0707c622840d0622f23ff7ce08678b020036", "size": 201178},
    {"file": "pygments-2.21.0-py3-none-any.whl", "sha256": "2363c69b61c4a97c838da3b130dcd6468f4848992b21a82f2a63ec34377137d9", "size": 1250147},
    {"file": "pytest-9.1.1-py3-none-any.whl", "sha256": "37a86b45efb9a47a61a36449063e8e18d0cab3161329fc099eb21783169c4f0c", "size": 386536},
    {"file": "pytest_xdist-3.8.0-py3-none-any.whl", "sha256": "202ca578cfeb7370784a8c33d6d05bc6e13b4f25b5053c30a152269fd10f0b88", "size": 46396},
    {"file": "pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", "sha256": "ba1cc08a7ccde2d2ec775841541641e4548226580ab850948cbfda66a1befcdc", "size": 807870},
    {"file": "ruff-0.17.3-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", "sha256": "7fa4b0f931cdbcb8a52044f370a3eb429fb42eb88807b0e800fcaa98dd42b24e", "size": 10577491},
    {"file": "zstandard-0.25.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", "sha256": "5a56ba0db2d244117ed744dfa8f6f5b366e14148e00de44723413b2f3938a902", "size": 5546993},
]
