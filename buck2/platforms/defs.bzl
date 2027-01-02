"""Execution platforms on the build service.

Every action runs remotely and nothing runs on the client: a client that cannot reach the service
fails the build, and never builds locally. The service's workers write each result to its action
cache; the client uploads none.

The values that choose the service's pools are the checkout's own: the section ossv_platforms of
the Buck2 configuration, which this tree's .buckconfig does not hold. A platform whose value is
missing fails its analysis, so a build without them stops before it sends an action.
"""

# The service's memory classes, each a runner shape: the Rocq pools have all three.
MEMORY_CLASSES = ["small", "std", "large"]

# What a rule's exec_compatible_with names for an action that runs in the shared pool's image, whose one
# runner shape is `std` (buck2/platforms/BUCK); such an action takes its environment from shared_env().
IN_IMAGE = ["root//buck2/platforms:image", "root//buck2/platforms:std"]

IN_CHECKER = ["root//buck2/platforms:py_checker"]

# The platforms of one image each, from which buck2/platforms/BUCK makes them: the image, and each other property. The
# image stands without `docker://`, since `oft lint` (rule links) refuses that and a host in one text. A build may run
# an action on such an image only where its base's table names the image, so a new image comes to main before a target
# asks for it.
IMAGE_PLATFORMS = {
    "builder_6a6b4816": {
        "image": "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b",
    },
    "builder_6a6b4816_fast": {
        "image": "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:6a6b4816865c7ec61801ae0fcab6d9c81a599ffcb20616576a9c668abd8b0a7b",
        "core-speed": "fast",
    },
    "builder_ad8a4572": {
        "image": "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain-rust@sha256:ad8a4572d32dcb70ea3c4ac90e0c4d9c4ecd5cc61721792b0b456b748469e48f",
    },
    "checker-751c2517": {
        "image": "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:751c2517310034b86f4c9d8f1d979dc85bfeda6da330199a5a510286b7533615",
    },
}

# The platforms that the service's action router sends to the shared pool, worker-ci-std-warm, or, with `core-speed`, to
# the pool of that speed: each platform of buck2/platforms that has the `image` constraint or a container-image
# property. This tree holds no copy of the router's map of pools, so a test
# (buck2/rules/rocq/tests/test_shared_epoch.py) requires this list to be exactly those platforms, read from
# buck2/platforms.
SHARED_POOL_PLATFORMS = [
    "root//buck2/platforms:checker",
    "root//buck2/platforms:shared",
    "root//buck2/platforms:tests",
    "root//buck2/platforms:builder_6a6b4816",
    "root//buck2/platforms:builder_6a6b4816_fast",
    "root//buck2/platforms:builder_ad8a4572",
    "root//buck2/platforms:checker-751c2517",
]

def shared_env() -> dict[str, str]:
    """The command environment of every action on a platform of SHARED_POOL_PLATFORMS, merged at each call as
    `shared_env() | own_env`. A change of the pool's runner moves no action key, and the router refuses beside an
    image each property that it does not know, so this value is the pool's epoch: a change of it alone moves the key
    of every action on the pool once, and of no action off it."""
    return {"OSSV_SHARED_EPOCH": "0"}

# The section of the Buck2 configuration that holds the platforms' values.
SECTION = "ossv_platforms"

def _remote_platform_impl(ctx: AnalysisContext) -> list[Provider]:
    if ctx.attrs.missing:
        fail("{}: the Buck2 configuration has no value of {} in the section [{}]: set it in a configuration file of the checkout, or with -c {}.<key>=<value>".format(
            ctx.label.raw_target(),
            ", ".join(ctx.attrs.missing),
            SECTION,
            SECTION,
        ))
    constraints = {}
    for dep in ctx.attrs.constraints:
        value = dep[ConstraintValueInfo]
        constraints[value.setting.label] = value
    return [
        DefaultInfo(),
        ExecutionPlatformInfo(
            label = ctx.label.raw_target(),
            configuration = ConfigurationInfo(constraints = constraints, values = {}),
            executor_config = CommandExecutorConfig(
                local_enabled = False,
                remote_enabled = True,
                remote_cache_enabled = True,
                allow_cache_uploads = False,
                remote_execution_properties = ctx.attrs.properties,
                remote_execution_use_case = "buck2-default",
                remote_output_paths = "output_paths",
            ),
        ),
    ]

_remote_platform = rule(
    impl = _remote_platform_impl,
    attrs = {
        "constraints": attrs.list(attrs.dep(providers = [ConstraintValueInfo])),
        "missing": attrs.list(attrs.string(), doc = "The keys of the section ossv_platforms that the configuration lacks."),
        "properties": attrs.dict(attrs.string(), attrs.string(), doc = "The REv2 platform properties that select the service's pool."),
    },
)

def remote_platform(name, constraints, properties = {}, configured = {}, **kwargs):
    """A platform of `properties` and of `configured`, each property there read from its key of the section ossv_platforms."""
    values = dict(properties)
    missing = []
    for prop, key in configured.items():
        value = read_config(SECTION, key)
        if value == None:
            missing.append(key)
        else:
            values[prop] = value
    _remote_platform(
        name = name,
        constraints = constraints,
        properties = values,
        missing = missing,
        **kwargs
    )

def _execution_platforms_impl(ctx: AnalysisContext) -> list[Provider]:
    return [
        DefaultInfo(),
        ExecutionPlatformRegistrationInfo(platforms = [dep[ExecutionPlatformInfo] for dep in ctx.attrs.platforms]),
    ]

execution_platforms = rule(
    impl = _execution_platforms_impl,
    attrs = {"platforms": attrs.list(attrs.dep(providers = [ExecutionPlatformInfo]))},
)
