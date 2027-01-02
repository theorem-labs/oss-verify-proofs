"""The command that compiles the static launcher from launch.c: the compiler, its flags, the output's name and PATH.

defs.bzl's rocq_static_program loads it. Each value is a literal that is also JSON, whole on the line of its name, so
that a shell script can read it from a git blob: `sed -n 's/^LAUNCH_FLAGS = //p' | jq -r '.[]'`.

A change of this file stands for a change of the launcher, so it holds nothing that moves the action's key alone, such
as the shared pool's epoch (buck2/platforms/defs.bzl, shared_env).
"""

LAUNCH_CC = "/usr/bin/cc"
LAUNCH_FLAGS = ["-static", "-O2", "-Wall", "-Werror"]

# The rule names each program's output after its target, `launch` here, and loads no name.
LAUNCH_OUTPUT = "launch"

# The shared pool's image gives an action no PATH, and the compiler finds its assembler and linker on it.
LAUNCH_PATH = "/usr/local/bin:/usr/bin:/bin"
