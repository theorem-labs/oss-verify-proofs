"""The flags that the compiles of a Rocq toolchain declare, by the toolchain's target: each compile adds them after its
theory's own flags, and the unit check's flag guard allows them beyond check.PROOF_FLAGS, though it refuses the option
that skips the kernel's check at Qed in any form, and each unsound flag among them as among the theory's own. A
toolchain that no key names declares none. This file alone gives them, so each change of it widens what the guard
allows.
"""

DECLARED_FLAGS = {}
