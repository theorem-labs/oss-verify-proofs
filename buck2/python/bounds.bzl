"""The bounds of one tool-test action. buck2/python/gen.py splits a test file whose time passes BOUND_S into parts, each
at most BOUND_S by its package's test-times.tsv, refuses a test action that it plans over CEILING_S, and reads both from
this file's syntax tree, so they stay literals. TIMEOUT_S is every test action's one timeout: a fixed value of the rule,
so that an agent's action and CI's for the same inputs keep the same key."""

BOUND_S = 60

# The most seconds gen.py may plan for one test action, uncut unit included.
CEILING_S = 90

TIMEOUT_S = 4 * BOUND_S

# The most seconds that run_test.py gives a test, from its own start. The service cuts an action off at TIMEOUT_S with
# none of its output, so run_test.py ends it first and says which cases still ran.
TEST_TIMEOUT_S = TIMEOUT_S - 10
