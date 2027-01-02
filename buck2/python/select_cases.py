"""The pytest plugin that picks a tool test action's cases from the items of its test file, by node id.

--ossv-only ID keeps the items whose node id is ID or starts with ID followed by `::`, --ossv-without ID drops them
(each option may be given again), and --ossv-part LO HI then keeps the items whose case_key is at least LO and below
HI, either of which may be `-` for no bound: gen.py bounds a file's parts by the same key. It applies them in
pytest_collection_modifyitems in each process that collects, so that a test made at import time or inherited is placed
by its own id and every pytest-xdist worker, which collects for itself from the arguments alone, keeps the same items.
It runs before the other hooks of that name, since pytest-xdist's loadgroup adds `@<group>` to each node id there.

A run that keeps none of the items of its file fails, as declared_skips.py fails each run of no test: a test that takes
its parameters from files that it finds has fewer of them where its action lost those files. Without --ossv-only, the
run then says so and names the command that drops from the timing table the rows of cases that are gone, since such a
row can bound a part that holds no case. A pytest-xdist worker hands those lines to the controller, whose output alone
is the action's.
"""

import os

import pytest

from case_key import case_key
from declared_skips import script_runs

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NONE_KEPT = """\
select_cases: this run keeps none of the %d cases of %s.
If a case or a parameter of it was deleted or renamed, drop its rows from the timing table and write the build file
again, from the root of the checkout:
  python3 -I buck2/python/make_times.py --drop-gone %s
If none was, the action lacks a file from which the test takes its cases."""
SAID = pytest.StashKey[str]()


def pytest_addoption(parser):
    group = parser.getgroup("ossv", "OSS Verify's tool test actions")
    group.addoption("--ossv-only", action="append", default=[], metavar="ID",
                    help="keep only the items of this node id and those under it")
    group.addoption("--ossv-without", action="append", default=[], metavar="ID",
                    help="drop the items of this node id and those under it")
    group.addoption("--ossv-part", nargs=2, metavar=("LO", "HI"),
                    help="keep the items whose case key is at least LO and below HI, `-` for no bound")


def named(nodeid, ids):
    return any(nodeid == i or nodeid.startswith(i + "::") for i in ids)


@pytest.hookimpl(tryfirst=True)
def pytest_collection_modifyitems(config, items):
    only, without = config.getoption("ossv_only"), config.getoption("ossv_without")
    lo, hi = config.getoption("ossv_part") or ("-", "-")
    kept = [item for item in items
            if (not only or named(item.nodeid, only)) and not named(item.nodeid, without)
            and (lo == "-" or case_key(item.nodeid) >= lo) and (hi == "-" or case_key(item.nodeid) < hi)]
    cases = [item for item in items if not script_runs(item.nodeid)]
    if cases and not only and all(script_runs(item.nodeid) for item in kept):
        file = os.path.relpath(os.path.join(config.rootpath, cases[-1].nodeid.split("::")[0]), ROOT)
        said = NONE_KEPT % (len(cases), file, file)
        if hasattr(config, "workeroutput"):
            config.workeroutput["ossv_none_kept"] = said
        else:
            config.stash[SAID] = said
    if len(kept) < len(items):
        keep = set(map(id, kept))
        config.hook.pytest_deselected(items=[item for item in items if id(item) not in keep])
        items[:] = kept


@pytest.hookimpl(optionalhook=True)
def pytest_testnodedown(node):
    # a worker that crashed has no workeroutput
    said = getattr(node, "workeroutput", {}).get("ossv_none_kept")
    if said:
        node.config.stash[SAID] = said


def pytest_terminal_summary(terminalreporter, config):
    if SAID in config.stash:
        terminalreporter.write_line(config.stash[SAID])
