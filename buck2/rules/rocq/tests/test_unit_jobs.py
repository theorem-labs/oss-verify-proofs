"""unit_check.proof_jobs, how many proofs the build part's check runs at once, over planted /proc/self/mountinfo and
/proc/self/cgroup files and the cgroup2 folders that they name (planted_cgroups), on the node that an action on the
service sees, whose totals may not size the count. test_unit_check takes DRIVER, GIB, SERVICE, driver and
planted_cgroups from here."""
import builtins
import importlib.util
import io
import os
import shutil
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
DRIVER = os.path.join(os.path.dirname(HERE), "unit_check.py")
GIB = 1 << 30
# The service's cgroups as an action there sees them (planted_cgroups): cgroup2 mounted at /dev/cgroup from its root,
# and the action's cgroup that root, 0::/.
SERVICE = ([("cgroup2", "/", "dev/cgroup", "rw")], ["0::/"])
# The node's CPUs and memory as an action on the service sees them, which give 62 proofs of 12 GiB at once.
NODE_CPUS, NODE_BYTES = 96, 811 * 10 ** 9


def driver():
    """unit_check.py as a module of this process."""
    spec = importlib.util.spec_from_file_location("unit_check", DRIVER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def escaped(path):
    """path as /proc/self/mountinfo writes it: each blank, tab, newline and backslash as \\ooo."""
    return "".join("\\%03o" % ord(c) if c in " \t\n\\" else c for c in path)


def planted_cgroups(top, mounts, lines, files):
    """Lay in top what proof_jobs reads (unit_check.MOUNTINFO and PROC_CGROUP): mountinfo, a mount of each (fs type,
    root, mount point under top, options) of mounts after the root file system's, its paths escaped as the kernel
    escapes them, and cgroup, each line of lines; and each file of files, {path under top: text or bytes}. Returns
    (mountinfo, cgroup)."""
    for rel, text in files.items():
        os.makedirs(os.path.dirname(os.path.join(top, rel)), exist_ok=True)
        with open(os.path.join(top, rel), "wb") as f:
            f.write(text if isinstance(text, bytes) else text.encode())
    mountinfo, cgroup = os.path.join(top, "mountinfo"), os.path.join(top, "cgroup")
    with open(mountinfo, "w") as f:
        f.write("1 0 8:1 / / rw,relatime - ext4 /dev/root rw\n")
        for n, (fstype, root, point, options) in enumerate(mounts, 2):
            f.write("%d 1 0:%d %s %s ro,nosuid shared:%d - %s %s %s\n"
                    % (n, n, escaped(root), escaped(os.path.join(top, point)), n, fstype, fstype, options))
    with open(cgroup, "w") as f:
        f.write("".join(line + "\n" for line in lines))
    return mountinfo, cgroup


class JobCount(unittest.TestCase):
    """proof_jobs over planted cgroups (planted_cgroups) on the node's CPUs and memory (NODE_CPUS, NODE_BYTES), the
    first through os.sched_getaffinity, os.cpu_count and os.sysconf, and with every open of a file outside the planted
    folder refused, so that a driver that counts the node's totals fails: the CPU quota of the process's own
    cgroup2 folder, no more than that folder's memory limit holds at G GiB a proof; and 1 where a file cannot be read or
    nothing limits the CPUs or the memory, where the node's totals give 62 at G = 12."""
    UNREAD = "1 proof(s) at once at 12 GiB a proof, as this process cannot read both limits of its own: "

    def setUp(self):
        self.top = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.top)
        self.drv = driver()
        node = {"SC_PAGE_SIZE": 4096, "SC_PHYS_PAGES": NODE_BYTES // 4096, "SC_NPROCESSORS_ONLN": NODE_CPUS}
        for p in (mock.patch.object(os, "sched_getaffinity", return_value=set(range(NODE_CPUS))),
                  mock.patch.object(os, "cpu_count", return_value=NODE_CPUS),
                  mock.patch.object(os, "sysconf", side_effect=node.__getitem__)):
            p.start()
            self.addCleanup(p.stop)

    def count(self):
        """(proof_jobs' count at 12 GiB a proof, what it said), each open of a file outside self.top refused."""
        outside = []

        def planted(real):
            def opened(file, *args, **kwargs):
                if not isinstance(file, int) and not os.path.abspath(os.fsdecode(file)).startswith(self.top + os.sep):
                    outside.append(os.fsdecode(file))
                    raise AssertionError("proof_jobs opened %s, outside the planted cgroups" % os.fsdecode(file))
                return real(file, *args, **kwargs)
            return opened

        err = io.StringIO()
        with mock.patch.object(builtins, "open", planted(builtins.open)), \
                mock.patch.object(io, "open", planted(io.open)), mock.patch.object(os, "open", planted(os.open)):
            jobs = self.drv.proof_jobs(12, err)
        self.assertEqual(outside, [], "proof_jobs opened files outside the planted cgroups")
        return jobs, err.getvalue()

    def jobs(self, files, cgroups=SERVICE):
        """(the count, what proof_jobs said, the folder of the planted files) over cgroups, (mounts, lines) as
        planted_cgroups takes them, and files."""
        top = tempfile.mkdtemp(dir=self.top)
        self.drv.MOUNTINFO, self.drv.PROC_CGROUP = planted_cgroups(top, *cgroups, files)
        return self.count() + (top,)

    def service(self, cpu_max, memory_max):
        """jobs over the service's form (SERVICE), its folder's cpu.max and memory.max as given, None for no file."""
        limits = (("cpu.max", cpu_max), ("memory.max", memory_max))
        return self.jobs({"dev/cgroup/" + name: text for name, text in limits if text is not None})

    def test_a_quota_of_4_cpus_and_32_gib_run_2_proofs_of_12_gib_at_once(self):
        """The action's cgroup as the service shows it, on workers that hold a container to its CPUs by a quota."""
        jobs, said, top = self.service("400000 100000\n", "34359738368\n")
        folder = os.path.join(top, "dev", "cgroup")
        self.assertEqual((jobs, said), (2, "2 proof(s) at once at 12 GiB a proof, from this process's own limits: 4 "
                                           "CPU(s), %s/cpu.max reads 400000 100000 and this process may run on 96 "
                                           "of 96 CPUs; 34359738368 bytes of memory, %s/memory.max reads "
                                           "34359738368\n" % (folder, folder)))

    def test_either_limit_not_set_or_not_readable_gives_1(self):
        """cpu.max readable with memory.max `max` or not there, memory.max readable with cpu.max `max`, not there or no
        quota, neither, no cgroup2 mount and no mountinfo: 1 proof at once, and the line says why, where the node's
        totals give 62."""
        cpu, memory = "3200000 100000\n", "%d\n" % (320 * GIB)
        for case, cpu_max, memory_max in (("memory.max max", cpu, "max\n"), ("no memory.max", cpu, None),
                                          ("cpu.max max", "max 100000\n", memory), ("no cpu.max", None, memory),
                                          ("cpu.max no quota", "lots\n", memory), ("neither", None, None)):
            with self.subTest(case):
                jobs, said, top = self.service(cpu_max, memory_max)
                self.assertEqual(jobs, 1, said)
                self.assertTrue(said.startswith(self.UNREAD), said)
                if case == "memory.max max":
                    folder = os.path.join(top, "dev", "cgroup")
                    self.assertEqual(said, self.UNREAD + "32 CPU(s), %s/cpu.max reads 3200000 100000 and this "
                                                         "process may run on 96 of 96 CPUs; no memory limit, "
                                                         "%s/memory.max reads max\n" % (folder, folder))
        with self.subTest("no cgroup2 mount"):
            jobs, said, _top = self.jobs({"dev/cgroup/cpu.max": cpu, "dev/cgroup/memory.max": memory},
                                         cgroups=([], ["0::/"]))
            self.assertEqual((jobs, said), (1, self.UNREAD + "no CPU limit, this process sees no cgroup2 folder of its "
                                                "own; no memory limit, this process sees no cgroup2 folder of its "
                                                "own\n"))
        with self.subTest("no mountinfo"):
            self.drv.MOUNTINFO = os.path.join(self.top, "no-mountinfo")
            jobs, said = self.count()
            self.assertEqual(jobs, 1, said)
            self.assertTrue(said.startswith(self.UNREAD + "no CPU limit, no cgroup of this process is readable: "
                                                          "[Errno 2] "), said)


if __name__ == "__main__":
    unittest.main()
