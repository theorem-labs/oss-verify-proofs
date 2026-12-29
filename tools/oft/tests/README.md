fixtures/tree is a small tree in the old layout (layout.OLD), used by the tests of tools/oft.  Everything in it is a
stand-in written for the tests: the build digests and sizes, the patch, the witness, the statuses, the
harness sources, the distribution body, zlib/checksum_fuzzer's plain symbol fact (three functions, one of size 0,
a data object and two sections, hashes of no bytes) and theories/*.v.  fixtures/findings is a findings/ directory that
the tests lay over a copy of it (helpers.add_findings): one stand-in finding of zlib/checksum_fuzzer, its
runs, its patch and the unpatched binaries' pins.  None of it describes a real build or a real finding.
fixtures/elf holds real builds: a tiny riscv64 program, two.c, compiled and linked in the toolchain image
into the unstripped and stripped twins that test_symbols reads, with its line table; and computed_goto_global.c and
computed_goto_biased.c, GNU C computed gotos that GCC 13.3 compiles with label differences, linked into the .elf files
whose masking test_symbols checks; its README.md says how.
fixtures/libreac holds two symbol facts of real builds, libreac's fuzz_pcap plain build of 1.8.0 and of 1.9.0, cut to
six functions, which test_classify reads; its README.md says how make.py computed them from the two stripped binaries.
