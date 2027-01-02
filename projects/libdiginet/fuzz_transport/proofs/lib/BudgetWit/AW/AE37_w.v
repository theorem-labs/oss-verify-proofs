(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AE37.v, with its module paths changed, names TfibSyms -> GrantSyms and its addresses moved to libreac/fuzz_grant's ASan build; shw_ok takes each window byte from a constant shadow cell or a range start-up leaves marked usable. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_grant/lib/A/AE37.v (donor image sha256 c2c7559b29bd), with its module paths changed and names GrantSyms -> TransportSyms; every image numeral re-derived for libdiginet/fuzz_transport.asan (sha256 e89be137db17b720) from cgif's lib/A/AE37.v by the rule of libreac/fuzz_decode's exitdrv method, ae37data.py (sha256 f16b8b1d6935; internal record) (the address map + symtab name, a .got slot by the pointer it holds, the shadow of the unit's own globals): the walk's globals array is fuzz_transport's 40 descriptors at 0xa8940 (LLVMFuzzerTestOneInput.SCALE, HOST, DESK, SPEC_BCAST, SPEC_OUI, .str, .str.2, op_frame.CMD, DESK2, NOTDD, OTHER, .str.4, BROADCAST, .str, .str.1, __const.LLVMFuzzerTestOneInput.io, SPEC_C24, SPEC_PC, op_frame.SRC, op_frame.DST, op_announce.NAME, personalities, g_cfg, g_raw, g_now, g_fail_next, g_last_counter, M, g_nq, g_ncmd, g_rx, g_s, GOT, g_rx_send, g_cmd, g_q, g_rx_fail, g_rx_times, g_rx_len, OW, all 8 fields), its shadow windows are those globals' and that array's; every odr_indicator is -1, so the exit writes no ODR byte and there is no ODR region. *)
(* Modified by Theorem Labs, 2026-11: made from A/AE37.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: a Strategy line has named definitions unfolded first in a comparison of terms, so
   that the other side is not computed. *)
(* Read from: fuzz_transport.asan (libdiginet/fuzz_transport asan) sha256 e89be137db17b720e0310addc2dcc601998945478a9102e6a9850b0566106350; unstripped twin sha256 86efc3a80314981197619c115e313dbde50e8b86a6c5fefad4e5cc420250c792 *)
(* Theorem Labs, 2026-11: cut to the declarations the usage path at 16 GiB uses. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import YK18_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK0k YK0s YK0n YP0n YK1d.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP08 YP03 YP04 YP0g YP01.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YG0v YO0f.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YK04 YA0i.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import YA0n_w YA0o_w YA0p_w YA0q_w YA0m_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YG00 YG0a YG01 YG0f.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import YG0n_w YG0d_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require Import AB1v AE34 AF0l AF0m.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import AE3g_w AE2p_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require Import AE3i.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import AE3h_w AE3m_w AE23_w AF0x_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.A Require Import AE20.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.BudgetWit.AW Require Import AE2y_w AE7f_w.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope bv_scope.
Open Scope Z_scope.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Notation tbl2 := tbl_x213 (only parsing).
Notation tbl2_ok := tbl_x213_ok (only parsing).
Definition x2_rodata : list (Z * Z * list (Z * N * Z)) :=
[ (0x103b0, 8, [(0, 8%N, 0xafffff00000fffff)]);
(0xa4070, 72, [(0, 8%N, 0x13c4a0); (8, 8%N, 0xa5f30); (16, 8%N, 0x13e528); (24, 8%N, 0xaa1f8); (32, 8%N, 0xac9f8);
(40, 8%N, 0xad6e8); (48, 8%N, 0xad6f0); (56, 8%N, 0xad6e0); (64, 8%N, 0xa5ef8)]);
(0xa4d08, 16, [(0, 8%N, 0xa8940); (8, 8%N, 0xa9340)]);
(0xa5ef8, 8, [(0, 8%N, 0x9d614)]);
(0xa8940, 2560, [(0, 8%N, 0x21000); (8, 8%N, 0x20); (16, 8%N, 0x40); (24, 8%N, 0x158c8);
(32, 8%N, 0x211a0); (40, 8%N, 0); (48, 8%N, 0); (56, 8%N, 0xffffffffffffffff);
(64, 8%N, 0x21040); (72, 8%N, 0x6); (80, 8%N, 0x20); (88, 8%N, 0x16f5b);
(96, 8%N, 0x211a0); (104, 8%N, 0); (112, 8%N, 0); (120, 8%N, 0xffffffffffffffff);
(128, 8%N, 0x21060); (136, 8%N, 0x6); (144, 8%N, 0x20); (152, 8%N, 0x10aed);
(160, 8%N, 0x211a0); (168, 8%N, 0); (176, 8%N, 0); (184, 8%N, 0xffffffffffffffff);
(192, 8%N, 0x21080); (200, 8%N, 0x6); (208, 8%N, 0x20); (216, 8%N, 0x13d6b);
(224, 8%N, 0x211a0); (232, 8%N, 0); (240, 8%N, 0); (248, 8%N, 0xffffffffffffffff);
(256, 8%N, 0x210a0); (264, 8%N, 0x3); (272, 8%N, 0x20); (280, 8%N, 0x113af);
(288, 8%N, 0x211a0); (296, 8%N, 0); (304, 8%N, 0); (312, 8%N, 0xffffffffffffffff);
(320, 8%N, 0x210c0); (328, 8%N, 0x9); (336, 8%N, 0x20); (344, 8%N, 0x1c1af);
(352, 8%N, 0x211a0); (360, 8%N, 0); (368, 8%N, 0); (376, 8%N, 0xffffffffffffffff);
(384, 8%N, 0x210e0); (392, 8%N, 0x9); (400, 8%N, 0x20); (408, 8%N, 0x2073d);
(416, 8%N, 0x211a0); (424, 8%N, 0); (432, 8%N, 0); (440, 8%N, 0xffffffffffffffff);
(448, 8%N, 0x21100); (456, 8%N, 0x7); (464, 8%N, 0x20); (472, 8%N, 0x1c1b4);
(480, 8%N, 0x211a0); (488, 8%N, 0); (496, 8%N, 0); (504, 8%N, 0xffffffffffffffff);
(512, 8%N, 0x21120); (520, 8%N, 0x6); (528, 8%N, 0x20); (536, 8%N, 0x1caf8);
(544, 8%N, 0x211a0); (552, 8%N, 0); (560, 8%N, 0); (568, 8%N, 0xffffffffffffffff);
(576, 8%N, 0x21140); (584, 8%N, 0x6); (592, 8%N, 0x20); (600, 8%N, 0x1ba12);
(608, 8%N, 0x211a0); (616, 8%N, 0); (624, 8%N, 0); (632, 8%N, 0xffffffffffffffff);
(640, 8%N, 0x21160); (648, 8%N, 0x6); (656, 8%N, 0x20); (664, 8%N, 0x188fd);
(672, 8%N, 0x211a0); (680, 8%N, 0); (688, 8%N, 0); (696, 8%N, 0xffffffffffffffff);
(704, 8%N, 0x21180); (712, 8%N, 0x6); (720, 8%N, 0x20); (728, 8%N, 0x1378b);
(736, 8%N, 0x211a0); (744, 8%N, 0); (752, 8%N, 0); (760, 8%N, 0xffffffffffffffff);
(768, 8%N, 0x211c0); (776, 8%N, 0x6); (784, 8%N, 0x20); (792, 8%N, 0x113c8);
(800, 8%N, 0x211e0); (808, 8%N, 0); (816, 8%N, 0); (824, 8%N, 0xffffffffffffffff);
(832, 8%N, 0x21200); (840, 8%N, 0x9); (848, 8%N, 0x20); (856, 8%N, 0x1c1af);
(864, 8%N, 0x21240); (872, 8%N, 0); (880, 8%N, 0); (888, 8%N, 0xffffffffffffffff);
(896, 8%N, 0x21220); (904, 8%N, 0x9); (912, 8%N, 0x20); (920, 8%N, 0x1e96d);
(928, 8%N, 0x21240); (936, 8%N, 0); (944, 8%N, 0); (952, 8%N, 0xffffffffffffffff);
(960, 8%N, 0xa3d60); (968, 8%N, 0x20); (976, 8%N, 0x40); (984, 8%N, 0x16711);
(992, 8%N, 0x211a0); (1000, 8%N, 0); (1008, 8%N, 0); (1016, 8%N, 0xffffffffffffffff);
(1024, 8%N, 0xa3da0); (1032, 8%N, 0x10); (1040, 8%N, 0x20); (1048, 8%N, 0x1982b);
(1056, 8%N, 0x211a0); (1064, 8%N, 0); (1072, 8%N, 0); (1080, 8%N, 0xffffffffffffffff);
(1088, 8%N, 0xa3dc0); (1096, 8%N, 0x10); (1104, 8%N, 0x20); (1112, 8%N, 0x16f6a);
(1120, 8%N, 0x211a0); (1128, 8%N, 0); (1136, 8%N, 0); (1144, 8%N, 0xffffffffffffffff);
(1152, 8%N, 0xa3de0); (1160, 8%N, 0x20); (1168, 8%N, 0x40); (1176, 8%N, 0x18e9f);
(1184, 8%N, 0x211a0); (1192, 8%N, 0); (1200, 8%N, 0); (1208, 8%N, 0xffffffffffffffff);
(1216, 8%N, 0xa3e20); (1224, 8%N, 0x20); (1232, 8%N, 0x40); (1240, 8%N, 0x19f72);
(1248, 8%N, 0x211a0); (1256, 8%N, 0); (1264, 8%N, 0); (1272, 8%N, 0xffffffffffffffff);
(1280, 8%N, 0xa3e60); (1288, 8%N, 0x18); (1296, 8%N, 0x40); (1304, 8%N, 0x19f7f);
(1312, 8%N, 0x211a0); (1320, 8%N, 0); (1328, 8%N, 0); (1336, 8%N, 0xffffffffffffffff);
(1344, 8%N, 0xa3ea0); (1352, 8%N, 0x30); (1360, 8%N, 0x60); (1368, 8%N, 0x1c1c1);
(1376, 8%N, 0x21240); (1384, 8%N, 0); (1392, 8%N, 0); (1400, 8%N, 0xffffffffffffffff);
(1408, 8%N, 0x5df080); (1416, 8%N, 0x3c); (1424, 8%N, 0x60); (1432, 8%N, 0x113a9);
(1440, 8%N, 0x211a0); (1448, 8%N, 0); (1456, 8%N, 0); (1464, 8%N, 0xffffffffffffffff);
(1472, 8%N, 0x5df0e0); (1480, 8%N, 0x4); (1488, 8%N, 0x20); (1496, 8%N, 0x1c1a9);
(1504, 8%N, 0x211a0); (1512, 8%N, 0); (1520, 8%N, 0); (1528, 8%N, 0xffffffffffffffff);
(1536, 8%N, 0x5df100); (1544, 8%N, 0x8); (1552, 8%N, 0x20); (1560, 8%N, 0x158e5);
(1568, 8%N, 0x211a0); (1576, 8%N, 0); (1584, 8%N, 0); (1592, 8%N, 0xffffffffffffffff);
(1600, 8%N, 0x5df120); (1608, 8%N, 0x1); (1616, 8%N, 0x20); (1624, 8%N, 0x15f97);
(1632, 8%N, 0x211a0); (1640, 8%N, 0); (1648, 8%N, 0); (1656, 8%N, 0xffffffffffffffff);
(1664, 8%N, 0x5df140); (1672, 8%N, 0x4); (1680, 8%N, 0x20); (1688, 8%N, 0x158eb);
(1696, 8%N, 0x211a0); (1704, 8%N, 0); (1712, 8%N, 0); (1720, 8%N, 0xffffffffffffffff);
(1728, 8%N, 0x5df160); (1736, 8%N, 0x670); (1744, 8%N, 0x800); (1752, 8%N, 0x14fb3);
(1760, 8%N, 0x211a0); (1768, 8%N, 0); (1776, 8%N, 0); (1784, 8%N, 0xffffffffffffffff);
(1792, 8%N, 0x5df960); (1800, 8%N, 0x4); (1808, 8%N, 0x20); (1816, 8%N, 0x16733);
(1824, 8%N, 0x211a0); (1832, 8%N, 0); (1840, 8%N, 0); (1848, 8%N, 0xffffffffffffffff);
(1856, 8%N, 0x5df980); (1864, 8%N, 0x4); (1872, 8%N, 0x20); (1880, 8%N, 0x2024f);
(1888, 8%N, 0x211a0); (1896, 8%N, 0); (1904, 8%N, 0); (1912, 8%N, 0xffffffffffffffff);
(1920, 8%N, 0x5df9a0); (1928, 8%N, 0x8); (1936, 8%N, 0x20); (1944, 8%N, 0x1fa64);
(1952, 8%N, 0x211a0); (1960, 8%N, 0); (1968, 8%N, 0); (1976, 8%N, 0xffffffffffffffff);
(1984, 8%N, 0x5df9c0); (1992, 8%N, 0x4758); (2000, 8%N, 0x5920); (2008, 8%N, 0x16f60);
(2016, 8%N, 0x211a0); (2024, 8%N, 0); (2032, 8%N, 0); (2040, 8%N, 0xffffffffffffffff);
(2048, 8%N, 0x5e52e0); (2056, 8%N, 0xe0); (2064, 8%N, 0x100); (2072, 8%N, 0x1e95f);
(2080, 8%N, 0x211a0); (2088, 8%N, 0); (2096, 8%N, 0); (2104, 8%N, 0xffffffffffffffff);
(2112, 8%N, 0x5e53e0); (2120, 8%N, 0x4); (2128, 8%N, 0x20); (2136, 8%N, 0x14820);
(2144, 8%N, 0x211a0); (2152, 8%N, 0); (2160, 8%N, 0); (2168, 8%N, 0xffffffffffffffff);
(2176, 8%N, 0x5e5400); (2184, 8%N, 0xa000); (2192, 8%N, 0xc800); (2200, 8%N, 0x16f64);
(2208, 8%N, 0x211a0); (2216, 8%N, 0); (2224, 8%N, 0); (2232, 8%N, 0xffffffffffffffff);
(2240, 8%N, 0x5f1c00); (2248, 8%N, 0x1000); (2256, 8%N, 0x1400); (2264, 8%N, 0x188f9);
(2272, 8%N, 0x211a0); (2280, 8%N, 0); (2288, 8%N, 0); (2296, 8%N, 0xffffffffffffffff);
(2304, 8%N, 0x5f3000); (2312, 8%N, 0x4); (2320, 8%N, 0x20); (2328, 8%N, 0x1e963);
(2336, 8%N, 0x211a0); (2344, 8%N, 0); (2352, 8%N, 0); (2360, 8%N, 0xffffffffffffffff);
(2368, 8%N, 0x5f3020); (2376, 8%N, 0x4); (2384, 8%N, 0x20); (2392, 8%N, 0x176ce);
(2400, 8%N, 0x211a0); (2408, 8%N, 0); (2416, 8%N, 0); (2424, 8%N, 0xffffffffffffffff);
(2432, 8%N, 0x5f3040); (2440, 8%N, 0x8); (2448, 8%N, 0x20); (2456, 8%N, 0x1d874);
(2464, 8%N, 0x211a0); (2472, 8%N, 0); (2480, 8%N, 0); (2488, 8%N, 0xffffffffffffffff);
(2496, 8%N, 0x5f3060); (2504, 8%N, 0x130); (2512, 8%N, 0x180); (2520, 8%N, 0x13788);
(2528, 8%N, 0x211a0); (2536, 8%N, 0); (2544, 8%N, 0); (2552, 8%N, 0xffffffffffffffff)]);
(0xaa210, 8, [(0, 8%N, 0x101010000000001)]);
(0xaa240, 8, [(0, 8%N, 0x1000100000000)]);
(0xac25c, 1, [(0, 1%N, 1)]);
(0xac9f8, 8, [(0, 8%N, 0x7fff8000)]);
(0xad6d8, 1, [(0, 1%N, 1)]);
(0xad6e0, 24, [(0, 8%N, 0x7fffffffffff); (8, 8%N, 0); (16, 8%N, 0)]);
(0x13c4a0, 8, [(0, 8%N, 0x1000)]);
(0x13e5a0, 8, [(0, 8%N, 0xffffffffffffffff)]) ].
Definition ro_chunk (base : Z) (c : Z * N * Z) : YP09.chunk := YP09.mkChunk (base + fst (fst c)) (CVal (snd (fst c)) (SLit (snd c))).
Definition ro_region (r : Z * Z * list (Z * N * Z)) : YP09.region :=
YP09.mkRegion None (fst (fst r)) (fst (fst r) + snd (fst r)) (fst (fst r)) (fst (fst r)) (map (ro_chunk (fst (fst r))) (snd r)).
Definition X2_STK : Z := 272.
Definition x2_shw : list (Z * Z) := [(0x7fffc200, 8); (0x7fffc208, 4); (0x7fffc20c, 4); (0x7fffc210, 4); (0x7fffc214, 4); (0x7fffc218, 4); (0x7fffc21c, 4); (0x7fffc220, 4); (0x7fffc224, 4); (0x7fffc228, 4); (0x7fffc22c, 4); (0x7fffc230, 4); (0x7fffc238, 4); (0x7fffc240, 4); (0x7fffc244, 4); (0x8000c7ac, 8); (0x8000c7b4, 4); (0x8000c7b8, 4); (0x8000c7bc, 8); (0x8000c7c4, 8); (0x8000c7cc, 8); (0x8000c7d4, 12); (0x800b3e10, 12); (0x800b3e1c, 4); (0x800b3e20, 4); (0x800b3e24, 4); (0x800b3e28, 4); (0x800b3e2c, 256); (0x800b3f2c, 4); (0x800b3f30, 4); (0x800b3f34, 4); (0x800b3f38, 2852); (0x800b4a5c, 32); (0x800b4a7c, 4); (0x800b4a80, 6400); (0x800b6380, 640); (0x800b6600, 4); (0x800b6604, 4); (0x800b6608, 4); (0x800b660c, 48); (0x8000d128, 320)].
Definition shw_region (w : Z * Z) : YP09.region :=
YP09.mkRegion None (fst w) (fst w + snd w) (fst w) (fst w + snd w) [].
Definition x2_regions : smem :=
YP09.mkRegion (Some 2%nat) (- X2_STK) 0 (- X2_STK) 0 []
:: cellr 0xa9340 8 (SLit 1) true
:: cellr 0xaa2b0 8 (SLit 0) true
:: map shw_region x2_shw ++ map ro_region x2_rodata.
Definition ss_x2 : sstate := mkSS X2_PC sr_atoms x2_regions None (mkFacts [(2%nat, mkAF (2 ^ 44) (2 ^ 47) 4)] [] []).
Definition x2_st : sstate := Eval vm_compute in fst (sym_runN tfibsegs tbl2 FUEL ss_x2).
Lemma x2_run : sym_runN tfibsegs tbl2 FUEL ss_x2 = (x2_st, RS_stopped (SR_jalr (SOff 1 0))).
Proof. vm_compute. reflexivity. Qed.
Lemma x2_phase : forall (W : world tfibsegs) E ss ss' st ms md,
st_ok tfibsegs E ss (restrict (w_H W) ms) ->
sym_runN tfibsegs tbl2 FUEL ss = (ss', st) ->
SRr tfibsegs W (mkCfg ms md)
(fun W' c' => W' = W /\ exists ms1 mat1, c' = mkCfg ms1 (with_vm_backing (m_vm_lazy md) mat1 md) /\
match st with RS_ecall => st_ok_ecall tfibsegs E ss' (restrict (w_H W) ms1)
| _ => st_ok tfibsegs E ss' (restrict (w_H W) ms1) end /\
frame_of E (ss_mem ss) (ms_mem ms) (ms_mem ms1) /\
frame_of E (ss_mem ss) (mrestrict (w_H W) (ms_mem ms)) (mrestrict (w_H W) (ms_mem ms1))).
Proof.
intros W E ss ss' st ms md HS Hrun.
eapply (SRr_run_gen tfibsegs tbl2 tbl2_ok AF0x_w.Hwx_tfa W FUEL E ss ss' st ms md _ HS Hrun).
intros ms1 mat1 HS1 HF HFr. apply SRr_ret. split; [reflexivity|]. exists ms1, mat1. split; [reflexivity|].
split; [exact HS1|]. split; [exact HF | exact HFr].
Qed.
Definition const_chk (ly : alayout) (a : Z) (n : N) (v : Z) : bool :=
match cell_lookup (Tfib_const ly) (ANum a) with
| Some (ACell (ANum a') w' (AV (ANum v'))) => (a' =? a) && Nat.eqb w' (N.to_nat n) && (v' =? v)
| _ => false
end.
Lemma const_chk_sound : forall ly a n v, const_chk ly a n v = true ->
cell_lookup (Tfib_const ly) (ANum a) = Some (ACell (ANum a) (N.to_nat n) (AV (ANum v))).
Proof.
intros ly a n v H. unfold const_chk in H.
destruct (cell_lookup (Tfib_const ly) (ANum a)) as [[e w av]|]; [|discriminate].
destruct e; try discriminate. destruct av as [e'| ]; try discriminate. destruct e'; try discriminate.
apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
apply Z.eqb_eq in H1. apply Nat.eqb_eq in H2. apply Z.eqb_eq in H3. subst. reflexivity.
Qed.
Definition rodata_chk (ly : alayout) : bool :=
forallb (fun r => (0 <=? fst (fst r)) && (fst (fst r) + snd (fst r) <=? 2 ^ 47) &&
forallb (fun c => const_chk ly (fst (fst r) + fst (fst c)) (snd (fst c)) (snd c)
&& (0 <=? snd c) && (snd c <? 2 ^ (8 * Z.of_N (snd (fst c)))) && (Z.of_N (snd (fst c)) <=? 8)) (snd r))
x2_rodata.
Lemma rodata_chk_true : forall ly, rodata_chk ly = true.
Proof. intros ly. vm_compute. reflexivity. Qed.
Fixpoint zrange (lo : Z) (n : nat) : list Z := match n with O => [] | S k => lo :: zrange (lo + 1) k end.
Lemma In_zrange : forall n lo a, lo <= a < lo + Z.of_nat n -> In a (zrange lo n).
Proof.
induction n as [|n IH]; intros lo a Ha; [lia|]. cbn [zrange].
destruct (Z.eq_dec a lo) as [->|Hne]; [left; reflexivity | right]. apply IH. lia.
Qed.
Definition x2_shbytes : list Z := flat_map (fun w => zrange (fst w) (Z.to_nat (snd w))) x2_shw.
Definition shc_cov (ly : alayout) (a : Z) : bool :=
match cell_lookup (Tfib_const ly) (ANum a) with
| Some (ACell (ANum a') 1%nat (AV (ANum v))) => (a' =? a) && (0 <=? v) && (v <? 256)
| _ => false end.
Definition zsh_cov (a : Z) : bool :=
existsb (fun r => (shadow_of_addr SHADOW_OFF (fst r) <=? a) && (a <? shadow_of_addr SHADOW_OFF (fst r) + snd r / 8)) Tfib_zero_shadow.
Definition shbyte_chk (ly : alayout) : bool := forallb (fun a => shc_cov ly a || zsh_cov a) x2_shbytes.
Lemma shbyte_chk_true : forall ly, shbyte_chk ly = true.
Proof. intros ly. vm_compute. reflexivity. Qed.
Section S.
Variable B : asyms.
Hypothesis TB : TransportSyms B.
Hypothesis MU0 : forall ly, cell_lookup (Tfib_const ly) (ANum 0xaa2b0) = Some (ACell (ANum 0xaa2b0) 8 (AV (ANum 0))).
Lemma rodata_ok : forall ly S (H : word -> bool) mem E,
ARm B ly S (aview tfibsegs H mem) -> Forall (region_ok tfibsegs E (mrestrict H mem)) (map ro_region x2_rodata).
Proof.
intros ly S H mem E HM. pose proof (rodata_chk_true ly) as Hc. unfold rodata_chk in Hc.
rewrite forallb_forall in Hc. apply Forall_map. apply Forall_forall. intros [[base sz] cs] Hin.
specialize (Hc _ Hin). cbn [fst snd] in Hc. apply andb_prop in Hc as [Hc Hcs]. apply andb_prop in Hc as [H0 Hhi].
apply Z.leb_le in H0. apply Z.leb_le in Hhi.
unfold ro_region, region_ok. cbn [fst snd YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
split; [lia|]. split; [lia|]. split; [intros o Ho; exfalso; lia|].
rewrite forallb_forall in Hcs. apply Forall_map. apply Forall_forall. intros [[off n] v] Hc'.
specialize (Hcs _ Hc'). cbn [fst snd] in Hcs.
apply andb_prop in Hcs as [Hcs H4]. apply andb_prop in Hcs as [Hcs H3]. apply andb_prop in Hcs as [H1 H2].
apply Z.leb_le in H2. apply Z.ltb_lt in H3. apply Z.leb_le in H4.
unfold ro_chunk. cbn [fst snd].
eapply (chunk_ok_val tfibsegs E _ 0 (base + off) n (SLit v) v); [reflexivity | lia | lia |].
rewrite Z.add_0_l. exact (tfib_const_lookup B TB ly S H mem (base + off) (N.to_nat n) v HM (const_chk_sound _ _ _ _ H1)).
Qed.
(* The names below are unfolded first when two terms are compared: without this the other side is computed. *)
Local Strategy expand [shbyte_chk].
Lemma shbyte_present : forall ly S (H : word -> bool) mem a,
ARm B ly S (aview tfibsegs H mem) -> In a x2_shbytes -> exists b, mbyte tfibsegs (mrestrict H mem) a = Some b.
Proof.
intros ly S H mem a HM Hin. pose proof (shbyte_chk_true ly) as Hc. unfold shbyte_chk in Hc.
rewrite forallb_forall in Hc. specialize (Hc a Hin). apply orb_prop in Hc as [Hc|Hc].
- unfold shc_cov in Hc.
destruct (cell_lookup (Tfib_const ly) (ANum a)) as [[e w av]|] eqn:HL; [|discriminate].
destruct e; try discriminate. destruct w as [|[|w]]; try discriminate.
destruct av as [e'| ]; try discriminate. destruct e'; try discriminate.
apply andb_prop in Hc as [Hc _]. apply andb_prop in Hc as [Hc _]. apply Z.eqb_eq in Hc. subst.
pose proof (tfib_const_lookup B TB ly S H mem a 1 _ HM HL) as Hv.
specialize (Hv 0%nat ltac:(lia)). rewrite Z.add_0_r in Hv. eexists. exact Hv.
- unfold zsh_cov in Hc. apply existsb_exists in Hc as (r & Hr & Hb). apply andb_prop in Hb as [H1 H2].
apply Z.leb_le in H1. apply Z.ltb_lt in H2.
pose proof (proj1 (Forall_forall _ _) (am_zshadow B ly S _ HM) r
ltac:(unfold zero_shadow_ranges; right; rewrite (ts_zsh _ TB); exact Hr)) as HZ.
specialize (HZ (a - shadow_of_addr SHADOW_OFF (fst r)) ltac:(lia)).
replace (shadow_of_addr SHADOW_OFF (fst r) + (a - shadow_of_addr SHADOW_OFF (fst r))) with a in HZ by lia.
unfold aview in HZ. destruct (mbyte tfibsegs (mrestrict H mem) a) as [b|]; [exists b; reflexivity | discriminate].
Qed.
Lemma shw_ok : forall ly S (H : word -> bool) mem E,
ARm B ly S (aview tfibsegs H mem) -> Forall (region_ok tfibsegs E (mrestrict H mem)) (map shw_region x2_shw).
Proof.
intros ly S H mem E HM. apply Forall_map. apply Forall_forall. intros [lo n] Hin.
assert (Hr : 0x7fffc200 <= lo /\ lo + n <= 0x800b663c /\ 0 <= n).
{ cbn in Hin. repeat (destruct Hin as [Hq|Hin]; [injection Hq as <- <-; lia|]). destruct Hin. }
unfold shw_region, region_ok. cbn [fst snd YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
split; [lia|]. split; [lia|]. split; [|constructor]. intros o Ho. rewrite Z.add_0_l.
destruct (shbyte_present ly S H mem o HM) as [b Hb].
{ unfold x2_shbytes. apply in_flat_map. exists (lo, n). split; [exact Hin|]. cbn [fst snd]. apply In_zrange. rewrite Z2Nat.id by lia. lia. }
apply (mbyte_high_writable _ o b); [unfold TFIB_IMG_END; lia | exact Hb].
Qed.
Lemma zi8_14ea00 : wseg_ok tfibsegs (Z_to_bv 64 0xa9340) (Z.to_nat 8) = true. Proof. vm_compute. reflexivity. Qed.
Lemma zi8_14f970 : wseg_ok tfibsegs (Z_to_bv 64 0xaa2b0) (Z.to_nat 8) = true. Proof. vm_compute. reflexivity. Qed.
Lemma x2_windows : forall E a, in_wrange E (ss_mem ss_x2) a ->
(bv_unsigned (ew E 2) - X2_STK <= a < bv_unsigned (ew E 2)) \/ XW2 a.
Proof.
intros E a Hin. destruct (in_wrange_windows E _ a Hin) as (b & lo & hi & Ht & Hr).
cbn in Ht. unfold XW2. unfold X2_STK in *.
repeat (destruct Ht as [Hq|Ht]; [injection Hq as <- <- <-; cbn [base_val] in Hr; lia|]). destruct Ht.
Qed.
Theorem x2_realizes : xret_realizes_noar tfibsegs B X2_PC XW2 XTRUE.
Proof.
intros ly S W regs mem md HPRE _. pose proof HPRE as (HAR & Hra & Hal16 & Hslo & Htop & HpresE & Hgp & Htp).
pose proof AF0x_w.Hwx_tfa as Hwx. pose proof asan_consts as (C1 & C2 & C3 & C4 & C5). assert (HES : ESTACK = 4096) by reflexivity.
pose proof (am_layout B ly S _ (proj1 HAR)) as HLY. pose proof (lo_top ly HLY) as (Lbot & Ltop & _ & Lhi & _ & _ & Lbeg).
pose proof (proj1 HAR) as HM.
unfold cfg_at. change (w64 X2_PC) with (Z_to_bv 64 X2_PC).
set (sp0 := spZ regs) in *.
assert (Hsp44 : 2 ^ 44 <= sp0 <= 2 ^ 47) by lia.
set (E := Ereg regs (@nil word)).
assert (E2 : bv_unsigned (ew E 2) = sp0) by (subst E; rewrite (ew_Ereg_nat regs _ 2 2%bv eq_refl); reflexivity).
assert (HS0 : st_ok tfibsegs E ss_x2 (restrict (w_H W) (mkst regs (Z_to_bv 64 X2_PC) mem (seg_rom tfibsegs)))).
{ rewrite restrict_mkst_fx. unfold ss_x2. apply (entry_st_ok_full tfibsegs); change (Ereg regs []) with E.
- apply regs_ok_Ereg.
- vm_compute. reflexivity.
- unfold x2_regions. apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_app; split; [exact (shw_ok ly S _ mem E HM) | exact (rodata_ok ly S _ mem E HM)]]]].
+ apply (region_ok_stack tfibsegs E _ 2 sp0 (- X2_STK)); [exact E2 | unfold X2_STK; lia | lia |].
intros a Ha. apply AE2y_w.apresent_writable. apply HpresE. unfold X2_STK in Ha. lia.
+ unfold region_ok, cellr. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val Z.of_N].
split; [lia|]. split; [lia|]. split; [intros o Ho; rewrite Z.add_0_l; apply (wseg_writable _ 0xa9340 8); [exact zi8_14ea00 | lia | lia | lia | lia] |].
constructor; [|constructor]. eapply (chunk_ok_val tfibsegs E _ 0 _ 8 _ 1); [reflexivity | zside | zside |].
rewrite Z.add_0_l. exact (tfib_const_lookup B TB ly S _ mem 0xa9340 8 1 HM ltac:(vm_compute; reflexivity)).
+ unfold region_ok, cellr. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val Z.of_N].
split; [lia|]. split; [lia|]. split; [intros o Ho; rewrite Z.add_0_l; apply (wseg_writable _ 0xaa2b0 8); [exact zi8_14f970 | lia | lia | lia | lia] |].
constructor; [|constructor]. eapply (chunk_ok_val tfibsegs E _ 0 _ 8 _ 0); [reflexivity | zside | zside |].
rewrite Z.add_0_l. exact (tfib_const_lookup B TB ly S _ mem 0xaa2b0 8 0 HM (MU0 ly)).
- apply pairwise_disjoint_of_extents. unfold x2_regions, x2_shw, x2_rodata, cellr, shw_region, ro_region, extent_of_region.
cbn [map app fst snd YP09.r_base YP09.r_lo YP09.r_hi base_val Z.of_N]. rewrite E2. unfold X2_STK.
cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd]. repeat split; lia.
- split; [|split; exact I]. cbn [f_atoms atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite E2.
change (2 ^ 4) with 16. repeat split; lia. }
eapply SRr_bind; [apply (x2_phase W E ss_x2 x2_st _ _ md HS0 x2_run)|].
cbv beta. intros W1 c1 _ (-> & ms1 & mat1 & -> & HS1 & HF1 & HFr1).
eapply (SRr_ret_at tfibsegs tbl2 tbl2_ok Hwx W E); [exact HS1 | reflexivity | vm_compute; reflexivity |].
intros mat'. rewrite wvb_wvb.
assert (MEQ : forall x : word, ~ ((sp0 - X2_STK <= bv_unsigned x < sp0) \/ XW2 (bv_unsigned x)) -> ms_mem ms1 x = mem x).
{ intros x Hx. apply HF1. intros Hin. apply Hx. destruct (x2_windows E _ Hin) as [Hw|Hw]; rewrite ?E2 in Hw; [left; exact Hw | right; exact Hw]. }
assert (MEQr : forall x : word, ~ ((sp0 - X2_STK <= bv_unsigned x < sp0) \/ XW2 (bv_unsigned x)) ->
mrestrict (w_H W) (ms_mem ms1) x = mrestrict (w_H W) mem x).
{ intros x Hx. apply HFr1. intros Hin. apply Hx. destruct (x2_windows E _ Hin) as [Hw|Hw]; rewrite ?E2 in Hw; [left; exact Hw | right; exact Hw]. }
assert (AV : forall a, 0 <= a < 2 ^ 64 -> ~ (sp0 - X2_STK <= a < sp0) -> ~ XW2 a ->
aview tfibsegs (w_H W) (ms_mem ms1) a = aview tfibsegs (w_H W) mem a).
{ intros a Hr H1 H2. apply aview_eq_of. apply MEQr. rewrite unsigned_lit_small by lia. tauto. }
assert (PRS : forall a, sp0 - X2_STK <= a < sp0 -> apresent (w_H W) (ms_mem ms1) a).
{ intros a Ha. unfold X2_STK in Ha. apply (apresent_of_writable (w_H W) (ms_mem ms1) a ltac:(lia) (high_not_img a ltac:(lia))).
destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & (_ & Hrs & _) & _).
pose proof (Forall_inv Hrs) as Hr0. destruct Hr0 as (_ & _ & Hw & _).
cbn [YP09.r_base YP09.r_wlo YP09.r_whi base_val] in Hw. rewrite E2 in Hw. unfold X2_STK in Hw.
replace a with (sp0 + (a - sp0)) by lia. apply Hw. lia. }
rreg HS1 (1%bv : bv 5) Q1. replace (ew E 1) with (getr regs 1) in Q1 by (symmetry; exact (ew_Ereg_nat regs [] 1 1%bv eq_refl)).
replace (v_jalr (getr (ms_regs ms1) 1) 0) with (w64 (raZ regs)) by (rewrite Q1; unfold raZ, w64; rewrite Z_to_bv_bv_unsigned; symmetry; exact Hra).
split; [reflexivity|]. exists (ms_regs ms1), (ms_mem ms1), (with_vm_backing (m_vm_lazy md) mat' md).
split; [reflexivity|].
split; [|split; [|split]].
- exact (aregs_preserved_of_st_ok _ E _ _ regs [] HS1 ltac:(split; [intros i Hi; reflexivity | reflexivity]) ltac:(vm_compute; reflexivity)).
- apply with_vm_backing_same.
- intros a Hr Hs Hx. apply AV; [exact Hr | unfold X2_STK; unfold sp0 in *; lia | exact Hx].
- intros a Hr Hx Hp.
destruct (Z_lt_le_dec a (sp0 - X2_STK)) as [L1|L1]; [| destruct (Z_lt_le_dec a sp0) as [L2|L2]; [apply PRS; lia|]].
all: destruct Hp as [Hh [b Hb]]; split; [exact Hh|]; exists b; rewrite MEQ; [exact Hb|]; rewrite unsigned_lit_small by lia; intros [Hw|Hw]; [lia | exact (Hx Hw)].
Qed.
End S.
End d.
