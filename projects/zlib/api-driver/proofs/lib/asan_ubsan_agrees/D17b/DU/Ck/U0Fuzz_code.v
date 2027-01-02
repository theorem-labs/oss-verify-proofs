(*                      (      group             ,                ,                    ): r2 UBSan port of r2a's text: the D_ decode facts recomputed by Rocq's decode_any for the r2 words W_ (re-read from the pinned r2 UBSan image by Rocq's fetch_word for every fact: 4 words changed, all in the 1.4-carried NW_ block rs2 had not regenerated, and 4 more decodes; 8 of 886 decodes differ from the 11-15 ones), the bv_scope symaddr argument written %Z (1026 sites), the stale per-instruction comments reduced to <fn>+0x<off> (886). FORCED drop (r2 does not link get_crc_table): the three get_crc_table facts                         , _x4, _x8 removed. The instruction words W_ / NW_ are          's generator output (                         r1, md5                                 , phase 1       over the pinned r2 UBSan twin by symbol plus offset;            ): all 1026 words equal its          , written as it writes them (decimal). No other change. *)
(* reloc14 798cd9d8f3f7280cc4325111baf9cb6e *)
(* AUTO-GENERATED decode cache:           gen (md5         ), pc-risk -- DO NOT EDIT BY HAND; regenerate.
   Spec:                                                                              (md5         ): 1099 instructions in 12 functions
   Table:                                                                                    (md5         ; build zlib-checksum_fuzzer-dsl-ubsan, rebuild s18c1 (          DEV))
   Image:                                                                                                                       (md5         )
   Segs:   Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments
   Names:  <fn>_x<off> = the instruction at the table's f_<fn> + 0x<off> (never a raw address), so a walk
   citing a fact survives any build where fn's code is unchanged (           fdiff SAME / MOVED).
   Every word is the memimage's (RiscvSemantics.fetch_word); every decode is Rocq's own decode_any,
   re-checked by vm_compute when this file compiles.
   Style du (the kit's U0Fuzz_code.v forms): W_<n> : bv 32 the word; F_<n> : fetch_word SEGS (0xA : word) =
   Some W_<n> (pc as the NUMERAL literal StepTac.norm_pc produces); D_<n> : decode_any W_<n> = Some (..);
   E_<n> : is_ecall W_<n> = true (ecall words only). Use: stepi F_<n> D_<n>.
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2U.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* adler32_z+0x0 *)
Definition W_adler32_z_x0 : bv 32 := 4160815379.
Lemma F_adler32_z_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x0)%Z)) : word) = Some W_adler32_z_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x0 : decode_any W_adler32_z_x0 = Some (OpImm ALU_ADD 2 2 3968, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4 *)
Definition W_adler32_z_x4 : bv 32 := 101792803.
Lemma F_adler32_z_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4)%Z)) : word) = Some W_adler32_z_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4 : decode_any W_adler32_z_x4 = Some (Store SZ8 2 1 120, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x8 *)
Definition W_adler32_z_x8 : bv 32 := 109131811.
Lemma F_adler32_z_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x8)%Z)) : word) = Some W_adler32_z_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8 : decode_any W_adler32_z_x8 = Some (Store SZ8 2 8 112, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xc *)
Definition W_adler32_z_xc : bv 32 := 110179363.
Lemma F_adler32_z_xc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xc)%Z)) : word) = Some W_adler32_z_xc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc : decode_any W_adler32_z_xc = Some (Store SZ8 2 9 104, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x10 *)
Definition W_adler32_z_x10 : bv 32 := 119615523.
Lemma F_adler32_z_x10 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x10)%Z)) : word) = Some W_adler32_z_x10.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10 : decode_any W_adler32_z_x10 = Some (Store SZ8 2 18 96, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x14 *)
Definition W_adler32_z_x14 : bv 32 := 87112739.
Lemma F_adler32_z_x14 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x14)%Z)) : word) = Some W_adler32_z_x14.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14 : decode_any W_adler32_z_x14 = Some (Store SZ8 2 19 88, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x18 *)
Definition W_adler32_z_x18 : bv 32 := 88160291.
Lemma F_adler32_z_x18 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x18)%Z)) : word) = Some W_adler32_z_x18.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18 : decode_any W_adler32_z_x18 = Some (Store SZ8 2 20 80, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1c *)
Definition W_adler32_z_x1c : bv 32 := 89207843.
Lemma F_adler32_z_x1c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1c)%Z)) : word) = Some W_adler32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c : decode_any W_adler32_z_x1c = Some (Store SZ8 2 21 72, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x20 *)
Definition W_adler32_z_x20 : bv 32 := 90255395.
Lemma F_adler32_z_x20 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x20)%Z)) : word) = Some W_adler32_z_x20.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20 : decode_any W_adler32_z_x20 = Some (Store SZ8 2 22 64, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x24 *)
Definition W_adler32_z_x24 : bv 32 := 57752611.
Lemma F_adler32_z_x24 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x24)%Z)) : word) = Some W_adler32_z_x24.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24 : decode_any W_adler32_z_x24 = Some (Store SZ8 2 23 56, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x28 *)
Definition W_adler32_z_x28 : bv 32 := 58800163.
Lemma F_adler32_z_x28 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x28)%Z)) : word) = Some W_adler32_z_x28.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28 : decode_any W_adler32_z_x28 = Some (Store SZ8 2 24 48, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2c *)
Definition W_adler32_z_x2c : bv 32 := 59847715.
Lemma F_adler32_z_x2c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2c)%Z)) : word) = Some W_adler32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c : decode_any W_adler32_z_x2c = Some (Store SZ8 2 25 40, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x30 *)
Definition W_adler32_z_x30 : bv 32 := 60895267.
Lemma F_adler32_z_x30 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x30)%Z)) : word) = Some W_adler32_z_x30.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30 : decode_any W_adler32_z_x30 = Some (Store SZ8 2 26 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x34 *)
Definition W_adler32_z_x34 : bv 32 := 28392483.
Lemma F_adler32_z_x34 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x34)%Z)) : word) = Some W_adler32_z_x34.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34 : decode_any W_adler32_z_x34 = Some (Store SZ8 2 27 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x38 *)
Definition W_adler32_z_x38 : bv 32 := 17127067.
Lemma F_adler32_z_x38 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x38)%Z)) : word) = Some W_adler32_z_x38.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38 : decode_any W_adler32_z_x38 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3c *)
Definition W_adler32_z_x3c : bv 32 := 50665235.
Lemma F_adler32_z_x3c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3c)%Z)) : word) = Some W_adler32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c : decode_any W_adler32_z_x3c = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x40 *)
Definition W_adler32_z_x40 : bv 32 := 1049875.
Lemma F_adler32_z_x40 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x40)%Z)) : word) = Some W_adler32_z_x40.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40 : decode_any W_adler32_z_x40 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x44 *)
Definition W_adler32_z_x44 : bv 32 := 50812691.
Lemma F_adler32_z_x44 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x44)%Z)) : word) = Some W_adler32_z_x44.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44 : decode_any W_adler32_z_x44 = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x48 *)
Definition W_adler32_z_x48 : bv 32 := 77995107.
Lemma F_adler32_z_x48 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x48)%Z)) : word) = Some W_adler32_z_x48.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48 : decode_any W_adler32_z_x48 = Some (Branch BC_NE 12 10 88, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4c *)
Definition W_adler32_z_x4c : bv 32 := 1308983395.
Lemma F_adler32_z_x4c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4c)%Z)) : word) = Some W_adler32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c : decode_any W_adler32_z_x4c = Some (Branch BC_EQ 11 0 1248, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x50 *)
Definition W_adler32_z_x50 : bv 32 := 378115.
Lemma F_adler32_z_x50 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x50)%Z)) : word) = Some W_adler32_z_x50.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50 : decode_any W_adler32_z_x50 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x54 *)
Definition W_adler32_z_x54 : bv 32 := 66999.
Lemma F_adler32_z_x54 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x54)%Z)) : word) = Some W_adler32_z_x54.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x54 : decode_any W_adler32_z_x54 = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x58 *)
Definition W_adler32_z_x58 : bv 32 := 4294903351.
Lemma F_adler32_z_x58 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x58)%Z)) : word) = Some W_adler32_z_x58.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x58 : decode_any W_adler32_z_x58 = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x5c *)
Definition W_adler32_z_x5c : bv 32 := 4278551963.
Lemma F_adler32_z_x5c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x5c)%Z)) : word) = Some W_adler32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x5c : decode_any W_adler32_z_x5c = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x60 *)
Definition W_adler32_z_x60 : bv 32 := 16123419.
Lemma F_adler32_z_x60 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x60)%Z)) : word) = Some W_adler32_z_x60.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x60 : decode_any W_adler32_z_x60 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x64 *)
Definition W_adler32_z_x64 : bv 32 := 10945843.
Lemma F_adler32_z_x64 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x64)%Z)) : word) = Some W_adler32_z_x64.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x64 : decode_any W_adler32_z_x64 = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x68 *)
Definition W_adler32_z_x68 : bv 32 := 10860339.
Lemma F_adler32_z_x68 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x68)%Z)) : word) = Some W_adler32_z_x68.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x68 : decode_any W_adler32_z_x68 = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x6c *)
Definition W_adler32_z_x6c : bv 32 := 1088423731.
Lemma F_adler32_z_x6c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x6c)%Z)) : word) = Some W_adler32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x6c : decode_any W_adler32_z_x6c = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x70 *)
Definition W_adler32_z_x70 : bv 32 := 13071923.
Lemma F_adler32_z_x70 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x70)%Z)) : word) = Some W_adler32_z_x70.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x70 : decode_any W_adler32_z_x70 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x74 *)
Definition W_adler32_z_x74 : bv 32 := 4026595127.
Lemma F_adler32_z_x74 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x74)%Z)) : word) = Some W_adler32_z_x74.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x74 : decode_any W_adler32_z_x74 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x78 *)
Definition W_adler32_z_x78 : bv 32 := 12911923.
Lemma F_adler32_z_x78 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x78)%Z)) : word) = Some W_adler32_z_x78.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x78 : decode_any W_adler32_z_x78 = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x7c *)
Definition W_adler32_z_x7c : bv 32 := 13960883.
Lemma F_adler32_z_x7c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x7c)%Z)) : word) = Some W_adler32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x7c : decode_any W_adler32_z_x7c = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x80 *)
Definition W_adler32_z_x80 : bv 32 := 14005683.
Lemma F_adler32_z_x80 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x80)%Z)) : word) = Some W_adler32_z_x80.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x80 : decode_any W_adler32_z_x80 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x84 *)
Definition W_adler32_z_x84 : bv 32 := 17208979.
Lemma F_adler32_z_x84 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x84)%Z)) : word) = Some W_adler32_z_x84.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x84 : decode_any W_adler32_z_x84 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x88 *)
Definition W_adler32_z_x88 : bv 32 := 1085277619.
Lemma F_adler32_z_x88 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x88)%Z)) : word) = Some W_adler32_z_x88.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x88 : decode_any W_adler32_z_x88 = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x8c *)
Definition W_adler32_z_x8c : bv 32 := 4658963.
Lemma F_adler32_z_x8c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x8c)%Z)) : word) = Some W_adler32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8c : decode_any W_adler32_z_x8c = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x90 *)
Definition W_adler32_z_x90 : bv 32 := 15070643.
Lemma F_adler32_z_x90 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x90)%Z)) : word) = Some W_adler32_z_x90.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x90 : decode_any W_adler32_z_x90 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x94 *)
Definition W_adler32_z_x94 : bv 32 := 11961779.
Lemma F_adler32_z_x94 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x94)%Z)) : word) = Some W_adler32_z_x94.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x94 : decode_any W_adler32_z_x94 = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x98 *)
Definition W_adler32_z_x98 : bv 32 := 10872115.
Lemma F_adler32_z_x98 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x98)%Z)) : word) = Some W_adler32_z_x98.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x98 : decode_any W_adler32_z_x98 = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x9c *)
Definition W_adler32_z_x9c : bv 32 := 1161822319.
Lemma F_adler32_z_x9c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x9c)%Z)) : word) = Some W_adler32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x9c : decode_any W_adler32_z_x9c = Some (Jal 0 1108, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xa0 *)
Definition W_adler32_z_xa0 : bv 32 := 1141213283.
Lemma F_adler32_z_xa0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xa0)%Z)) : word) = Some W_adler32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa0 : decode_any W_adler32_z_xa0 = Some (Branch BC_EQ 11 0 1104, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xa4 *)
Definition W_adler32_z_xa4 : bv 32 := 16778515.
Lemma F_adler32_z_xa4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xa4)%Z)) : word) = Some W_adler32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa4 : decode_any W_adler32_z_xa4 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xa8 *)
Definition W_adler32_z_xa8 : bv 32 := 145128035.
Lemma F_adler32_z_xa8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xa8)%Z)) : word) = Some W_adler32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa8 : decode_any W_adler32_z_xa8 = Some (Branch BC_GEU 12 10 148, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xac *)
Definition W_adler32_z_xac : bv 32 := 33951331.
Lemma F_adler32_z_xac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xac)%Z)) : word) = Some W_adler32_z_xac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xac : decode_any W_adler32_z_xac = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xb0 *)
Definition W_adler32_z_xb0 : bv 32 := 4294296851.
Lemma F_adler32_z_xb0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xb0)%Z)) : word) = Some W_adler32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb0 : decode_any W_adler32_z_xb0 = Some (OpImm ALU_XOR 10 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xb4 *)
Definition W_adler32_z_xb4 : bv 32 := 4294313491.
Lemma F_adler32_z_xb4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xb4)%Z)) : word) = Some W_adler32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb4 : decode_any W_adler32_z_xb4 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xb8 *)
Definition W_adler32_z_xb8 : bv 32 := 12936291.
Lemma F_adler32_z_xb8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xb8)%Z)) : word) = Some W_adler32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb8 : decode_any W_adler32_z_xb8 = Some (Branch BC_LTU 10 12 8, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xbc *)
Definition W_adler32_z_xbc : bv 32 := 394515.
Lemma F_adler32_z_xbc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xbc)%Z)) : word) = Some W_adler32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xbc : decode_any W_adler32_z_xbc = Some (OpImm ALU_ADD 10 12 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xc0 *)
Definition W_adler32_z_xc0 : bv 32 := 11863347.
Lemma F_adler32_z_xc0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xc0)%Z)) : word) = Some W_adler32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc0 : decode_any W_adler32_z_xc0 = Some (Op ALU_ADD 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xc4 *)
Definition W_adler32_z_xc4 : bv 32 := 1377555.
Lemma F_adler32_z_xc4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xc4)%Z)) : word) = Some W_adler32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc4 : decode_any W_adler32_z_xc4 = Some (OpImm ALU_ADD 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xc8 *)
Definition W_adler32_z_xc8 : bv 32 := 4293920275.
Lemma F_adler32_z_xc8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xc8)%Z)) : word) = Some W_adler32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc8 : decode_any W_adler32_z_xc8 = Some (OpImm ALU_ADD 12 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xcc *)
Definition W_adler32_z_xcc : bv 32 := 1187348579.
Lemma F_adler32_z_xcc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xcc)%Z)) : word) = Some W_adler32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xcc : decode_any W_adler32_z_xcc = Some (Branch BC_EQ 11 12 1120, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xd0 *)
Definition W_adler32_z_xd0 : bv 32 := 378755.
Lemma F_adler32_z_xd0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xd0)%Z)) : word) = Some W_adler32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd0 : decode_any W_adler32_z_xd0 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xd4 *)
Definition W_adler32_z_xd4 : bv 32 := 1411091.
Lemma F_adler32_z_xd4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xd4)%Z)) : word) = Some W_adler32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd4 : decode_any W_adler32_z_xd4 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xd8 *)
Definition W_adler32_z_xd8 : bv 32 := 16189235.
Lemma F_adler32_z_xd8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xd8)%Z)) : word) = Some W_adler32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd8 : decode_any W_adler32_z_xd8 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xdc *)
Definition W_adler32_z_xdc : bv 32 := 14091955.
Lemma F_adler32_z_xdc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xdc)%Z)) : word) = Some W_adler32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xdc : decode_any W_adler32_z_xdc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xe0 *)
Definition W_adler32_z_xe0 : bv 32 := 525715.
Lemma F_adler32_z_xe0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xe0)%Z)) : word) = Some W_adler32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe0 : decode_any W_adler32_z_xe0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xe4 *)
Definition W_adler32_z_xe4 : bv 32 := 4272428259.
Lemma F_adler32_z_xe4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xe4)%Z)) : word) = Some W_adler32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe4 : decode_any W_adler32_z_xe4 = Some (Branch BC_NE 16 10 8168, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xe8 *)
Definition W_adler32_z_xe8 : bv 32 := 66871.
Lemma F_adler32_z_xe8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xe8)%Z)) : word) = Some W_adler32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe8 : decode_any W_adler32_z_xe8 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xec *)
Definition W_adler32_z_xec : bv 32 := 4294903223.
Lemma F_adler32_z_xec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xec)%Z)) : word) = Some W_adler32_z_xec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xec : decode_any W_adler32_z_xec = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xf0 *)
Definition W_adler32_z_xf0 : bv 32 := 4294927895.
Lemma F_adler32_z_xf0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xf0)%Z)) : word) = Some W_adler32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf0 : decode_any W_adler32_z_xf0 = Some (Auipc 12 1048566, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xf4 *)
Definition W_adler32_z_xf4 : bv 32 := 4278519707.
Lemma F_adler32_z_xf4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xf4)%Z)) : word) = Some W_adler32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf4 : decode_any W_adler32_z_xf4 = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xf8 *)
Definition W_adler32_z_xf8 : bv 32 := 16090523.
Lemma F_adler32_z_xf8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xf8)%Z)) : word) = Some W_adler32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf8 : decode_any W_adler32_z_xf8 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0xfc *)
Definition W_adler32_z_xfc : bv 32 := 2340828675.
Lemma F_adler32_z_xfc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0xfc)%Z)) : word) = Some W_adler32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xfc : decode_any W_adler32_z_xfc = Some (Load SZ8 true 12 12 2232, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x100 *)
Definition W_adler32_z_x100 : bv 32 := 15185843.
Lemma F_adler32_z_x100 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x100)%Z)) : word) = Some W_adler32_z_x100.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x100 : decode_any W_adler32_z_x100 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x104 *)
Definition W_adler32_z_x104 : bv 32 := 1089472435.
Lemma F_adler32_z_x104 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x104)%Z)) : word) = Some W_adler32_z_x104.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x104 : decode_any W_adler32_z_x104 = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x108 *)
Definition W_adler32_z_x108 : bv 32 := 12055987.
Lemma F_adler32_z_x108 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x108)%Z)) : word) = Some W_adler32_z_x108.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x108 : decode_any W_adler32_z_x108 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x10c *)
Definition W_adler32_z_x10c : bv 32 := 11994547.
Lemma F_adler32_z_x10c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x10c)%Z)) : word) = Some W_adler32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10c : decode_any W_adler32_z_x10c = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x110 *)
Definition W_adler32_z_x110 : bv 32 := 46577203.
Lemma F_adler32_z_x110 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x110)%Z)) : word) = Some W_adler32_z_x110.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x110 : decode_any W_adler32_z_x110 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x114 *)
Definition W_adler32_z_x114 : bv 32 := 1086752563.
Lemma F_adler32_z_x114 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x114)%Z)) : word) = Some W_adler32_z_x114.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x114 : decode_any W_adler32_z_x114 = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x118 *)
Definition W_adler32_z_x118 : bv 32 := 1529619.
Lemma F_adler32_z_x118 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x118)%Z)) : word) = Some W_adler32_z_x118.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x118 : decode_any W_adler32_z_x118 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x11c *)
Definition W_adler32_z_x11c : bv 32 := 13043251.
Lemma F_adler32_z_x11c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x11c)%Z)) : word) = Some W_adler32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x11c : decode_any W_adler32_z_x11c = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x120 *)
Definition W_adler32_z_x120 : bv 32 := 16143891.
Lemma F_adler32_z_x120 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x120)%Z)) : word) = Some W_adler32_z_x120.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x120 : decode_any W_adler32_z_x120 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x124 *)
Definition W_adler32_z_x124 : bv 32 := 4279567643.
Lemma F_adler32_z_x124 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x124)%Z)) : word) = Some W_adler32_z_x124.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x124 : decode_any W_adler32_z_x124 = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x128 *)
Definition W_adler32_z_x128 : bv 32 := 44434739.
Lemma F_adler32_z_x128 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x128)%Z)) : word) = Some W_adler32_z_x128.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x128 : decode_any W_adler32_z_x128 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x12c *)
Definition W_adler32_z_x12c : bv 32 := 1084655283.
Lemma F_adler32_z_x12c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x12c)%Z)) : word) = Some W_adler32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x12c : decode_any W_adler32_z_x12c = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x130 *)
Definition W_adler32_z_x130 : bv 32 := 17208595.
Lemma F_adler32_z_x130 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x130)%Z)) : word) = Some W_adler32_z_x130.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x130 : decode_any W_adler32_z_x130 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x134 *)
Definition W_adler32_z_x134 : bv 32 := 11887923.
Lemma F_adler32_z_x134 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x134)%Z)) : word) = Some W_adler32_z_x134.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x134 : decode_any W_adler32_z_x134 = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x138 *)
Definition W_adler32_z_x138 : bv 32 := 998244463.
Lemma F_adler32_z_x138 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x138)%Z)) : word) = Some W_adler32_z_x138.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x138 : decode_any W_adler32_z_x138 = Some (Jal 0 952, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x13c *)
Definition W_adler32_z_x13c : bv 32 := 4609299.
Lemma F_adler32_z_x13c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x13c)%Z)) : word) = Some W_adler32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x13c : decode_any W_adler32_z_x13c = Some (ShiftImm ALU_SRL 10 12 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x140 *)
Definition W_adler32_z_x140 : bv 32 := 363857811.
Lemma F_adler32_z_x140 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x140)%Z)) : word) = Some W_adler32_z_x140.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x140 : decode_any W_adler32_z_x140 = Some (OpImm ALU_ADD 15 0 347, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x144 *)
Definition W_adler32_z_x144 : bv 32 := 519397475.
Lemma F_adler32_z_x144 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x144)%Z)) : word) = Some W_adler32_z_x144.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x144 : decode_any W_adler32_z_x144 = Some (Branch BC_LTU 10 15 480, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x148 *)
Definition W_adler32_z_x148 : bv 32 := 4294965943.
Lemma F_adler32_z_x148 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x148)%Z)) : word) = Some W_adler32_z_x148.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x148 : decode_any W_adler32_z_x148 = Some (Lui 21 1048575, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x14c *)
Definition W_adler32_z_x14c : bv 32 := 6967.
Lemma F_adler32_z_x14c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x14c)%Z)) : word) = Some W_adler32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14c : decode_any W_adler32_z_x14c = Some (Lui 22 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x150 *)
Definition W_adler32_z_x150 : bv 32 := 4293920019.
Lemma F_adler32_z_x150 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x150)%Z)) : word) = Some W_adler32_z_x150.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x150 : decode_any W_adler32_z_x150 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x154 *)
Definition W_adler32_z_x154 : bv 32 := 4291823507.
Lemma F_adler32_z_x154 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x154)%Z)) : word) = Some W_adler32_z_x154.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x154 : decode_any W_adler32_z_x154 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x158 *)
Definition W_adler32_z_x158 : bv 32 := 4290775059.
Lemma F_adler32_z_x158 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x158)%Z)) : word) = Some W_adler32_z_x158.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x158 : decode_any W_adler32_z_x158 = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x15c *)
Definition W_adler32_z_x15c : bv 32 := 4289726611.
Lemma F_adler32_z_x15c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x15c)%Z)) : word) = Some W_adler32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x15c : decode_any W_adler32_z_x15c = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x160 *)
Definition W_adler32_z_x160 : bv 32 := 4288676499.
Lemma F_adler32_z_x160 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x160)%Z)) : word) = Some W_adler32_z_x160.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x160 : decode_any W_adler32_z_x160 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x164 *)
Definition W_adler32_z_x164 : bv 32 := 4287628051.
Lemma F_adler32_z_x164 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x164)%Z)) : word) = Some W_adler32_z_x164.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x164 : decode_any W_adler32_z_x164 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x168 *)
Definition W_adler32_z_x168 : bv 32 := 4286579603.
Lemma F_adler32_z_x168 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x168)%Z)) : word) = Some W_adler32_z_x168.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x168 : decode_any W_adler32_z_x168 = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x16c *)
Definition W_adler32_z_x16c : bv 32 := 4285533715.
Lemma F_adler32_z_x16c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x16c)%Z)) : word) = Some W_adler32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x16c : decode_any W_adler32_z_x16c = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x170 *)
Definition W_adler32_z_x170 : bv 32 := 4284485267.
Lemma F_adler32_z_x170 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x170)%Z)) : word) = Some W_adler32_z_x170.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x170 : decode_any W_adler32_z_x170 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x174 *)
Definition W_adler32_z_x174 : bv 32 := 4283436819.
Lemma F_adler32_z_x174 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x174)%Z)) : word) = Some W_adler32_z_x174.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x174 : decode_any W_adler32_z_x174 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x178 *)
Definition W_adler32_z_x178 : bv 32 := 4282388371.
Lemma F_adler32_z_x178 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x178)%Z)) : word) = Some W_adler32_z_x178.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x178 : decode_any W_adler32_z_x178 = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x17c *)
Definition W_adler32_z_x17c : bv 32 := 4281336851.
Lemma F_adler32_z_x17c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x17c)%Z)) : word) = Some W_adler32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x17c : decode_any W_adler32_z_x17c = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x180 *)
Definition W_adler32_z_x180 : bv 32 := 4280288403.
Lemma F_adler32_z_x180 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x180)%Z)) : word) = Some W_adler32_z_x180.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x180 : decode_any W_adler32_z_x180 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x184 *)
Definition W_adler32_z_x184 : bv 32 := 4279240979.
Lemma F_adler32_z_x184 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x184)%Z)) : word) = Some W_adler32_z_x184.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x184 : decode_any W_adler32_z_x184 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x188 *)
Definition W_adler32_z_x188 : bv 32 := 4278192531.
Lemma F_adler32_z_x188 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x188)%Z)) : word) = Some W_adler32_z_x188.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x188 : decode_any W_adler32_z_x188 = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x18c *)
Definition W_adler32_z_x18c : bv 32 := 4277144083.
Lemma F_adler32_z_x18c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x18c)%Z)) : word) = Some W_adler32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18c : decode_any W_adler32_z_x18c = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x190 *)
Definition W_adler32_z_x190 : bv 32 := 4294929303.
Lemma F_adler32_z_x190 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x190)%Z)) : word) = Some W_adler32_z_x190.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x190 : decode_any W_adler32_z_x190 = Some (Auipc 23 1048566, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x194 *)
Definition W_adler32_z_x194 : bv 32 := 2768931483.
Lemma F_adler32_z_x194 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x194)%Z)) : word) = Some W_adler32_z_x194.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x194 : decode_any W_adler32_z_x194 = Some (OpImm32 21 21 2640, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x198 *)
Definition W_adler32_z_x198 : bv 32 := 22100003.
Lemma F_adler32_z_x198 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x198)%Z)) : word) = Some W_adler32_z_x198.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x198 : decode_any W_adler32_z_x198 = Some (Store SZ8 2 21 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x19c *)
Definition W_adler32_z_x19c : bv 32 := 1527450267.
Lemma F_adler32_z_x19c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x19c)%Z)) : word) = Some W_adler32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x19c : decode_any W_adler32_z_x19c = Some (OpImm32 21 22 1456, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1a0 *)
Definition W_adler32_z_x1a0 : bv 32 := 22098979.
Lemma F_adler32_z_x1a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1a0)%Z)) : word) = Some W_adler32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a0 : decode_any W_adler32_z_x1a0 = Some (Store SZ8 2 21 8, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1a4 *)
Definition W_adler32_z_x1a4 : bv 32 := 2173418371.
Lemma F_adler32_z_x1a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1a4)%Z)) : word) = Some W_adler32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a4 : decode_any W_adler32_z_x1a4 = Some (Load SZ8 true 23 23 2072, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1a8 *)
Definition W_adler32_z_x1a8 : bv 32 := 68663.
Lemma F_adler32_z_x1a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1a8)%Z)) : word) = Some W_adler32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a8 : decode_any W_adler32_z_x1a8 = Some (Lui 24 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1ac *)
Definition W_adler32_z_x1ac : bv 32 := 4280028187.
Lemma F_adler32_z_x1ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1ac)%Z)) : word) = Some W_adler32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ac : decode_any W_adler32_z_x1ac = Some (OpImm32 24 24 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1b0 *)
Definition W_adler32_z_x1b0 : bv 32 := 363795.
Lemma F_adler32_z_x1b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1b0)%Z)) : word) = Some W_adler32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b0 : decode_any W_adler32_z_x1b0 = Some (OpImm ALU_ADD 26 11 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1b4 *)
Definition W_adler32_z_x1b4 : bv 32 := 16856451.
Lemma F_adler32_z_x1b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1b4)%Z)) : word) = Some W_adler32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b4 : decode_any W_adler32_z_x1b4 = Some (Load SZ8 true 11 2 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1b8 *)
Definition W_adler32_z_x1b8 : bv 32 := 11929139.
Lemma F_adler32_z_x1b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1b8)%Z)) : word) = Some W_adler32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b8 : decode_any W_adler32_z_x1b8 = Some (Op ALU_ADD 12 12 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1bc *)
Definition W_adler32_z_x1bc : bv 32 := 8467843.
Lemma F_adler32_z_x1bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1bc)%Z)) : word) = Some W_adler32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1bc : decode_any W_adler32_z_x1bc = Some (Load SZ8 true 11 2 8, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1c0 *)
Definition W_adler32_z_x1c0 : bv 32 := 12387763.
Lemma F_adler32_z_x1c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1c0)%Z)) : word) = Some W_adler32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c0 : decode_any W_adler32_z_x1c0 = Some (Op ALU_ADD 11 26 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1c4 *)
Definition W_adler32_z_x1c4 : bv 32 := 3931114899.
Lemma F_adler32_z_x1c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1c4)%Z)) : word) = Some W_adler32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c4 : decode_any W_adler32_z_x1c4 = Some (OpImm ALU_ADD 27 0 3749, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1c8 *)
Definition W_adler32_z_x1c8 : bv 32 := 917308003.
Lemma F_adler32_z_x1c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1c8)%Z)) : word) = Some W_adler32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c8 : decode_any W_adler32_z_x1c8 = Some (Branch BC_EQ 26 10 868, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1cc *)
Definition W_adler32_z_x1cc : bv 32 := 933748835.
Lemma F_adler32_z_x1cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1cc)%Z)) : word) = Some W_adler32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1cc : decode_any W_adler32_z_x1cc = Some (Branch BC_LTU 15 26 864, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1d0 *)
Definition W_adler32_z_x1d0 : bv 32 := 900230755.
Lemma F_adler32_z_x1d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1d0)%Z)) : word) = Some W_adler32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d0 : decode_any W_adler32_z_x1d0 = Some (Branch BC_LTU 16 26 860, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1d4 *)
Definition W_adler32_z_x1d4 : bv 32 := 900263011.
Lemma F_adler32_z_x1d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1d4)%Z)) : word) = Some W_adler32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d4 : decode_any W_adler32_z_x1d4 = Some (Branch BC_LTU 17 26 856, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1d8 *)
Definition W_adler32_z_x1d8 : bv 32 := 899869283.
Lemma F_adler32_z_x1d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1d8)%Z)) : word) = Some W_adler32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d8 : decode_any W_adler32_z_x1d8 = Some (Branch BC_LTU 5 26 852, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1dc *)
Definition W_adler32_z_x1dc : bv 32 := 899901539.
Lemma F_adler32_z_x1dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1dc)%Z)) : word) = Some W_adler32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1dc : decode_any W_adler32_z_x1dc = Some (Branch BC_LTU 6 26 848, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1e0 *)
Definition W_adler32_z_x1e0 : bv 32 := 899933795.
Lemma F_adler32_z_x1e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1e0)%Z)) : word) = Some W_adler32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e0 : decode_any W_adler32_z_x1e0 = Some (Branch BC_LTU 7 26 844, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1e4 *)
Definition W_adler32_z_x1e4 : bv 32 := 900621411.
Lemma F_adler32_z_x1e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1e4)%Z)) : word) = Some W_adler32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e4 : decode_any W_adler32_z_x1e4 = Some (Branch BC_LTU 28 26 840, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1e8 *)
Definition W_adler32_z_x1e8 : bv 32 := 900653667.
Lemma F_adler32_z_x1e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1e8)%Z)) : word) = Some W_adler32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e8 : decode_any W_adler32_z_x1e8 = Some (Branch BC_LTU 29 26 836, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1ec *)
Definition W_adler32_z_x1ec : bv 32 := 900685923.
Lemma F_adler32_z_x1ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1ec)%Z)) : word) = Some W_adler32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ec : decode_any W_adler32_z_x1ec = Some (Branch BC_LTU 30 26 832, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1f0 *)
Definition W_adler32_z_x1f0 : bv 32 := 867167843.
Lemma F_adler32_z_x1f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1f0)%Z)) : word) = Some W_adler32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f0 : decode_any W_adler32_z_x1f0 = Some (Branch BC_LTU 31 26 828, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1f4 *)
Definition W_adler32_z_x1f4 : bv 32 := 866413667.
Lemma F_adler32_z_x1f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1f4)%Z)) : word) = Some W_adler32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f4 : decode_any W_adler32_z_x1f4 = Some (Branch BC_LTU 8 26 824, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1f8 *)
Definition W_adler32_z_x1f8 : bv 32 := 866445923.
Lemma F_adler32_z_x1f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1f8)%Z)) : word) = Some W_adler32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f8 : decode_any W_adler32_z_x1f8 = Some (Branch BC_LTU 9 26 820, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x1fc *)
Definition W_adler32_z_x1fc : bv 32 := 866740323.
Lemma F_adler32_z_x1fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x1fc)%Z)) : word) = Some W_adler32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1fc : decode_any W_adler32_z_x1fc = Some (Branch BC_LTU 18 26 816, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x200 *)
Definition W_adler32_z_x200 : bv 32 := 866772579.
Lemma F_adler32_z_x200 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x200)%Z)) : word) = Some W_adler32_z_x200.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x200 : decode_any W_adler32_z_x200 = Some (Branch BC_LTU 19 26 812, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x204 *)
Definition W_adler32_z_x204 : bv 32 := 866804835.
Lemma F_adler32_z_x204 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x204)%Z)) : word) = Some W_adler32_z_x204.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x204 : decode_any W_adler32_z_x204 = Some (Branch BC_LTU 20 26 808, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x208 *)
Definition W_adler32_z_x208 : bv 32 := 868483.
Lemma F_adler32_z_x208 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x208)%Z)) : word) = Some W_adler32_z_x208.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x208 : decode_any W_adler32_z_x208 = Some (Load SZ1 false 1 26 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x20c *)
Definition W_adler32_z_x20c : bv 32 := 1920131.
Lemma F_adler32_z_x20c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x20c)%Z)) : word) = Some W_adler32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20c : decode_any W_adler32_z_x20c = Some (Load SZ1 false 25 26 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x210 *)
Definition W_adler32_z_x210 : bv 32 := 2968195.
Lemma F_adler32_z_x210 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x210)%Z)) : word) = Some W_adler32_z_x210.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x210 : decode_any W_adler32_z_x210 = Some (Load SZ1 false 21 26 2, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x214 *)
Definition W_adler32_z_x214 : bv 32 := 4016899.
Lemma F_adler32_z_x214 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x214)%Z)) : word) = Some W_adler32_z_x214.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x214 : decode_any W_adler32_z_x214 = Some (Load SZ1 false 22 26 3, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x218 *)
Definition W_adler32_z_x218 : bv 32 := 1509171.
Lemma F_adler32_z_x218 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x218)%Z)) : word) = Some W_adler32_z_x218.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x218 : decode_any W_adler32_z_x218 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x21c *)
Definition W_adler32_z_x21c : bv 32 := 14091955.
Lemma F_adler32_z_x21c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x21c)%Z)) : word) = Some W_adler32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x21c : decode_any W_adler32_z_x21c = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x220 *)
Definition W_adler32_z_x220 : bv 32 := 26674995.
Lemma F_adler32_z_x220 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x220)%Z)) : word) = Some W_adler32_z_x220.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x220 : decode_any W_adler32_z_x220 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x224 *)
Definition W_adler32_z_x224 : bv 32 := 15107763.
Lemma F_adler32_z_x224 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x224)%Z)) : word) = Some W_adler32_z_x224.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x224 : decode_any W_adler32_z_x224 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x228 *)
Definition W_adler32_z_x228 : bv 32 := 22480691.
Lemma F_adler32_z_x228 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x228)%Z)) : word) = Some W_adler32_z_x228.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x228 : decode_any W_adler32_z_x228 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x22c *)
Definition W_adler32_z_x22c : bv 32 := 15107763.
Lemma F_adler32_z_x22c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x22c)%Z)) : word) = Some W_adler32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x22c : decode_any W_adler32_z_x22c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x230 *)
Definition W_adler32_z_x230 : bv 32 := 23529267.
Lemma F_adler32_z_x230 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x230)%Z)) : word) = Some W_adler32_z_x230.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x230 : decode_any W_adler32_z_x230 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x234 *)
Definition W_adler32_z_x234 : bv 32 := 5065347.
Lemma F_adler32_z_x234 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x234)%Z)) : word) = Some W_adler32_z_x234.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x234 : decode_any W_adler32_z_x234 = Some (Load SZ1 false 21 26 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x238 *)
Definition W_adler32_z_x238 : bv 32 := 6114051.
Lemma F_adler32_z_x238 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x238)%Z)) : word) = Some W_adler32_z_x238.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x238 : decode_any W_adler32_z_x238 = Some (Load SZ1 false 22 26 5, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x23c *)
Definition W_adler32_z_x23c : bv 32 := 7163011.
Lemma F_adler32_z_x23c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x23c)%Z)) : word) = Some W_adler32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x23c : decode_any W_adler32_z_x23c = Some (Load SZ1 false 25 26 6, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x240 *)
Definition W_adler32_z_x240 : bv 32 := 8208515.
Lemma F_adler32_z_x240 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x240)%Z)) : word) = Some W_adler32_z_x240.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x240 : decode_any W_adler32_z_x240 = Some (Load SZ1 false 1 26 7, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x244 *)
Definition W_adler32_z_x244 : bv 32 := 15107763.
Lemma F_adler32_z_x244 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x244)%Z)) : word) = Some W_adler32_z_x244.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x244 : decode_any W_adler32_z_x244 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x248 *)
Definition W_adler32_z_x248 : bv 32 := 22480691.
Lemma F_adler32_z_x248 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x248)%Z)) : word) = Some W_adler32_z_x248.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x248 : decode_any W_adler32_z_x248 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x24c *)
Definition W_adler32_z_x24c : bv 32 := 15107763.
Lemma F_adler32_z_x24c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x24c)%Z)) : word) = Some W_adler32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24c : decode_any W_adler32_z_x24c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x250 *)
Definition W_adler32_z_x250 : bv 32 := 23529267.
Lemma F_adler32_z_x250 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x250)%Z)) : word) = Some W_adler32_z_x250.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x250 : decode_any W_adler32_z_x250 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x254 *)
Definition W_adler32_z_x254 : bv 32 := 15107763.
Lemma F_adler32_z_x254 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x254)%Z)) : word) = Some W_adler32_z_x254.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x254 : decode_any W_adler32_z_x254 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x258 *)
Definition W_adler32_z_x258 : bv 32 := 26674995.
Lemma F_adler32_z_x258 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x258)%Z)) : word) = Some W_adler32_z_x258.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x258 : decode_any W_adler32_z_x258 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x25c *)
Definition W_adler32_z_x25c : bv 32 := 15107763.
Lemma F_adler32_z_x25c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x25c)%Z)) : word) = Some W_adler32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x25c : decode_any W_adler32_z_x25c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x260 *)
Definition W_adler32_z_x260 : bv 32 := 1509171.
Lemma F_adler32_z_x260 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x260)%Z)) : word) = Some W_adler32_z_x260.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x260 : decode_any W_adler32_z_x260 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x264 *)
Definition W_adler32_z_x264 : bv 32 := 9259651.
Lemma F_adler32_z_x264 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x264)%Z)) : word) = Some W_adler32_z_x264.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x264 : decode_any W_adler32_z_x264 = Some (Load SZ1 false 21 26 8, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x268 *)
Definition W_adler32_z_x268 : bv 32 := 10308355.
Lemma F_adler32_z_x268 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x268)%Z)) : word) = Some W_adler32_z_x268.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x268 : decode_any W_adler32_z_x268 = Some (Load SZ1 false 22 26 9, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x26c *)
Definition W_adler32_z_x26c : bv 32 := 11357315.
Lemma F_adler32_z_x26c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x26c)%Z)) : word) = Some W_adler32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x26c : decode_any W_adler32_z_x26c = Some (Load SZ1 false 25 26 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x270 *)
Definition W_adler32_z_x270 : bv 32 := 12402819.
Lemma F_adler32_z_x270 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x270)%Z)) : word) = Some W_adler32_z_x270.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x270 : decode_any W_adler32_z_x270 = Some (Load SZ1 false 1 26 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x274 *)
Definition W_adler32_z_x274 : bv 32 := 15107763.
Lemma F_adler32_z_x274 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x274)%Z)) : word) = Some W_adler32_z_x274.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x274 : decode_any W_adler32_z_x274 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x278 *)
Definition W_adler32_z_x278 : bv 32 := 22480691.
Lemma F_adler32_z_x278 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x278)%Z)) : word) = Some W_adler32_z_x278.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x278 : decode_any W_adler32_z_x278 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x27c *)
Definition W_adler32_z_x27c : bv 32 := 15107763.
Lemma F_adler32_z_x27c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x27c)%Z)) : word) = Some W_adler32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x27c : decode_any W_adler32_z_x27c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x280 *)
Definition W_adler32_z_x280 : bv 32 := 23529267.
Lemma F_adler32_z_x280 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x280)%Z)) : word) = Some W_adler32_z_x280.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x280 : decode_any W_adler32_z_x280 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x284 *)
Definition W_adler32_z_x284 : bv 32 := 15107763.
Lemma F_adler32_z_x284 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x284)%Z)) : word) = Some W_adler32_z_x284.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x284 : decode_any W_adler32_z_x284 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x288 *)
Definition W_adler32_z_x288 : bv 32 := 26674995.
Lemma F_adler32_z_x288 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x288)%Z)) : word) = Some W_adler32_z_x288.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x288 : decode_any W_adler32_z_x288 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x28c *)
Definition W_adler32_z_x28c : bv 32 := 15107763.
Lemma F_adler32_z_x28c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x28c)%Z)) : word) = Some W_adler32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28c : decode_any W_adler32_z_x28c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x290 *)
Definition W_adler32_z_x290 : bv 32 := 1509171.
Lemma F_adler32_z_x290 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x290)%Z)) : word) = Some W_adler32_z_x290.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x290 : decode_any W_adler32_z_x290 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x294 *)
Definition W_adler32_z_x294 : bv 32 := 13453955.
Lemma F_adler32_z_x294 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x294)%Z)) : word) = Some W_adler32_z_x294.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x294 : decode_any W_adler32_z_x294 = Some (Load SZ1 false 21 26 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x298 *)
Definition W_adler32_z_x298 : bv 32 := 14502659.
Lemma F_adler32_z_x298 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x298)%Z)) : word) = Some W_adler32_z_x298.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x298 : decode_any W_adler32_z_x298 = Some (Load SZ1 false 22 26 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x29c *)
Definition W_adler32_z_x29c : bv 32 := 15551619.
Lemma F_adler32_z_x29c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x29c)%Z)) : word) = Some W_adler32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x29c : decode_any W_adler32_z_x29c = Some (Load SZ1 false 25 26 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2a0 *)
Definition W_adler32_z_x2a0 : bv 32 := 16597123.
Lemma F_adler32_z_x2a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2a0)%Z)) : word) = Some W_adler32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a0 : decode_any W_adler32_z_x2a0 = Some (Load SZ1 false 1 26 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2a4 *)
Definition W_adler32_z_x2a4 : bv 32 := 15107763.
Lemma F_adler32_z_x2a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2a4)%Z)) : word) = Some W_adler32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a4 : decode_any W_adler32_z_x2a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2a8 *)
Definition W_adler32_z_x2a8 : bv 32 := 22480691.
Lemma F_adler32_z_x2a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2a8)%Z)) : word) = Some W_adler32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a8 : decode_any W_adler32_z_x2a8 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2ac *)
Definition W_adler32_z_x2ac : bv 32 := 15107763.
Lemma F_adler32_z_x2ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2ac)%Z)) : word) = Some W_adler32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ac : decode_any W_adler32_z_x2ac = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2b0 *)
Definition W_adler32_z_x2b0 : bv 32 := 23529267.
Lemma F_adler32_z_x2b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2b0)%Z)) : word) = Some W_adler32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b0 : decode_any W_adler32_z_x2b0 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2b4 *)
Definition W_adler32_z_x2b4 : bv 32 := 15107763.
Lemma F_adler32_z_x2b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2b4)%Z)) : word) = Some W_adler32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b4 : decode_any W_adler32_z_x2b4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2b8 *)
Definition W_adler32_z_x2b8 : bv 32 := 26674995.
Lemma F_adler32_z_x2b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2b8)%Z)) : word) = Some W_adler32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b8 : decode_any W_adler32_z_x2b8 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2bc *)
Definition W_adler32_z_x2bc : bv 32 := 1936795.
Lemma F_adler32_z_x2bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2bc)%Z)) : word) = Some W_adler32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2bc : decode_any W_adler32_z_x2bc = Some (OpImm32 27 27 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2c0 *)
Definition W_adler32_z_x2c0 : bv 32 := 15107763.
Lemma F_adler32_z_x2c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2c0)%Z)) : word) = Some W_adler32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c0 : decode_any W_adler32_z_x2c0 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2c4 *)
Definition W_adler32_z_x2c4 : bv 32 := 1509171.
Lemma F_adler32_z_x2c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2c4)%Z)) : word) = Some W_adler32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c4 : decode_any W_adler32_z_x2c4 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2c8 *)
Definition W_adler32_z_x2c8 : bv 32 := 15107763.
Lemma F_adler32_z_x2c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2c8)%Z)) : word) = Some W_adler32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c8 : decode_any W_adler32_z_x2c8 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2cc *)
Definition W_adler32_z_x2cc : bv 32 := 17632531.
Lemma F_adler32_z_x2cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2cc)%Z)) : word) = Some W_adler32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2cc : decode_any W_adler32_z_x2cc = Some (OpImm ALU_ADD 26 26 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2d0 *)
Definition W_adler32_z_x2d0 : bv 32 := 3993869539.
Lemma F_adler32_z_x2d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2d0)%Z)) : word) = Some W_adler32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d0 : decode_any W_adler32_z_x2d0 = Some (Branch BC_NE 27 0 7928, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2d4 *)
Definition W_adler32_z_x2d4 : bv 32 := 58145459.
Lemma F_adler32_z_x2d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2d4)%Z)) : word) = Some W_adler32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d4 : decode_any W_adler32_z_x2d4 = Some (Mul M_MULHU 21 14 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2d8 *)
Definition W_adler32_z_x2d8 : bv 32 := 58112819.
Lemma F_adler32_z_x2d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2d8)%Z)) : word) = Some W_adler32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d8 : decode_any W_adler32_z_x2d8 = Some (Mul M_MULHU 22 13 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2dc *)
Definition W_adler32_z_x2dc : bv 32 := 1096223923.
Lemma F_adler32_z_x2dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2dc)%Z)) : word) = Some W_adler32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2dc : decode_any W_adler32_z_x2dc = Some (Op ALU_SUB 25 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2e0 *)
Definition W_adler32_z_x2e0 : bv 32 := 1891475.
Lemma F_adler32_z_x2e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2e0)%Z)) : word) = Some W_adler32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e0 : decode_any W_adler32_z_x2e0 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2e4 *)
Definition W_adler32_z_x2e4 : bv 32 := 22842035.
Lemma F_adler32_z_x2e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2e4)%Z)) : word) = Some W_adler32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e4 : decode_any W_adler32_z_x2e4 = Some (Op ALU_ADD 21 25 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2e8 *)
Definition W_adler32_z_x2e8 : bv 32 := 1097239731.
Lemma F_adler32_z_x2e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2e8)%Z)) : word) = Some W_adler32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e8 : decode_any W_adler32_z_x2e8 = Some (Op ALU_SUB 25 13 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2ec *)
Definition W_adler32_z_x2ec : bv 32 := 1891475.
Lemma F_adler32_z_x2ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2ec)%Z)) : word) = Some W_adler32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ec : decode_any W_adler32_z_x2ec = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2f0 *)
Definition W_adler32_z_x2f0 : bv 32 := 23890739.
Lemma F_adler32_z_x2f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2f0)%Z)) : word) = Some W_adler32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f0 : decode_any W_adler32_z_x2f0 = Some (Op ALU_ADD 22 25 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2f4 *)
Definition W_adler32_z_x2f4 : bv 32 := 16439955.
Lemma F_adler32_z_x2f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2f4)%Z)) : word) = Some W_adler32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f4 : decode_any W_adler32_z_x2f4 = Some (ShiftImm ALU_SRL 21 21 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2f8 *)
Definition W_adler32_z_x2f8 : bv 32 := 59411123.
Lemma F_adler32_z_x2f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2f8)%Z)) : word) = Some W_adler32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f8 : decode_any W_adler32_z_x2f8 = Some (Mul M_MUL 21 21 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x2fc *)
Definition W_adler32_z_x2fc : bv 32 := 1096222515.
Lemma F_adler32_z_x2fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x2fc)%Z)) : word) = Some W_adler32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2fc : decode_any W_adler32_z_x2fc = Some (Op ALU_SUB 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x300 *)
Definition W_adler32_z_x300 : bv 32 := 4610707.
Lemma F_adler32_z_x300 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x300)%Z)) : word) = Some W_adler32_z_x300.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x300 : decode_any W_adler32_z_x300 = Some (ShiftImm ALU_SRL 21 12 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x304 *)
Definition W_adler32_z_x304 : bv 32 := 16472851.
Lemma F_adler32_z_x304 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x304)%Z)) : word) = Some W_adler32_z_x304.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x304 : decode_any W_adler32_z_x304 = Some (ShiftImm ALU_SRL 22 22 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x308 *)
Definition W_adler32_z_x308 : bv 32 := 59444019.
Lemma F_adler32_z_x308 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x308)%Z)) : word) = Some W_adler32_z_x308.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x308 : decode_any W_adler32_z_x308 = Some (Mul M_MUL 22 22 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x30c *)
Definition W_adler32_z_x30c : bv 32 := 1097238195.
Lemma F_adler32_z_x30c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x30c)%Z)) : word) = Some W_adler32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30c : decode_any W_adler32_z_x30c = Some (Op ALU_SUB 13 13 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x310 *)
Definition W_adler32_z_x310 : bv 32 := 362810131.
Lemma F_adler32_z_x310 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x310)%Z)) : word) = Some W_adler32_z_x310.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x310 : decode_any W_adler32_z_x310 = Some (OpImm ALU_ADD 22 0 346, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x314 *)
Definition W_adler32_z_x314 : bv 32 := 3915083491.
Lemma F_adler32_z_x314 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x314)%Z)) : word) = Some W_adler32_z_x314.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x314 : decode_any W_adler32_z_x314 = Some (Branch BC_LTU 22 21 7836, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x318 *)
Definition W_adler32_z_x318 : bv 32 := 470157411.
Lemma F_adler32_z_x318 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x318)%Z)) : word) = Some W_adler32_z_x318.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x318 : decode_any W_adler32_z_x318 = Some (Branch BC_EQ 12 0 464, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x31c *)
Definition W_adler32_z_x31c : bv 32 := 16778515.
Lemma F_adler32_z_x31c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x31c)%Z)) : word) = Some W_adler32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x31c : decode_any W_adler32_z_x31c = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x320 *)
Definition W_adler32_z_x320 : bv 32 := 380002403.
Lemma F_adler32_z_x320 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x320)%Z)) : word) = Some W_adler32_z_x320.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x320 : decode_any W_adler32_z_x320 = Some (Branch BC_LTU 12 10 352, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x324 *)
Definition W_adler32_z_x324 : bv 32 := 4293920019.
Lemma F_adler32_z_x324 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x324)%Z)) : word) = Some W_adler32_z_x324.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x324 : decode_any W_adler32_z_x324 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x328 *)
Definition W_adler32_z_x328 : bv 32 := 4291823507.
Lemma F_adler32_z_x328 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x328)%Z)) : word) = Some W_adler32_z_x328.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x328 : decode_any W_adler32_z_x328 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x32c *)
Definition W_adler32_z_x32c : bv 32 := 4290775059.
Lemma F_adler32_z_x32c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x32c)%Z)) : word) = Some W_adler32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x32c : decode_any W_adler32_z_x32c = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x330 *)
Definition W_adler32_z_x330 : bv 32 := 4289726611.
Lemma F_adler32_z_x330 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x330)%Z)) : word) = Some W_adler32_z_x330.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x330 : decode_any W_adler32_z_x330 = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x334 *)
Definition W_adler32_z_x334 : bv 32 := 4288676499.
Lemma F_adler32_z_x334 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x334)%Z)) : word) = Some W_adler32_z_x334.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x334 : decode_any W_adler32_z_x334 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x338 *)
Definition W_adler32_z_x338 : bv 32 := 4287628051.
Lemma F_adler32_z_x338 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x338)%Z)) : word) = Some W_adler32_z_x338.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x338 : decode_any W_adler32_z_x338 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x33c *)
Definition W_adler32_z_x33c : bv 32 := 4286579603.
Lemma F_adler32_z_x33c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x33c)%Z)) : word) = Some W_adler32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x33c : decode_any W_adler32_z_x33c = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x340 *)
Definition W_adler32_z_x340 : bv 32 := 4285533715.
Lemma F_adler32_z_x340 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x340)%Z)) : word) = Some W_adler32_z_x340.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x340 : decode_any W_adler32_z_x340 = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x344 *)
Definition W_adler32_z_x344 : bv 32 := 4284485267.
Lemma F_adler32_z_x344 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x344)%Z)) : word) = Some W_adler32_z_x344.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x344 : decode_any W_adler32_z_x344 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x348 *)
Definition W_adler32_z_x348 : bv 32 := 4283436819.
Lemma F_adler32_z_x348 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x348)%Z)) : word) = Some W_adler32_z_x348.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x348 : decode_any W_adler32_z_x348 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x34c *)
Definition W_adler32_z_x34c : bv 32 := 4282388371.
Lemma F_adler32_z_x34c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x34c)%Z)) : word) = Some W_adler32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34c : decode_any W_adler32_z_x34c = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x350 *)
Definition W_adler32_z_x350 : bv 32 := 4281336851.
Lemma F_adler32_z_x350 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x350)%Z)) : word) = Some W_adler32_z_x350.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x350 : decode_any W_adler32_z_x350 = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x354 *)
Definition W_adler32_z_x354 : bv 32 := 4280288403.
Lemma F_adler32_z_x354 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x354)%Z)) : word) = Some W_adler32_z_x354.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x354 : decode_any W_adler32_z_x354 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x358 *)
Definition W_adler32_z_x358 : bv 32 := 4279240979.
Lemma F_adler32_z_x358 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x358)%Z)) : word) = Some W_adler32_z_x358.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x358 : decode_any W_adler32_z_x358 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x35c *)
Definition W_adler32_z_x35c : bv 32 := 4278192531.
Lemma F_adler32_z_x35c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x35c)%Z)) : word) = Some W_adler32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x35c : decode_any W_adler32_z_x35c = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x360 *)
Definition W_adler32_z_x360 : bv 32 := 4277144083.
Lemma F_adler32_z_x360 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x360)%Z)) : word) = Some W_adler32_z_x360.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x360 : decode_any W_adler32_z_x360 = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x364 *)
Definition W_adler32_z_x364 : bv 32 := 15731347.
Lemma F_adler32_z_x364 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x364)%Z)) : word) = Some W_adler32_z_x364.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x364 : decode_any W_adler32_z_x364 = Some (OpImm ALU_ADD 21 0 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x368 *)
Definition W_adler32_z_x368 : bv 32 := 480608867.
Lemma F_adler32_z_x368 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x368)%Z)) : word) = Some W_adler32_z_x368.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x368 : decode_any W_adler32_z_x368 = Some (Branch BC_EQ 11 10 452, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x36c *)
Definition W_adler32_z_x36c : bv 32 := 481812579.
Lemma F_adler32_z_x36c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x36c)%Z)) : word) = Some W_adler32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x36c : decode_any W_adler32_z_x36c = Some (Branch BC_LTU 15 11 448, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x370 *)
Definition W_adler32_z_x370 : bv 32 := 448294499.
Lemma F_adler32_z_x370 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x370)%Z)) : word) = Some W_adler32_z_x370.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x370 : decode_any W_adler32_z_x370 = Some (Branch BC_LTU 16 11 444, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x374 *)
Definition W_adler32_z_x374 : bv 32 := 448326755.
Lemma F_adler32_z_x374 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x374)%Z)) : word) = Some W_adler32_z_x374.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x374 : decode_any W_adler32_z_x374 = Some (Branch BC_LTU 17 11 440, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x378 *)
Definition W_adler32_z_x378 : bv 32 := 447933027.
Lemma F_adler32_z_x378 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x378)%Z)) : word) = Some W_adler32_z_x378.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x378 : decode_any W_adler32_z_x378 = Some (Branch BC_LTU 5 11 436, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x37c *)
Definition W_adler32_z_x37c : bv 32 := 447965283.
Lemma F_adler32_z_x37c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x37c)%Z)) : word) = Some W_adler32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x37c : decode_any W_adler32_z_x37c = Some (Branch BC_LTU 6 11 432, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x380 *)
Definition W_adler32_z_x380 : bv 32 := 447997539.
Lemma F_adler32_z_x380 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x380)%Z)) : word) = Some W_adler32_z_x380.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x380 : decode_any W_adler32_z_x380 = Some (Branch BC_LTU 7 11 428, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x384 *)
Definition W_adler32_z_x384 : bv 32 := 448685155.
Lemma F_adler32_z_x384 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x384)%Z)) : word) = Some W_adler32_z_x384.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x384 : decode_any W_adler32_z_x384 = Some (Branch BC_LTU 28 11 424, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x388 *)
Definition W_adler32_z_x388 : bv 32 := 448717411.
Lemma F_adler32_z_x388 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x388)%Z)) : word) = Some W_adler32_z_x388.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x388 : decode_any W_adler32_z_x388 = Some (Branch BC_LTU 29 11 420, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x38c *)
Definition W_adler32_z_x38c : bv 32 := 448749667.
Lemma F_adler32_z_x38c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x38c)%Z)) : word) = Some W_adler32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38c : decode_any W_adler32_z_x38c = Some (Branch BC_LTU 30 11 416, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x390 *)
Definition W_adler32_z_x390 : bv 32 := 415231587.
Lemma F_adler32_z_x390 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x390)%Z)) : word) = Some W_adler32_z_x390.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x390 : decode_any W_adler32_z_x390 = Some (Branch BC_LTU 31 11 412, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x394 *)
Definition W_adler32_z_x394 : bv 32 := 414477411.
Lemma F_adler32_z_x394 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x394)%Z)) : word) = Some W_adler32_z_x394.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x394 : decode_any W_adler32_z_x394 = Some (Branch BC_LTU 8 11 408, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x398 *)
Definition W_adler32_z_x398 : bv 32 := 414509667.
Lemma F_adler32_z_x398 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x398)%Z)) : word) = Some W_adler32_z_x398.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x398 : decode_any W_adler32_z_x398 = Some (Branch BC_LTU 9 11 404, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x39c *)
Definition W_adler32_z_x39c : bv 32 := 414804067.
Lemma F_adler32_z_x39c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x39c)%Z)) : word) = Some W_adler32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x39c : decode_any W_adler32_z_x39c = Some (Branch BC_LTU 18 11 400, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3a0 *)
Definition W_adler32_z_x3a0 : bv 32 := 414836323.
Lemma F_adler32_z_x3a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3a0)%Z)) : word) = Some W_adler32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a0 : decode_any W_adler32_z_x3a0 = Some (Branch BC_LTU 19 11 396, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3a4 *)
Definition W_adler32_z_x3a4 : bv 32 := 414868579.
Lemma F_adler32_z_x3a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3a4)%Z)) : word) = Some W_adler32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a4 : decode_any W_adler32_z_x3a4 = Some (Branch BC_LTU 20 11 392, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3a8 *)
Definition W_adler32_z_x3a8 : bv 32 := 379651.
Lemma F_adler32_z_x3a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3a8)%Z)) : word) = Some W_adler32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a8 : decode_any W_adler32_z_x3a8 = Some (Load SZ1 false 22 11 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3ac *)
Definition W_adler32_z_x3ac : bv 32 := 1428355.
Lemma F_adler32_z_x3ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3ac)%Z)) : word) = Some W_adler32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ac : decode_any W_adler32_z_x3ac = Some (Load SZ1 false 23 11 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3b0 *)
Definition W_adler32_z_x3b0 : bv 32 := 2477059.
Lemma F_adler32_z_x3b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3b0)%Z)) : word) = Some W_adler32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b0 : decode_any W_adler32_z_x3b0 = Some (Load SZ1 false 24 11 2, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3b4 *)
Definition W_adler32_z_x3b4 : bv 32 := 3525763.
Lemma F_adler32_z_x3b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3b4)%Z)) : word) = Some W_adler32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b4 : decode_any W_adler32_z_x3b4 = Some (Load SZ1 false 25 11 3, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3b8 *)
Definition W_adler32_z_x3b8 : bv 32 := 23529267.
Lemma F_adler32_z_x3b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3b8)%Z)) : word) = Some W_adler32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b8 : decode_any W_adler32_z_x3b8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3bc *)
Definition W_adler32_z_x3bc : bv 32 := 14091955.
Lemma F_adler32_z_x3bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3bc)%Z)) : word) = Some W_adler32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3bc : decode_any W_adler32_z_x3bc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3c0 *)
Definition W_adler32_z_x3c0 : bv 32 := 24577843.
Lemma F_adler32_z_x3c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3c0)%Z)) : word) = Some W_adler32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c0 : decode_any W_adler32_z_x3c0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3c4 *)
Definition W_adler32_z_x3c4 : bv 32 := 15107763.
Lemma F_adler32_z_x3c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3c4)%Z)) : word) = Some W_adler32_z_x3c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c4 : decode_any W_adler32_z_x3c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3c8 *)
Definition W_adler32_z_x3c8 : bv 32 := 25626419.
Lemma F_adler32_z_x3c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3c8)%Z)) : word) = Some W_adler32_z_x3c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c8 : decode_any W_adler32_z_x3c8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3cc *)
Definition W_adler32_z_x3cc : bv 32 := 15107763.
Lemma F_adler32_z_x3cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3cc)%Z)) : word) = Some W_adler32_z_x3cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3cc : decode_any W_adler32_z_x3cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3d0 *)
Definition W_adler32_z_x3d0 : bv 32 := 26674995.
Lemma F_adler32_z_x3d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3d0)%Z)) : word) = Some W_adler32_z_x3d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d0 : decode_any W_adler32_z_x3d0 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3d4 *)
Definition W_adler32_z_x3d4 : bv 32 := 4573955.
Lemma F_adler32_z_x3d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3d4)%Z)) : word) = Some W_adler32_z_x3d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d4 : decode_any W_adler32_z_x3d4 = Some (Load SZ1 false 22 11 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3d8 *)
Definition W_adler32_z_x3d8 : bv 32 := 5622659.
Lemma F_adler32_z_x3d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3d8)%Z)) : word) = Some W_adler32_z_x3d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d8 : decode_any W_adler32_z_x3d8 = Some (Load SZ1 false 23 11 5, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3dc *)
Definition W_adler32_z_x3dc : bv 32 := 6671363.
Lemma F_adler32_z_x3dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3dc)%Z)) : word) = Some W_adler32_z_x3dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3dc : decode_any W_adler32_z_x3dc = Some (Load SZ1 false 24 11 6, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3e0 *)
Definition W_adler32_z_x3e0 : bv 32 := 7720067.
Lemma F_adler32_z_x3e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3e0)%Z)) : word) = Some W_adler32_z_x3e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e0 : decode_any W_adler32_z_x3e0 = Some (Load SZ1 false 25 11 7, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3e4 *)
Definition W_adler32_z_x3e4 : bv 32 := 15107763.
Lemma F_adler32_z_x3e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3e4)%Z)) : word) = Some W_adler32_z_x3e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e4 : decode_any W_adler32_z_x3e4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3e8 *)
Definition W_adler32_z_x3e8 : bv 32 := 23529267.
Lemma F_adler32_z_x3e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3e8)%Z)) : word) = Some W_adler32_z_x3e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e8 : decode_any W_adler32_z_x3e8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3ec *)
Definition W_adler32_z_x3ec : bv 32 := 15107763.
Lemma F_adler32_z_x3ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3ec)%Z)) : word) = Some W_adler32_z_x3ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ec : decode_any W_adler32_z_x3ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3f0 *)
Definition W_adler32_z_x3f0 : bv 32 := 24577843.
Lemma F_adler32_z_x3f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3f0)%Z)) : word) = Some W_adler32_z_x3f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f0 : decode_any W_adler32_z_x3f0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3f4 *)
Definition W_adler32_z_x3f4 : bv 32 := 15107763.
Lemma F_adler32_z_x3f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3f4)%Z)) : word) = Some W_adler32_z_x3f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f4 : decode_any W_adler32_z_x3f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3f8 *)
Definition W_adler32_z_x3f8 : bv 32 := 25626419.
Lemma F_adler32_z_x3f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3f8)%Z)) : word) = Some W_adler32_z_x3f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f8 : decode_any W_adler32_z_x3f8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x3fc *)
Definition W_adler32_z_x3fc : bv 32 := 15107763.
Lemma F_adler32_z_x3fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x3fc)%Z)) : word) = Some W_adler32_z_x3fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3fc : decode_any W_adler32_z_x3fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x400 *)
Definition W_adler32_z_x400 : bv 32 := 26674995.
Lemma F_adler32_z_x400 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x400)%Z)) : word) = Some W_adler32_z_x400.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x400 : decode_any W_adler32_z_x400 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x404 *)
Definition W_adler32_z_x404 : bv 32 := 8768259.
Lemma F_adler32_z_x404 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x404)%Z)) : word) = Some W_adler32_z_x404.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x404 : decode_any W_adler32_z_x404 = Some (Load SZ1 false 22 11 8, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x408 *)
Definition W_adler32_z_x408 : bv 32 := 9816963.
Lemma F_adler32_z_x408 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x408)%Z)) : word) = Some W_adler32_z_x408.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x408 : decode_any W_adler32_z_x408 = Some (Load SZ1 false 23 11 9, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x40c *)
Definition W_adler32_z_x40c : bv 32 := 10865667.
Lemma F_adler32_z_x40c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x40c)%Z)) : word) = Some W_adler32_z_x40c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40c : decode_any W_adler32_z_x40c = Some (Load SZ1 false 24 11 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x410 *)
Definition W_adler32_z_x410 : bv 32 := 11914371.
Lemma F_adler32_z_x410 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x410)%Z)) : word) = Some W_adler32_z_x410.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x410 : decode_any W_adler32_z_x410 = Some (Load SZ1 false 25 11 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x414 *)
Definition W_adler32_z_x414 : bv 32 := 15107763.
Lemma F_adler32_z_x414 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x414)%Z)) : word) = Some W_adler32_z_x414.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x414 : decode_any W_adler32_z_x414 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x418 *)
Definition W_adler32_z_x418 : bv 32 := 23529267.
Lemma F_adler32_z_x418 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x418)%Z)) : word) = Some W_adler32_z_x418.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x418 : decode_any W_adler32_z_x418 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x41c *)
Definition W_adler32_z_x41c : bv 32 := 15107763.
Lemma F_adler32_z_x41c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x41c)%Z)) : word) = Some W_adler32_z_x41c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x41c : decode_any W_adler32_z_x41c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x420 *)
Definition W_adler32_z_x420 : bv 32 := 24577843.
Lemma F_adler32_z_x420 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x420)%Z)) : word) = Some W_adler32_z_x420.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x420 : decode_any W_adler32_z_x420 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x424 *)
Definition W_adler32_z_x424 : bv 32 := 15107763.
Lemma F_adler32_z_x424 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x424)%Z)) : word) = Some W_adler32_z_x424.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x424 : decode_any W_adler32_z_x424 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x428 *)
Definition W_adler32_z_x428 : bv 32 := 25626419.
Lemma F_adler32_z_x428 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x428)%Z)) : word) = Some W_adler32_z_x428.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x428 : decode_any W_adler32_z_x428 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x42c *)
Definition W_adler32_z_x42c : bv 32 := 15107763.
Lemma F_adler32_z_x42c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x42c)%Z)) : word) = Some W_adler32_z_x42c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x42c : decode_any W_adler32_z_x42c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x430 *)
Definition W_adler32_z_x430 : bv 32 := 26674995.
Lemma F_adler32_z_x430 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x430)%Z)) : word) = Some W_adler32_z_x430.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x430 : decode_any W_adler32_z_x430 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x434 *)
Definition W_adler32_z_x434 : bv 32 := 12962563.
Lemma F_adler32_z_x434 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x434)%Z)) : word) = Some W_adler32_z_x434.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x434 : decode_any W_adler32_z_x434 = Some (Load SZ1 false 22 11 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x438 *)
Definition W_adler32_z_x438 : bv 32 := 14011267.
Lemma F_adler32_z_x438 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x438)%Z)) : word) = Some W_adler32_z_x438.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x438 : decode_any W_adler32_z_x438 = Some (Load SZ1 false 23 11 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x43c *)
Definition W_adler32_z_x43c : bv 32 := 15059971.
Lemma F_adler32_z_x43c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x43c)%Z)) : word) = Some W_adler32_z_x43c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x43c : decode_any W_adler32_z_x43c = Some (Load SZ1 false 24 11 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x440 *)
Definition W_adler32_z_x440 : bv 32 := 16108675.
Lemma F_adler32_z_x440 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x440)%Z)) : word) = Some W_adler32_z_x440.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x440 : decode_any W_adler32_z_x440 = Some (Load SZ1 false 25 11 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x444 *)
Definition W_adler32_z_x444 : bv 32 := 15107763.
Lemma F_adler32_z_x444 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x444)%Z)) : word) = Some W_adler32_z_x444.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x444 : decode_any W_adler32_z_x444 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x448 *)
Definition W_adler32_z_x448 : bv 32 := 23529267.
Lemma F_adler32_z_x448 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x448)%Z)) : word) = Some W_adler32_z_x448.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x448 : decode_any W_adler32_z_x448 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x44c *)
Definition W_adler32_z_x44c : bv 32 := 15107763.
Lemma F_adler32_z_x44c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x44c)%Z)) : word) = Some W_adler32_z_x44c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44c : decode_any W_adler32_z_x44c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x450 *)
Definition W_adler32_z_x450 : bv 32 := 24577843.
Lemma F_adler32_z_x450 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x450)%Z)) : word) = Some W_adler32_z_x450.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x450 : decode_any W_adler32_z_x450 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x454 *)
Definition W_adler32_z_x454 : bv 32 := 15107763.
Lemma F_adler32_z_x454 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x454)%Z)) : word) = Some W_adler32_z_x454.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x454 : decode_any W_adler32_z_x454 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x458 *)
Definition W_adler32_z_x458 : bv 32 := 25626419.
Lemma F_adler32_z_x458 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x458)%Z)) : word) = Some W_adler32_z_x458.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x458 : decode_any W_adler32_z_x458 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x45c *)
Definition W_adler32_z_x45c : bv 32 := 4278584851.
Lemma F_adler32_z_x45c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x45c)%Z)) : word) = Some W_adler32_z_x45c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x45c : decode_any W_adler32_z_x45c = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x460 *)
Definition W_adler32_z_x460 : bv 32 := 17140499.
Lemma F_adler32_z_x460 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x460)%Z)) : word) = Some W_adler32_z_x460.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x460 : decode_any W_adler32_z_x460 = Some (OpImm ALU_ADD 22 11 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x464 *)
Definition W_adler32_z_x464 : bv 32 := 15107763.
Lemma F_adler32_z_x464 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x464)%Z)) : word) = Some W_adler32_z_x464.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x464 : decode_any W_adler32_z_x464 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x468 *)
Definition W_adler32_z_x468 : bv 32 := 26674995.
Lemma F_adler32_z_x468 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x468)%Z)) : word) = Some W_adler32_z_x468.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x468 : decode_any W_adler32_z_x468 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x46c *)
Definition W_adler32_z_x46c : bv 32 := 15107763.
Lemma F_adler32_z_x46c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x46c)%Z)) : word) = Some W_adler32_z_x46c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x46c : decode_any W_adler32_z_x46c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x470 *)
Definition W_adler32_z_x470 : bv 32 := 722323.
Lemma F_adler32_z_x470 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x470)%Z)) : word) = Some W_adler32_z_x470.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x470 : decode_any W_adler32_z_x470 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x474 *)
Definition W_adler32_z_x474 : bv 32 := 4006275811.
Lemma F_adler32_z_x474 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x474)%Z)) : word) = Some W_adler32_z_x474.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x474 : decode_any W_adler32_z_x474 = Some (Branch BC_LTU 21 12 7924, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x478 *)
Definition W_adler32_z_x478 : bv 32 := 722323.
Lemma F_adler32_z_x478 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x478)%Z)) : word) = Some W_adler32_z_x478.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x478 : decode_any W_adler32_z_x478 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x47c *)
Definition W_adler32_z_x47c : bv 32 := 33948259.
Lemma F_adler32_z_x47c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x47c)%Z)) : word) = Some W_adler32_z_x47c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x47c : decode_any W_adler32_z_x47c = Some (Branch BC_EQ 12 0 36, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x480 *)
Definition W_adler32_z_x480 : bv 32 := 4293920019.
Lemma F_adler32_z_x480 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x480)%Z)) : word) = Some W_adler32_z_x480.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x480 : decode_any W_adler32_z_x480 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x484 *)
Definition W_adler32_z_x484 : bv 32 := 178619491.
Lemma F_adler32_z_x484 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x484)%Z)) : word) = Some W_adler32_z_x484.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x484 : decode_any W_adler32_z_x484 = Some (Branch BC_EQ 11 10 168, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x488 *)
Definition W_adler32_z_x488 : bv 32 := 378755.
Lemma F_adler32_z_x488 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x488)%Z)) : word) = Some W_adler32_z_x488.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x488 : decode_any W_adler32_z_x488 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x48c *)
Definition W_adler32_z_x48c : bv 32 := 1410451.
Lemma F_adler32_z_x48c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x48c)%Z)) : word) = Some W_adler32_z_x48c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48c : decode_any W_adler32_z_x48c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x490 *)
Definition W_adler32_z_x490 : bv 32 := 4294313491.
Lemma F_adler32_z_x490 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x490)%Z)) : word) = Some W_adler32_z_x490.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x490 : decode_any W_adler32_z_x490 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x494 *)
Definition W_adler32_z_x494 : bv 32 := 16189235.
Lemma F_adler32_z_x494 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x494)%Z)) : word) = Some W_adler32_z_x494.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x494 : decode_any W_adler32_z_x494 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x498 *)
Definition W_adler32_z_x498 : bv 32 := 14091955.
Lemma F_adler32_z_x498 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x498)%Z)) : word) = Some W_adler32_z_x498.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x498 : decode_any W_adler32_z_x498 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x49c *)
Definition W_adler32_z_x49c : bv 32 := 4261811427.
Lemma F_adler32_z_x49c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x49c)%Z)) : word) = Some W_adler32_z_x49c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x49c : decode_any W_adler32_z_x49c = Some (Branch BC_NE 12 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4a0 *)
Definition W_adler32_z_x4a0 : bv 32 := 4294923543.
Lemma F_adler32_z_x4a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4a0)%Z)) : word) = Some W_adler32_z_x4a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a0 : decode_any W_adler32_z_x4a0 = Some (Auipc 10 1048565, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4a4 *)
Definition W_adler32_z_x4a4 : bv 32 := 1350907139.
Lemma F_adler32_z_x4a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4a4)%Z)) : word) = Some W_adler32_z_x4a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a4 : decode_any W_adler32_z_x4a4 = Some (Load SZ8 true 10 10 1288, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4a8 *)
Definition W_adler32_z_x4a8 : bv 32 := 44512691.
Lemma F_adler32_z_x4a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4a8)%Z)) : word) = Some W_adler32_z_x4a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a8 : decode_any W_adler32_z_x4a8 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4ac *)
Definition W_adler32_z_x4ac : bv 32 := 44479795.
Lemma F_adler32_z_x4ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4ac)%Z)) : word) = Some W_adler32_z_x4ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ac : decode_any W_adler32_z_x4ac = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4b0 *)
Definition W_adler32_z_x4b0 : bv 32 := 1085736499.
Lemma F_adler32_z_x4b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4b0)%Z)) : word) = Some W_adler32_z_x4b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b0 : decode_any W_adler32_z_x4b0 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4b4 *)
Definition W_adler32_z_x4b4 : bv 32 := 1463827.
Lemma F_adler32_z_x4b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4b4)%Z)) : word) = Some W_adler32_z_x4b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b4 : decode_any W_adler32_z_x4b4 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4b8 *)
Definition W_adler32_z_x4b8 : bv 32 := 11929011.
Lemma F_adler32_z_x4b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4b8)%Z)) : word) = Some W_adler32_z_x4b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b8 : decode_any W_adler32_z_x4b8 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4bc *)
Definition W_adler32_z_x4bc : bv 32 := 1084655155.
Lemma F_adler32_z_x4bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4bc)%Z)) : word) = Some W_adler32_z_x4bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4bc : decode_any W_adler32_z_x4bc = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4c0 *)
Definition W_adler32_z_x4c0 : bv 32 := 1463827.
Lemma F_adler32_z_x4c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4c0)%Z)) : word) = Some W_adler32_z_x4c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c0 : decode_any W_adler32_z_x4c0 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4c4 *)
Definition W_adler32_z_x4c4 : bv 32 := 10880307.
Lemma F_adler32_z_x4c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4c4)%Z)) : word) = Some W_adler32_z_x4c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c4 : decode_any W_adler32_z_x4c4 = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4c8 *)
Definition W_adler32_z_x4c8 : bv 32 := 67127.
Lemma F_adler32_z_x4c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4c8)%Z)) : word) = Some W_adler32_z_x4c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c8 : decode_any W_adler32_z_x4c8 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4cc *)
Definition W_adler32_z_x4cc : bv 32 := 4279633435.
Lemma F_adler32_z_x4cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4cc)%Z)) : word) = Some W_adler32_z_x4cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4cc : decode_any W_adler32_z_x4cc = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4d0 *)
Definition W_adler32_z_x4d0 : bv 32 := 16110995.
Lemma F_adler32_z_x4d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4d0)%Z)) : word) = Some W_adler32_z_x4d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d0 : decode_any W_adler32_z_x4d0 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4d4 *)
Definition W_adler32_z_x4d4 : bv 32 := 16078099.
Lemma F_adler32_z_x4d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4d4)%Z)) : word) = Some W_adler32_z_x4d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d4 : decode_any W_adler32_z_x4d4 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4d8 *)
Definition W_adler32_z_x4d8 : bv 32 := 46499251.
Lemma F_adler32_z_x4d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4d8)%Z)) : word) = Some W_adler32_z_x4d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d8 : decode_any W_adler32_z_x4d8 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4dc *)
Definition W_adler32_z_x4dc : bv 32 := 46466355.
Lemma F_adler32_z_x4dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4dc)%Z)) : word) = Some W_adler32_z_x4dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4dc : decode_any W_adler32_z_x4dc = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4e0 *)
Definition W_adler32_z_x4e0 : bv 32 := 1085736755.
Lemma F_adler32_z_x4e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4e0)%Z)) : word) = Some W_adler32_z_x4e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e0 : decode_any W_adler32_z_x4e0 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4e4 *)
Definition W_adler32_z_x4e4 : bv 32 := 1084655283.
Lemma F_adler32_z_x4e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4e4)%Z)) : word) = Some W_adler32_z_x4e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e4 : decode_any W_adler32_z_x4e4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4e8 *)
Definition W_adler32_z_x4e8 : bv 32 := 17208595.
Lemma F_adler32_z_x4e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4e8)%Z)) : word) = Some W_adler32_z_x4e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e8 : decode_any W_adler32_z_x4e8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4ec *)
Definition W_adler32_z_x4ec : bv 32 := 15033651.
Lemma F_adler32_z_x4ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4ec)%Z)) : word) = Some W_adler32_z_x4ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ec : decode_any W_adler32_z_x4ec = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4f0 *)
Definition W_adler32_z_x4f0 : bv 32 := 125907075.
Lemma F_adler32_z_x4f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4f0)%Z)) : word) = Some W_adler32_z_x4f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f0 : decode_any W_adler32_z_x4f0 = Some (Load SZ8 true 1 2 120, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4f4 *)
Definition W_adler32_z_x4f4 : bv 32 := 117519363.
Lemma F_adler32_z_x4f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4f4)%Z)) : word) = Some W_adler32_z_x4f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f4 : decode_any W_adler32_z_x4f4 = Some (Load SZ8 true 8 2 112, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4f8 *)
Definition W_adler32_z_x4f8 : bv 32 := 109130883.
Lemma F_adler32_z_x4f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4f8)%Z)) : word) = Some W_adler32_z_x4f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f8 : decode_any W_adler32_z_x4f8 = Some (Load SZ8 true 9 2 104, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x4fc *)
Definition W_adler32_z_x4fc : bv 32 := 100743427.
Lemma F_adler32_z_x4fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x4fc)%Z)) : word) = Some W_adler32_z_x4fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4fc : decode_any W_adler32_z_x4fc = Some (Load SZ8 true 18 2 96, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x500 *)
Definition W_adler32_z_x500 : bv 32 := 92354947.
Lemma F_adler32_z_x500 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x500)%Z)) : word) = Some W_adler32_z_x500.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x500 : decode_any W_adler32_z_x500 = Some (Load SZ8 true 19 2 88, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x504 *)
Definition W_adler32_z_x504 : bv 32 := 83966467.
Lemma F_adler32_z_x504 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x504)%Z)) : word) = Some W_adler32_z_x504.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x504 : decode_any W_adler32_z_x504 = Some (Load SZ8 true 20 2 80, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x508 *)
Definition W_adler32_z_x508 : bv 32 := 75577987.
Lemma F_adler32_z_x508 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x508)%Z)) : word) = Some W_adler32_z_x508.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x508 : decode_any W_adler32_z_x508 = Some (Load SZ8 true 21 2 72, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x50c *)
Definition W_adler32_z_x50c : bv 32 := 67189507.
Lemma F_adler32_z_x50c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x50c)%Z)) : word) = Some W_adler32_z_x50c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50c : decode_any W_adler32_z_x50c = Some (Load SZ8 true 22 2 64, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x510 *)
Definition W_adler32_z_x510 : bv 32 := 58801027.
Lemma F_adler32_z_x510 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x510)%Z)) : word) = Some W_adler32_z_x510.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x510 : decode_any W_adler32_z_x510 = Some (Load SZ8 true 23 2 56, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x514 *)
Definition W_adler32_z_x514 : bv 32 := 50412547.
Lemma F_adler32_z_x514 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x514)%Z)) : word) = Some W_adler32_z_x514.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x514 : decode_any W_adler32_z_x514 = Some (Load SZ8 true 24 2 48, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x518 *)
Definition W_adler32_z_x518 : bv 32 := 42024067.
Lemma F_adler32_z_x518 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x518)%Z)) : word) = Some W_adler32_z_x518.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x518 : decode_any W_adler32_z_x518 = Some (Load SZ8 true 25 2 40, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x51c *)
Definition W_adler32_z_x51c : bv 32 := 33635587.
Lemma F_adler32_z_x51c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x51c)%Z)) : word) = Some W_adler32_z_x51c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x51c : decode_any W_adler32_z_x51c = Some (Load SZ8 true 26 2 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x520 *)
Definition W_adler32_z_x520 : bv 32 := 25247107.
Lemma F_adler32_z_x520 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x520)%Z)) : word) = Some W_adler32_z_x520.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x520 : decode_any W_adler32_z_x520 = Some (Load SZ8 true 27 2 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x524 *)
Definition W_adler32_z_x524 : bv 32 := 134283539.
Lemma F_adler32_z_x524 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x524)%Z)) : word) = Some W_adler32_z_x524.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x524 : decode_any W_adler32_z_x524 = Some (OpImm ALU_ADD 2 2 128, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x528 *)
Definition W_adler32_z_x528 : bv 32 := 32871.
Lemma F_adler32_z_x528 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x528)%Z)) : word) = Some W_adler32_z_x528.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x528 : decode_any W_adler32_z_x528 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_z+0x52c *)
Definition W_adler32_z_x52c : bv 32 := 3221229683.
Lemma F_adler32_z_x52c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_z + 0x52c)%Z)) : word) = Some W_adler32_z_x52c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x52c : decode_any W_adler32_z_x52c = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* adler32+0x0 *)
Definition W_adler32_x0 : bv 32 := 33953299.
Lemma F_adler32_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32 + 0x0)%Z)) : word) = Some W_adler32_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_x0 : decode_any W_adler32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32+0x4 *)
Definition W_adler32_x4 : bv 32 := 33969683.
Lemma F_adler32_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32 + 0x4)%Z)) : word) = Some W_adler32_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_x4 : decode_any W_adler32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32+0x8 *)
Definition W_adler32_x8 : bv 32 := 2896162927.
Lemma F_adler32_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32 + 0x8)%Z)) : word) = Some W_adler32_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_x8 : decode_any W_adler32_x8 = Some (Jal 0 2095816, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x0 *)
Definition W_adler32_combine_x0 : bv 32 := 168182371.
Lemma F_adler32_combine_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x0)%Z)) : word) = Some W_adler32_combine_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x0 : decode_any W_adler32_combine_x0 = Some (Branch BC_LT 12 0 164, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x4 *)
Definition W_adler32_combine_x4 : bv 32 := 4294923927.
Lemma F_adler32_combine_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x4)%Z)) : word) = Some W_adler32_combine_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x4 : decode_any W_adler32_combine_x4 = Some (Auipc 13 1048565, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x8 *)
Definition W_adler32_combine_x8 : bv 32 := 67383.
Lemma F_adler32_combine_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x8)%Z)) : word) = Some W_adler32_combine_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x8 : decode_any W_adler32_combine_x8 = Some (Lui 14 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xc *)
Definition W_adler32_combine_xc : bv 32 := 268498871.
Lemma F_adler32_combine_xc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xc)%Z)) : word) = Some W_adler32_combine_xc.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xc : decode_any W_adler32_combine_xc = Some (Lui 15 65551, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x10 *)
Definition W_adler32_combine_x10 : bv 32 := 17127451.
Lemma F_adler32_combine_x10 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x10)%Z)) : word) = Some W_adler32_combine_x10.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x10 : decode_any W_adler32_combine_x10 = Some (ShiftImm32 ALU_SRL 16 10 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x14 *)
Definition W_adler32_combine_x14 : bv 32 := 17160347.
Lemma F_adler32_combine_x14 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x14)%Z)) : word) = Some W_adler32_combine_x14.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x14 : decode_any W_adler32_combine_x14 = Some (ShiftImm32 ALU_SRL 17 11 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x18 *)
Definition W_adler32_combine_x18 : bv 32 := 4294902455.
Lemma F_adler32_combine_x18 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x18)%Z)) : word) = Some W_adler32_combine_x18.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x18 : decode_any W_adler32_combine_x18 = Some (Lui 5 1048560, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x1c *)
Definition W_adler32_combine_x1c : bv 32 := 1183233667.
Lemma F_adler32_combine_x1c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x1c)%Z)) : word) = Some W_adler32_combine_x1c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x1c : decode_any W_adler32_combine_x1c = Some (Load SZ8 true 13 13 1128, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x20 *)
Definition W_adler32_combine_x20 : bv 32 := 18352179.
Lemma F_adler32_combine_x20 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x20)%Z)) : word) = Some W_adler32_combine_x20.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x20 : decode_any W_adler32_combine_x20 = Some (Op ALU_ADD 16 16 17, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x24 *)
Definition W_adler32_combine_x24 : bv 32 := 4294379675.
Lemma F_adler32_combine_x24 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x24)%Z)) : word) = Some W_adler32_combine_x24.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x24 : decode_any W_adler32_combine_x24 = Some (OpImm32 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x28 *)
Definition W_adler32_combine_x28 : bv 32 := 18182963.
Lemma F_adler32_combine_x28 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x28)%Z)) : word) = Some W_adler32_combine_x28.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x28 : decode_any W_adler32_combine_x28 = Some (Op ALU_AND 6 10 17, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x2c *)
Definition W_adler32_combine_x2c : bv 32 := 18216243.
Lemma F_adler32_combine_x2c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x2c)%Z)) : word) = Some W_adler32_combine_x2c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x2c : decode_any W_adler32_combine_x2c = Some (Op ALU_AND 10 11 17, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x30 *)
Definition W_adler32_combine_x30 : bv 32 := 18352179.
Lemma F_adler32_combine_x30 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x30)%Z)) : word) = Some W_adler32_combine_x30.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x30 : decode_any W_adler32_combine_x30 = Some (Op ALU_ADD 16 16 17, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x34 *)
Definition W_adler32_combine_x34 : bv 32 := 10683699.
Lemma F_adler32_combine_x34 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x34)%Z)) : word) = Some W_adler32_combine_x34.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x34 : decode_any W_adler32_combine_x34 = Some (Op ALU_ADD 10 6 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x38 *)
Definition W_adler32_combine_x38 : bv 32 := 18155699.
Lemma F_adler32_combine_x38 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x38)%Z)) : word) = Some W_adler32_combine_x38.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x38 : decode_any W_adler32_combine_x38 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x3c *)
Definition W_adler32_combine_x3c : bv 32 := 47592755.
Lemma F_adler32_combine_x3c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x3c)%Z)) : word) = Some W_adler32_combine_x3c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x3c : decode_any W_adler32_combine_x3c = Some (Mul M_MULHU 10 12 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x40 *)
Definition W_adler32_combine_x40 : bv 32 := 1084622259.
Lemma F_adler32_combine_x40 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x40)%Z)) : word) = Some W_adler32_combine_x40.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x40 : decode_any W_adler32_combine_x40 = Some (Op ALU_SUB 11 12 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x44 *)
Definition W_adler32_combine_x44 : bv 32 := 1430931.
Lemma F_adler32_combine_x44 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x44)%Z)) : word) = Some W_adler32_combine_x44.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x44 : decode_any W_adler32_combine_x44 = Some (ShiftImm ALU_SRL 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x48 *)
Definition W_adler32_combine_x48 : bv 32 := 10847667.
Lemma F_adler32_combine_x48 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x48)%Z)) : word) = Some W_adler32_combine_x48.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x48 : decode_any W_adler32_combine_x48 = Some (Op ALU_ADD 11 11 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x4c *)
Definition W_adler32_combine_x4c : bv 32 := 4279698331.
Lemma F_adler32_combine_x4c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x4c)%Z)) : word) = Some W_adler32_combine_x4c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x4c : decode_any W_adler32_combine_x4c = Some (OpImm32 7 14 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x50 *)
Definition W_adler32_combine_x50 : bv 32 := 3643283.
Lemma F_adler32_combine_x50 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x50)%Z)) : word) = Some W_adler32_combine_x50.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x50 : decode_any W_adler32_combine_x50 = Some (ShiftImm ALU_SLL 15 15 3, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x54 *)
Definition W_adler32_combine_x54 : bv 32 := 4278650139.
Lemma F_adler32_combine_x54 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x54)%Z)) : word) = Some W_adler32_combine_x54.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x54 : decode_any W_adler32_combine_x54 = Some (OpImm32 10 14 4080, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x58 *)
Definition W_adler32_combine_x58 : bv 32 := 118982419.
Lemma F_adler32_combine_x58 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x58)%Z)) : word) = Some W_adler32_combine_x58.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x58 : decode_any W_adler32_combine_x58 = Some (OpImm ALU_ADD 14 15 113, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x5c *)
Definition W_adler32_combine_x5c : bv 32 := 4279797395.
Lemma F_adler32_combine_x5c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x5c)%Z)) : word) = Some W_adler32_combine_x5c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x5c : decode_any W_adler32_combine_x5c = Some (OpImm ALU_ADD 13 17 4081, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x60 *)
Definition W_adler32_combine_x60 : bv 32 := 16110995.
Lemma F_adler32_combine_x60 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x60)%Z)) : word) = Some W_adler32_combine_x60.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x60 : decode_any W_adler32_combine_x60 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x64 *)
Definition W_adler32_combine_x64 : bv 32 := 41256371.
Lemma F_adler32_combine_x64 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x64)%Z)) : word) = Some W_adler32_combine_x64.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x64 : decode_any W_adler32_combine_x64 = Some (Mul M_MUL 11 11 7, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x68 *)
Definition W_adler32_combine_x68 : bv 32 := 1085670963.
Lemma F_adler32_combine_x68 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x68)%Z)) : word) = Some W_adler32_combine_x68.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x68 : decode_any W_adler32_combine_x68 = Some (Op ALU_SUB 12 12 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x6c *)
Definition W_adler32_combine_x6c : bv 32 := 40240563.
Lemma F_adler32_combine_x6c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x6c)%Z)) : word) = Some W_adler32_combine_x6c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x6c : decode_any W_adler32_combine_x6c = Some (Mul M_MUL 11 12 6, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x70 *)
Definition W_adler32_combine_x70 : bv 32 := 1086850611.
Lemma F_adler32_combine_x70 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x70)%Z)) : word) = Some W_adler32_combine_x70.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x70 : decode_any W_adler32_combine_x70 = Some (Op ALU_SUB 12 16 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x74 *)
Definition W_adler32_combine_x74 : bv 32 := 48596787.
Lemma F_adler32_combine_x74 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x74)%Z)) : word) = Some W_adler32_combine_x74.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x74 : decode_any W_adler32_combine_x74 = Some (Mul M_MUL 14 11 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x78 *)
Definition W_adler32_combine_x78 : bv 32 := 49764115.
Lemma F_adler32_combine_x78 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x78)%Z)) : word) = Some W_adler32_combine_x78.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x78 : decode_any W_adler32_combine_x78 = Some (ShiftImm ALU_SRL 14 14 47, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x7c *)
Definition W_adler32_combine_x7c : bv 32 := 41355059.
Lemma F_adler32_combine_x7c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x7c)%Z)) : word) = Some W_adler32_combine_x7c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x7c : decode_any W_adler32_combine_x7c = Some (Mul M_MUL 14 14 7, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x80 *)
Definition W_adler32_combine_x80 : bv 32 := 1088783803.
Lemma F_adler32_combine_x80 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x80)%Z)) : word) = Some W_adler32_combine_x80.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x80 : decode_any W_adler32_combine_x80 = Some (Op32 ALU_SUB 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x84 *)
Definition W_adler32_combine_x84 : bv 32 := 33920403.
Lemma F_adler32_combine_x84 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x84)%Z)) : word) = Some W_adler32_combine_x84.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x84 : decode_any W_adler32_combine_x84 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x88 *)
Definition W_adler32_combine_x88 : bv 32 := 33936787.
Lemma F_adler32_combine_x88 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x88)%Z)) : word) = Some W_adler32_combine_x88.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x88 : decode_any W_adler32_combine_x88 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x8c *)
Definition W_adler32_combine_x8c : bv 32 := 11929011.
Lemma F_adler32_combine_x8c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x8c)%Z)) : word) = Some W_adler32_combine_x8c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x8c : decode_any W_adler32_combine_x8c = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x90 *)
Definition W_adler32_combine_x90 : bv 32 := 4280649107.
Lemma F_adler32_combine_x90 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x90)%Z)) : word) = Some W_adler32_combine_x90.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x90 : decode_any W_adler32_combine_x90 = Some (OpImm ALU_ADD 11 11 4082, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x94 *)
Definition W_adler32_combine_x94 : bv 32 := 15894043.
Lemma F_adler32_combine_x94 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x94)%Z)) : word) = Some W_adler32_combine_x94.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x94 : decode_any W_adler32_combine_x94 = Some (OpImm32 12 5 15, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x98 *)
Definition W_adler32_combine_x98 : bv 32 := 13986915.
Lemma F_adler32_combine_x98 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x98)%Z)) : word) = Some W_adler32_combine_x98.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x98 : decode_any W_adler32_combine_x98 = Some (Branch BC_LTU 10 13 24, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x9c *)
Definition W_adler32_combine_x9c : bv 32 := 329363.
Lemma F_adler32_combine_x9c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x9c)%Z)) : word) = Some W_adler32_combine_x9c.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x9c : decode_any W_adler32_combine_x9c = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xa0 *)
Definition W_adler32_combine_xa0 : bv 32 := 20971631.
Lemma F_adler32_combine_xa0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xa0)%Z)) : word) = Some W_adler32_combine_xa0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xa0 : decode_any W_adler32_combine_xa0 = Some (Jal 0 20, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xa4 *)
Definition W_adler32_combine_xa4 : bv 32 := 4293920019.
Lemma F_adler32_combine_xa4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xa4)%Z)) : word) = Some W_adler32_combine_xa4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xa4 : decode_any W_adler32_combine_xa4 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xa8 *)
Definition W_adler32_combine_xa8 : bv 32 := 33903891.
Lemma F_adler32_combine_xa8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xa8)%Z)) : word) = Some W_adler32_combine_xa8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xa8 : decode_any W_adler32_combine_xa8 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xac *)
Definition W_adler32_combine_xac : bv 32 := 32871.
Lemma F_adler32_combine_xac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xac)%Z)) : word) = Some W_adler32_combine_xac.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xac : decode_any W_adler32_combine_xac = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xb0 *)
Definition W_adler32_combine_xb0 : bv 32 := 13010611.
Lemma F_adler32_combine_xb0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xb0)%Z)) : word) = Some W_adler32_combine_xb0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xb0 : decode_any W_adler32_combine_xb0 = Some (Op ALU_ADD 13 13 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xb4 *)
Definition W_adler32_combine_xb4 : bv 32 := 13973299.
Lemma F_adler32_combine_xb4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xb4)%Z)) : word) = Some W_adler32_combine_xb4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xb4 : decode_any W_adler32_combine_xb4 = Some (Op ALU_SLTU 14 10 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xb8 *)
Definition W_adler32_combine_xb8 : bv 32 := 1088423731.
Lemma F_adler32_combine_xb8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xb8)%Z)) : word) = Some W_adler32_combine_xb8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xb8 : decode_any W_adler32_combine_xb8 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xbc *)
Definition W_adler32_combine_xbc : bv 32 := 13071923.
Lemma F_adler32_combine_xbc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xbc)%Z)) : word) = Some W_adler32_combine_xbc.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xbc : decode_any W_adler32_combine_xbc = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xc0 *)
Definition W_adler32_combine_xc0 : bv 32 := 132919.
Lemma F_adler32_combine_xc0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xc0)%Z)) : word) = Some W_adler32_combine_xc0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xc0 : decode_any W_adler32_combine_xc0 = Some (Lui 14 32, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xc4 *)
Definition W_adler32_combine_xc4 : bv 32 := 13010483.
Lemma F_adler32_combine_xc4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xc4)%Z)) : word) = Some W_adler32_combine_xc4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xc4 : decode_any W_adler32_combine_xc4 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xc8 *)
Definition W_adler32_combine_xc8 : bv 32 := 4294837943.
Lemma F_adler32_combine_xc8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xc8)%Z)) : word) = Some W_adler32_combine_xc8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xc8 : decode_any W_adler32_combine_xc8 = Some (Lui 13 1048544, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xcc *)
Definition W_adler32_combine_xcc : bv 32 := 4262922011.
Lemma F_adler32_combine_xcc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xcc)%Z)) : word) = Some W_adler32_combine_xcc.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xcc : decode_any W_adler32_combine_xcc = Some (OpImm32 14 14 4065, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xd0 *)
Definition W_adler32_combine_xd0 : bv 32 := 31884955.
Lemma F_adler32_combine_xd0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xd0)%Z)) : word) = Some W_adler32_combine_xd0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xd0 : decode_any W_adler32_combine_xd0 = Some (OpImm32 13 13 30, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xd4 *)
Definition W_adler32_combine_xd4 : bv 32 := 12007219.
Lemma F_adler32_combine_xd4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xd4)%Z)) : word) = Some W_adler32_combine_xd4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xd4 : decode_any W_adler32_combine_xd4 = Some (Op ALU_SLTU 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xd8 *)
Definition W_adler32_combine_xd8 : bv 32 := 1088423731.
Lemma F_adler32_combine_xd8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xd8)%Z)) : word) = Some W_adler32_combine_xd8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xd8 : decode_any W_adler32_combine_xd8 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xdc *)
Definition W_adler32_combine_xdc : bv 32 := 14120627.
Lemma F_adler32_combine_xdc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xdc)%Z)) : word) = Some W_adler32_combine_xdc.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xdc : decode_any W_adler32_combine_xdc = Some (Op ALU_AND 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xe0 *)
Definition W_adler32_combine_xe0 : bv 32 := 4026595127.
Lemma F_adler32_combine_xe0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xe0)%Z)) : word) = Some W_adler32_combine_xe0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xe0 : decode_any W_adler32_combine_xe0 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xe4 *)
Definition W_adler32_combine_xe4 : bv 32 := 13993395.
Lemma F_adler32_combine_xe4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xe4)%Z)) : word) = Some W_adler32_combine_xe4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xe4 : decode_any W_adler32_combine_xe4 = Some (Op ALU_ADD 11 11 13, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xe8 *)
Definition W_adler32_combine_xe8 : bv 32 := 11875635.
Lemma F_adler32_combine_xe8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xe8)%Z)) : word) = Some W_adler32_combine_xe8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xe8 : decode_any W_adler32_combine_xe8 = Some (Op ALU_SLTU 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xec *)
Definition W_adler32_combine_xec : bv 32 := 17143187.
Lemma F_adler32_combine_xec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xec)%Z)) : word) = Some W_adler32_combine_xec.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xec : decode_any W_adler32_combine_xec = Some (ShiftImm ALU_SLL 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xf0 *)
Definition W_adler32_combine_xf0 : bv 32 := 1084228915.
Lemma F_adler32_combine_xf0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xf0)%Z)) : word) = Some W_adler32_combine_xf0.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xf0 : decode_any W_adler32_combine_xf0 = Some (Op ALU_SUB 10 0 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xf4 *)
Definition W_adler32_combine_xf4 : bv 32 := 4658963.
Lemma F_adler32_combine_xf4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xf4)%Z)) : word) = Some W_adler32_combine_xf4.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xf4 : decode_any W_adler32_combine_xf4 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xf8 *)
Definition W_adler32_combine_xf8 : bv 32 := 15037747.
Lemma F_adler32_combine_xf8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xf8)%Z)) : word) = Some W_adler32_combine_xf8.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xf8 : decode_any W_adler32_combine_xf8 = Some (Op ALU_AND 10 10 14, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0xfc *)
Definition W_adler32_combine_xfc : bv 32 := 10847539.
Lemma F_adler32_combine_xfc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0xfc)%Z)) : word) = Some W_adler32_combine_xfc.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_xfc : decode_any W_adler32_combine_xfc = Some (Op ALU_ADD 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x100 *)
Definition W_adler32_combine_x100 : bv 32 := 12936499.
Lemma F_adler32_combine_x100 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x100)%Z)) : word) = Some W_adler32_combine_x100.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x100 : decode_any W_adler32_combine_x100 = Some (Op ALU_OR 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* adler32_combine+0x104 *)
Definition W_adler32_combine_x104 : bv 32 := 32871.
Lemma F_adler32_combine_x104 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_adler32_combine + 0x104)%Z)) : word) = Some W_adler32_combine_x104.
Proof. vm_refl. Qed.
Lemma D_adler32_combine_x104 : decode_any W_adler32_combine_x104 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x0 *)
Definition W_crc32_z_x0 : bv 32 := 4177592595.
Lemma F_crc32_z_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x0)%Z)) : word) = Some W_crc32_z_x0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x0 : decode_any W_crc32_z_x0 = Some (OpImm ALU_ADD 2 2 3984, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4 *)
Definition W_crc32_z_x4 : bv 32 := 101790755.
Lemma F_crc32_z_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4)%Z)) : word) = Some W_crc32_z_x4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4 : decode_any W_crc32_z_x4 = Some (Store SZ8 2 1 104, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x8 *)
Definition W_crc32_z_x8 : bv 32 := 109129763.
Lemma F_crc32_z_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x8)%Z)) : word) = Some W_crc32_z_x8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x8 : decode_any W_crc32_z_x8 = Some (Store SZ8 2 8 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xc *)
Definition W_crc32_z_xc : bv 32 := 76626979.
Lemma F_crc32_z_xc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xc)%Z)) : word) = Some W_crc32_z_xc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc : decode_any W_crc32_z_xc = Some (Store SZ8 2 9 88, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x10 *)
Definition W_crc32_z_x10 : bv 32 := 86063139.
Lemma F_crc32_z_x10 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x10)%Z)) : word) = Some W_crc32_z_x10.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x10 : decode_any W_crc32_z_x10 = Some (Store SZ8 2 18 80, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x14 *)
Definition W_crc32_z_x14 : bv 32 := 87110691.
Lemma F_crc32_z_x14 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x14)%Z)) : word) = Some W_crc32_z_x14.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x14 : decode_any W_crc32_z_x14 = Some (Store SZ8 2 19 72, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x18 *)
Definition W_crc32_z_x18 : bv 32 := 88158243.
Lemma F_crc32_z_x18 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x18)%Z)) : word) = Some W_crc32_z_x18.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x18 : decode_any W_crc32_z_x18 = Some (Store SZ8 2 20 64, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1c *)
Definition W_crc32_z_x1c : bv 32 := 55655459.
Lemma F_crc32_z_x1c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1c)%Z)) : word) = Some W_crc32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c : decode_any W_crc32_z_x1c = Some (Store SZ8 2 21 56, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x20 *)
Definition W_crc32_z_x20 : bv 32 := 56703011.
Lemma F_crc32_z_x20 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x20)%Z)) : word) = Some W_crc32_z_x20.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x20 : decode_any W_crc32_z_x20 = Some (Store SZ8 2 22 48, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x24 *)
Definition W_crc32_z_x24 : bv 32 := 57750563.
Lemma F_crc32_z_x24 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x24)%Z)) : word) = Some W_crc32_z_x24.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x24 : decode_any W_crc32_z_x24 = Some (Store SZ8 2 23 40, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x28 *)
Definition W_crc32_z_x28 : bv 32 := 58798115.
Lemma F_crc32_z_x28 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x28)%Z)) : word) = Some W_crc32_z_x28.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x28 : decode_any W_crc32_z_x28 = Some (Store SZ8 2 24 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2c *)
Definition W_crc32_z_x2c : bv 32 := 26295331.
Lemma F_crc32_z_x2c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2c)%Z)) : word) = Some W_crc32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c : decode_any W_crc32_z_x2c = Some (Store SZ8 2 25 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x30 *)
Definition W_crc32_z_x30 : bv 32 := 27342883.
Lemma F_crc32_z_x30 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x30)%Z)) : word) = Some W_crc32_z_x30.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x30 : decode_any W_crc32_z_x30 = Some (Store SZ8 2 26 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x34 *)
Definition W_crc32_z_x34 : bv 32 := 28390435.
Lemma F_crc32_z_x34 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x34)%Z)) : word) = Some W_crc32_z_x34.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x34 : decode_any W_crc32_z_x34 = Some (Store SZ8 2 27 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x38 *)
Definition W_crc32_z_x38 : bv 32 := 134578787.
Lemma F_crc32_z_x38 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x38)%Z)) : word) = Some W_crc32_z_x38.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x38 : decode_any W_crc32_z_x38 = Some (Branch BC_EQ 11 0 132, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3c *)
Definition W_crc32_z_x3c : bv 32 := 4294264083.
Lemma F_crc32_z_x3c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3c)%Z)) : word) = Some W_crc32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c : decode_any W_crc32_z_x3c = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x40 *)
Definition W_crc32_z_x40 : bv 32 := 24118931.
Lemma F_crc32_z_x40 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x40)%Z)) : word) = Some W_crc32_z_x40.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x40 : decode_any W_crc32_z_x40 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x44 *)
Definition W_crc32_z_x44 : bv 32 := 4294924183.
Lemma F_crc32_z_x44 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x44)%Z)) : word) = Some W_crc32_z_x44.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x44 : decode_any W_crc32_z_x44 = Some (Auipc 15 1048565, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x48 *)
Definition W_crc32_z_x48 : bv 32 := 33887507.
Lemma F_crc32_z_x48 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x48)%Z)) : word) = Some W_crc32_z_x48.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x48 : decode_any W_crc32_z_x48 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4c *)
Definition W_crc32_z_x4c : bv 32 := 33904403.
Lemma F_crc32_z_x4c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4c)%Z)) : word) = Some W_crc32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c : decode_any W_crc32_z_x4c = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x50 *)
Definition W_crc32_z_x50 : bv 32 := 608666899.
Lemma F_crc32_z_x50 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x50)%Z)) : word) = Some W_crc32_z_x50.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x50 : decode_any W_crc32_z_x50 = Some (OpImm ALU_ADD 10 15 580, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x54 *)
Definition W_crc32_z_x54 : bv 32 := 1389782627.
Lemma F_crc32_z_x54 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x54)%Z)) : word) = Some W_crc32_z_x54.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x54 : decode_any W_crc32_z_x54 = Some (Branch BC_LTU 12 13 1324, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x58 *)
Definition W_crc32_z_x58 : bv 32 := 3536531.
Lemma F_crc32_z_x58 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x58)%Z)) : word) = Some W_crc32_z_x58.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x58 : decode_any W_crc32_z_x58 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5c *)
Definition W_crc32_z_x5c : bv 32 := 101090403.
Lemma F_crc32_z_x5c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5c)%Z)) : word) = Some W_crc32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c : decode_any W_crc32_z_x5c = Some (Branch BC_EQ 13 0 104, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x60 *)
Definition W_crc32_z_x60 : bv 32 := 4293920403.
Lemma F_crc32_z_x60 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x60)%Z)) : word) = Some W_crc32_z_x60.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x60 : decode_any W_crc32_z_x60 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x64 *)
Definition W_crc32_z_x64 : bv 32 := 1050515.
Lemma F_crc32_z_x64 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x64)%Z)) : word) = Some W_crc32_z_x64.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x64 : decode_any W_crc32_z_x64 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x68 *)
Definition W_crc32_z_x68 : bv 32 := 361107.
Lemma F_crc32_z_x68 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x68)%Z)) : word) = Some W_crc32_z_x68.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x68 : decode_any W_crc32_z_x68 = Some (OpImm ALU_ADD 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6c *)
Definition W_crc32_z_x6c : bv 32 := 362643.
Lemma F_crc32_z_x6c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6c)%Z)) : word) = Some W_crc32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c : decode_any W_crc32_z_x6c = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x70 *)
Definition W_crc32_z_x70 : bv 32 := 395283.
Lemma F_crc32_z_x70 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x70)%Z)) : word) = Some W_crc32_z_x70.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x70 : decode_any W_crc32_z_x70 = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x74 *)
Definition W_crc32_z_x74 : bv 32 := 1893237347.
Lemma F_crc32_z_x74 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x74)%Z)) : word) = Some W_crc32_z_x74.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x74 : decode_any W_crc32_z_x74 = Some (Branch BC_EQ 17 13 1796, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x78 *)
Definition W_crc32_z_x78 : bv 32 := 574851.
Lemma F_crc32_z_x78 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x78)%Z)) : word) = Some W_crc32_z_x78.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x78 : decode_any W_crc32_z_x78 = Some (Load SZ1 false 11 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x7c *)
Definition W_crc32_z_x7c : bv 32 := 15058355.
Lemma F_crc32_z_x7c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x7c)%Z)) : word) = Some W_crc32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x7c : decode_any W_crc32_z_x7c = Some (Op ALU_XOR 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x80 *)
Definition W_crc32_z_x80 : bv 32 := 267777427.
Lemma F_crc32_z_x80 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x80)%Z)) : word) = Some W_crc32_z_x80.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x80 : decode_any W_crc32_z_x80 = Some (OpImm ALU_AND 11 11 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x84 *)
Definition W_crc32_z_x84 : bv 32 := 2463123.
Lemma F_crc32_z_x84 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x84)%Z)) : word) = Some W_crc32_z_x84.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x84 : decode_any W_crc32_z_x84 = Some (ShiftImm ALU_SLL 11 11 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x88 *)
Definition W_crc32_z_x88 : bv 32 := 11863475.
Lemma F_crc32_z_x88 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x88)%Z)) : word) = Some W_crc32_z_x88.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x88 : decode_any W_crc32_z_x88 = Some (Op ALU_ADD 11 10 11, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x8c *)
Definition W_crc32_z_x8c : bv 32 := 385795.
Lemma F_crc32_z_x8c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x8c)%Z)) : word) = Some W_crc32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x8c : decode_any W_crc32_z_x8c = Some (Load SZ4 false 6 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x90 *)
Definition W_crc32_z_x90 : bv 32 := 1607059.
Lemma F_crc32_z_x90 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x90)%Z)) : word) = Some W_crc32_z_x90.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x90 : decode_any W_crc32_z_x90 = Some (OpImm ALU_ADD 11 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x94 *)
Definition W_crc32_z_x94 : bv 32 := 8869651.
Lemma F_crc32_z_x94 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x94)%Z)) : word) = Some W_crc32_z_x94.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x94 : decode_any W_crc32_z_x94 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x98 *)
Definition W_crc32_z_x98 : bv 32 := 4294444563.
Lemma F_crc32_z_x98 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x98)%Z)) : word) = Some W_crc32_z_x98.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x98 : decode_any W_crc32_z_x98 = Some (OpImm ALU_ADD 12 16 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x9c *)
Definition W_crc32_z_x9c : bv 32 := 6768435.
Lemma F_crc32_z_x9c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x9c)%Z)) : word) = Some W_crc32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x9c : decode_any W_crc32_z_x9c = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xa0 *)
Definition W_crc32_z_xa0 : bv 32 := 1213075.
Lemma F_crc32_z_xa0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xa0)%Z)) : word) = Some W_crc32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa0 : decode_any W_crc32_z_xa0 = Some (OpImm ALU_ADD 5 5 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xa4 *)
Definition W_crc32_z_xa4 : bv 32 := 49807971.
Lemma F_crc32_z_xa4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xa4)%Z)) : word) = Some W_crc32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa4 : decode_any W_crc32_z_xa4 = Some (Branch BC_EQ 16 15 36, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xa8 *)
Definition W_crc32_z_xa8 : bv 32 := 3339027.
Lemma F_crc32_z_xa8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xa8)%Z)) : word) = Some W_crc32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa8 : decode_any W_crc32_z_xa8 = Some (OpImm ALU_AND 6 5 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xac *)
Definition W_crc32_z_xac : bv 32 := 362643.
Lemma F_crc32_z_xac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xac)%Z)) : word) = Some W_crc32_z_xac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xac : decode_any W_crc32_z_xac = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xb0 *)
Definition W_crc32_z_xb0 : bv 32 := 395283.
Lemma F_crc32_z_xb0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xb0)%Z)) : word) = Some W_crc32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb0 : decode_any W_crc32_z_xb0 = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xb4 *)
Definition W_crc32_z_xb4 : bv 32 := 4228059363.
Lemma F_crc32_z_xb4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xb4)%Z)) : word) = Some W_crc32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb4 : decode_any W_crc32_z_xb4 = Some (Branch BC_NE 6 0 8128, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xb8 *)
Definition W_crc32_z_xb8 : bv 32 := 16777327.
Lemma F_crc32_z_xb8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xb8)%Z)) : word) = Some W_crc32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb8 : decode_any W_crc32_z_xb8 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xbc *)
Definition W_crc32_z_xbc : bv 32 := 1299.
Lemma F_crc32_z_xbc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xbc)%Z)) : word) = Some W_crc32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xbc : decode_any W_crc32_z_xbc = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xc0 *)
Definition W_crc32_z_xc0 : bv 32 := 1740636271.
Lemma F_crc32_z_xc0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xc0)%Z)) : word) = Some W_crc32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc0 : decode_any W_crc32_z_xc0 = Some (Jal 0 1660, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xc4 *)
Definition W_crc32_z_xc4 : bv 32 := 361107.
Lemma F_crc32_z_xc4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xc4)%Z)) : word) = Some W_crc32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc4 : decode_any W_crc32_z_xc4 = Some (OpImm ALU_ADD 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xc8 *)
Definition W_crc32_z_xc8 : bv 32 := 3435976375.
Lemma F_crc32_z_xc8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xc8)%Z)) : word) = Some W_crc32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc8 : decode_any W_crc32_z_xc8 = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xcc *)
Definition W_crc32_z_xcc : bv 32 := 3436611227.
Lemma F_crc32_z_xcc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xcc)%Z)) : word) = Some W_crc32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xcc : decode_any W_crc32_z_xcc = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xd0 *)
Definition W_crc32_z_xd0 : bv 32 := 33986451.
Lemma F_crc32_z_xd0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xd0)%Z)) : word) = Some W_crc32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd0 : decode_any W_crc32_z_xd0 = Some (ShiftImm ALU_SLL 15 13 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xd4 *)
Definition W_crc32_z_xd4 : bv 32 := 16156339.
Lemma F_crc32_z_xd4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xd4)%Z)) : word) = Some W_crc32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd4 : decode_any W_crc32_z_xd4 = Some (Op ALU_ADD 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xd8 *)
Definition W_crc32_z_xd8 : bv 32 := 47593139.
Lemma F_crc32_z_xd8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xd8)%Z)) : word) = Some W_crc32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd8 : decode_any W_crc32_z_xd8 = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xdc *)
Definition W_crc32_z_xdc : bv 32 := 4642451.
Lemma F_crc32_z_xdc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xdc)%Z)) : word) = Some W_crc32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xdc : decode_any W_crc32_z_xdc = Some (ShiftImm ALU_SRL 13 13 4, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xe0 *)
Definition W_crc32_z_xe0 : bv 32 := 4294345619.
Lemma F_crc32_z_xe0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xe0)%Z)) : word) = Some W_crc32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe0 : decode_any W_crc32_z_xe0 = Some (OpImm ALU_ADD 7 13 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xe4 *)
Definition W_crc32_z_xe4 : bv 32 := 13709347.
Lemma F_crc32_z_xe4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xe4)%Z)) : word) = Some W_crc32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe4 : decode_any W_crc32_z_xe4 = Some (Store SZ8 2 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xe8 *)
Definition W_crc32_z_xe8 : bv 32 := 570656355.
Lemma F_crc32_z_xe8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xe8)%Z)) : word) = Some W_crc32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe8 : decode_any W_crc32_z_xe8 = Some (Branch BC_EQ 7 0 556, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xec *)
Definition W_crc32_z_xec : bv 32 := 1939.
Lemma F_crc32_z_xec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xec)%Z)) : word) = Some W_crc32_z_xec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xec : decode_any W_crc32_z_xec = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xf0 *)
Definition W_crc32_z_xf0 : bv 32 := 2067.
Lemma F_crc32_z_xf0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xf0)%Z)) : word) = Some W_crc32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf0 : decode_any W_crc32_z_xf0 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xf4 *)
Definition W_crc32_z_xf4 : bv 32 := 2195.
Lemma F_crc32_z_xf4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xf4)%Z)) : word) = Some W_crc32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf4 : decode_any W_crc32_z_xf4 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xf8 *)
Definition W_crc32_z_xf8 : bv 32 := 787.
Lemma F_crc32_z_xf8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xf8)%Z)) : word) = Some W_crc32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf8 : decode_any W_crc32_z_xf8 = Some (OpImm ALU_ADD 6 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0xfc *)
Definition W_crc32_z_xfc : bv 32 := 3341843.
Lemma F_crc32_z_xfc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0xfc)%Z)) : word) = Some W_crc32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xfc : decode_any W_crc32_z_xfc = Some (OpImm ALU_AND 28 5 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x100 *)
Definition W_crc32_z_x100 : bv 32 := 20972179.
Lemma F_crc32_z_x100 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x100)%Z)) : word) = Some W_crc32_z_x100.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x100 : decode_any W_crc32_z_x100 = Some (OpImm ALU_ADD 5 0 20, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x104 *)
Definition W_crc32_z_x104 : bv 32 := 4281339795.
Lemma F_crc32_z_x104 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x104)%Z)) : word) = Some W_crc32_z_x104.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x104 : decode_any W_crc32_z_x104 = Some (OpImm ALU_ADD 31 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x108 *)
Definition W_crc32_z_x108 : bv 32 := 4277142547.
Lemma F_crc32_z_x108 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x108)%Z)) : word) = Some W_crc32_z_x108.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x108 : decode_any W_crc32_z_x108 = Some (OpImm ALU_ADD 8 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x10c *)
Definition W_crc32_z_x10c : bv 32 := 4272948371.
Lemma F_crc32_z_x10c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x10c)%Z)) : word) = Some W_crc32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x10c : decode_any W_crc32_z_x10c = Some (OpImm ALU_ADD 9 0 4075, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x110 *)
Definition W_crc32_z_x110 : bv 32 := 4294924567.
Lemma F_crc32_z_x110 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x110)%Z)) : word) = Some W_crc32_z_x110.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x110 : decode_any W_crc32_z_x110 = Some (Auipc 18 1048565, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x114 *)
Definition W_crc32_z_x114 : bv 32 := 39223987.
Lemma F_crc32_z_x114 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x114)%Z)) : word) = Some W_crc32_z_x114.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x114 : decode_any W_crc32_z_x114 = Some (Mul M_MUL 5 13 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x118 *)
Definition W_crc32_z_x118 : bv 32 := 1468598547.
Lemma F_crc32_z_x118 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x118)%Z)) : word) = Some W_crc32_z_x118.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x118 : decode_any W_crc32_z_x118 = Some (OpImm ALU_ADD 18 18 1400, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x11c *)
Definition W_crc32_z_x11c : bv 32 := 5604019.
Lemma F_crc32_z_x11c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x11c)%Z)) : word) = Some W_crc32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x11c : decode_any W_crc32_z_x11c = Some (Op ALU_ADD 5 11 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x120 *)
Definition W_crc32_z_x120 : bv 32 := 1074334099.
Lemma F_crc32_z_x120 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x120)%Z)) : word) = Some W_crc32_z_x120.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x120 : decode_any W_crc32_z_x120 = Some (OpImm ALU_ADD 19 18 1024, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x124 *)
Definition W_crc32_z_x124 : bv 32 := 2147027603.
Lemma F_crc32_z_x124 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x124)%Z)) : word) = Some W_crc32_z_x124.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x124 : decode_any W_crc32_z_x124 = Some (OpImm ALU_ADD 21 18 2047, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x128 *)
Definition W_crc32_z_x128 : bv 32 := 4274160275.
Lemma F_crc32_z_x128 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x128)%Z)) : word) = Some W_crc32_z_x128.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x128 : decode_any W_crc32_z_x128 = Some (OpImm ALU_ADD 5 5 4076, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x12c *)
Definition W_crc32_z_x12c : bv 32 := 1739283.
Lemma F_crc32_z_x12c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x12c)%Z)) : word) = Some W_crc32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x12c : decode_any W_crc32_z_x12c = Some (OpImm ALU_ADD 20 21 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x130 *)
Definition W_crc32_z_x130 : bv 32 := 1075481235.
Lemma F_crc32_z_x130 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x130)%Z)) : word) = Some W_crc32_z_x130.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x130 : decode_any W_crc32_z_x130 = Some (OpImm ALU_ADD 21 21 1025, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x134 *)
Definition W_crc32_z_x134 : bv 32 := 1678643811.
Lemma F_crc32_z_x134 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x134)%Z)) : word) = Some W_crc32_z_x134.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x134 : decode_any W_crc32_z_x134 = Some (Branch BC_NE 28 0 1604, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x138 *)
Definition W_crc32_z_x138 : bv 32 := 4289726099.
Lemma F_crc32_z_x138 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x138)%Z)) : word) = Some W_crc32_z_x138.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x138 : decode_any W_crc32_z_x138 = Some (OpImm ALU_ADD 13 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x13c *)
Definition W_crc32_z_x13c : bv 32 := 1656155747.
Lemma F_crc32_z_x13c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x13c)%Z)) : word) = Some W_crc32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x13c : decode_any W_crc32_z_x13c = Some (Branch BC_LTU 13 11 1596, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x140 *)
Definition W_crc32_z_x140 : bv 32 := 4285531795.
Lemma F_crc32_z_x140 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x140)%Z)) : word) = Some W_crc32_z_x140.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x140 : decode_any W_crc32_z_x140 = Some (OpImm ALU_ADD 13 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x144 *)
Definition W_crc32_z_x144 : bv 32 := 1656154723.
Lemma F_crc32_z_x144 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x144)%Z)) : word) = Some W_crc32_z_x144.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x144 : decode_any W_crc32_z_x144 = Some (Branch BC_LTU 13 11 1588, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x148 *)
Definition W_crc32_z_x148 : bv 32 := 1656744035.
Lemma F_crc32_z_x148 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x148)%Z)) : word) = Some W_crc32_z_x148.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x148 : decode_any W_crc32_z_x148 = Some (Branch BC_LTU 31 11 1584, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x14c *)
Definition W_crc32_z_x14c : bv 32 := 1655989859.
Lemma F_crc32_z_x14c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x14c)%Z)) : word) = Some W_crc32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x14c : decode_any W_crc32_z_x14c = Some (Branch BC_LTU 8 11 1580, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x150 *)
Definition W_crc32_z_x150 : bv 32 := 1656022115.
Lemma F_crc32_z_x150 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x150)%Z)) : word) = Some W_crc32_z_x150.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x150 : decode_any W_crc32_z_x150 = Some (Branch BC_LTU 9 11 1576, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x154 *)
Definition W_crc32_z_x154 : bv 32 := 371459.
Lemma F_crc32_z_x154 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x154)%Z)) : word) = Some W_crc32_z_x154.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x154 : decode_any W_crc32_z_x154 = Some (Load SZ4 true 22 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x158 *)
Definition W_crc32_z_x158 : bv 32 := 4565891.
Lemma F_crc32_z_x158 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x158)%Z)) : word) = Some W_crc32_z_x158.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x158 : decode_any W_crc32_z_x158 = Some (Load SZ4 true 23 11 4, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x15c *)
Definition W_crc32_z_x15c : bv 32 := 8760323.
Lemma F_crc32_z_x15c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x15c)%Z)) : word) = Some W_crc32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x15c : decode_any W_crc32_z_x15c = Some (Load SZ4 true 24 11 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x160 *)
Definition W_crc32_z_x160 : bv 32 := 12954755.
Lemma F_crc32_z_x160 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x160)%Z)) : word) = Some W_crc32_z_x160.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x160 : decode_any W_crc32_z_x160 = Some (Load SZ4 true 25 11 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x164 *)
Definition W_crc32_z_x164 : bv 32 := 17149187.
Lemma F_crc32_z_x164 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x164)%Z)) : word) = Some W_crc32_z_x164.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x164 : decode_any W_crc32_z_x164 = Some (Load SZ4 true 26 11 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x168 *)
Definition W_crc32_z_x168 : bv 32 := 4294149011.
Lemma F_crc32_z_x168 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x168)%Z)) : word) = Some W_crc32_z_x168.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x168 : decode_any W_crc32_z_x168 = Some (OpImm ALU_ADD 7 7 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x16c *)
Definition W_crc32_z_x16c : bv 32 := 15419187.
Lemma F_crc32_z_x16c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x16c)%Z)) : word) = Some W_crc32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x16c : decode_any W_crc32_z_x16c = Some (Op ALU_XOR 14 22 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x170 *)
Definition W_crc32_z_x170 : bv 32 := 7062323.
Lemma F_crc32_z_x170 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x170)%Z)) : word) = Some W_crc32_z_x170.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x170 : decode_any W_crc32_z_x170 = Some (Op ALU_XOR 6 23 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x174 *)
Definition W_crc32_z_x174 : bv 32 := 18630835.
Lemma F_crc32_z_x174 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x174)%Z)) : word) = Some W_crc32_z_x174.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x174 : decode_any W_crc32_z_x174 = Some (Op ALU_XOR 17 24 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x178 *)
Definition W_crc32_z_x178 : bv 32 := 17614899.
Lemma F_crc32_z_x178 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x178)%Z)) : word) = Some W_crc32_z_x178.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x178 : decode_any W_crc32_z_x178 = Some (Op ALU_XOR 16 25 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x17c *)
Definition W_crc32_z_x17c : bv 32 := 16598963.
Lemma F_crc32_z_x17c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x17c)%Z)) : word) = Some W_crc32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x17c : decode_any W_crc32_z_x17c = Some (Op ALU_XOR 15 26 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x180 *)
Definition W_crc32_z_x180 : bv 32 := 267877139.
Lemma F_crc32_z_x180 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x180)%Z)) : word) = Some W_crc32_z_x180.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x180 : decode_any W_crc32_z_x180 = Some (OpImm ALU_AND 22 14 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x184 *)
Definition W_crc32_z_x184 : bv 32 := 267615123.
Lemma F_crc32_z_x184 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x184)%Z)) : word) = Some W_crc32_z_x184.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x184 : decode_any W_crc32_z_x184 = Some (OpImm ALU_AND 23 6 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x188 *)
Definition W_crc32_z_x188 : bv 32 := 267975699.
Lemma F_crc32_z_x188 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x188)%Z)) : word) = Some W_crc32_z_x188.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x188 : decode_any W_crc32_z_x188 = Some (OpImm ALU_AND 24 17 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x18c *)
Definition W_crc32_z_x18c : bv 32 := 267943059.
Lemma F_crc32_z_x18c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x18c)%Z)) : word) = Some W_crc32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x18c : decode_any W_crc32_z_x18c = Some (OpImm ALU_AND 25 16 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x190 *)
Definition W_crc32_z_x190 : bv 32 := 267910419.
Lemma F_crc32_z_x190 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x190)%Z)) : word) = Some W_crc32_z_x190.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x190 : decode_any W_crc32_z_x190 = Some (OpImm ALU_AND 26 15 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x194 *)
Definition W_crc32_z_x194 : bv 32 := 6774163.
Lemma F_crc32_z_x194 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x194)%Z)) : word) = Some W_crc32_z_x194.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x194 : decode_any W_crc32_z_x194 = Some (ShiftImm ALU_SRL 27 14 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x198 *)
Definition W_crc32_z_x198 : bv 32 := 6508691.
Lemma F_crc32_z_x198 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x198)%Z)) : word) = Some W_crc32_z_x198.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x198 : decode_any W_crc32_z_x198 = Some (ShiftImm ALU_SRL 1 6 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x19c *)
Definition W_crc32_z_x19c : bv 32 := 6870675.
Lemma F_crc32_z_x19c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x19c)%Z)) : word) = Some W_crc32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x19c : decode_any W_crc32_z_x19c = Some (ShiftImm ALU_SRL 13 17 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1a0 *)
Definition W_crc32_z_x1a0 : bv 32 := 6839955.
Lemma F_crc32_z_x1a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1a0)%Z)) : word) = Some W_crc32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a0 : decode_any W_crc32_z_x1a0 = Some (ShiftImm ALU_SRL 29 16 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1a4 *)
Definition W_crc32_z_x1a4 : bv 32 := 6807315.
Lemma F_crc32_z_x1a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1a4)%Z)) : word) = Some W_crc32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a4 : decode_any W_crc32_z_x1a4 = Some (ShiftImm ALU_SRL 30 15 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1a8 *)
Definition W_crc32_z_x1a8 : bv 32 := 2824979.
Lemma F_crc32_z_x1a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1a8)%Z)) : word) = Some W_crc32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a8 : decode_any W_crc32_z_x1a8 = Some (ShiftImm ALU_SLL 22 22 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1ac *)
Definition W_crc32_z_x1ac : bv 32 := 2857875.
Lemma F_crc32_z_x1ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1ac)%Z)) : word) = Some W_crc32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1ac : decode_any W_crc32_z_x1ac = Some (ShiftImm ALU_SLL 23 23 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1b0 *)
Definition W_crc32_z_x1b0 : bv 32 := 2890771.
Lemma F_crc32_z_x1b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1b0)%Z)) : word) = Some W_crc32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b0 : decode_any W_crc32_z_x1b0 = Some (ShiftImm ALU_SLL 24 24 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1b4 *)
Definition W_crc32_z_x1b4 : bv 32 := 2923667.
Lemma F_crc32_z_x1b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1b4)%Z)) : word) = Some W_crc32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b4 : decode_any W_crc32_z_x1b4 = Some (ShiftImm ALU_SLL 25 25 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1b8 *)
Definition W_crc32_z_x1b8 : bv 32 := 2956563.
Lemma F_crc32_z_x1b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1b8)%Z)) : word) = Some W_crc32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b8 : decode_any W_crc32_z_x1b8 = Some (ShiftImm ALU_SLL 26 26 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1bc *)
Definition W_crc32_z_x1bc : bv 32 := 1070464403.
Lemma F_crc32_z_x1bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1bc)%Z)) : word) = Some W_crc32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1bc : decode_any W_crc32_z_x1bc = Some (OpImm ALU_AND 27 27 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1c0 *)
Definition W_crc32_z_x1c0 : bv 32 := 1069609107.
Lemma F_crc32_z_x1c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1c0)%Z)) : word) = Some W_crc32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c0 : decode_any W_crc32_z_x1c0 = Some (OpImm ALU_AND 1 1 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1c4 *)
Definition W_crc32_z_x1c4 : bv 32 := 1070003859.
Lemma F_crc32_z_x1c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1c4)%Z)) : word) = Some W_crc32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c4 : decode_any W_crc32_z_x1c4 = Some (OpImm ALU_AND 13 13 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1c8 *)
Definition W_crc32_z_x1c8 : bv 32 := 23661363.
Lemma F_crc32_z_x1c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1c8)%Z)) : word) = Some W_crc32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c8 : decode_any W_crc32_z_x1c8 = Some (Op ALU_ADD 22 18 22, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1cc *)
Definition W_crc32_z_x1cc : bv 32 := 24710067.
Lemma F_crc32_z_x1cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1cc)%Z)) : word) = Some W_crc32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1cc : decode_any W_crc32_z_x1cc = Some (Op ALU_ADD 23 18 23, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1d0 *)
Definition W_crc32_z_x1d0 : bv 32 := 25758771.
Lemma F_crc32_z_x1d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1d0)%Z)) : word) = Some W_crc32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d0 : decode_any W_crc32_z_x1d0 = Some (Op ALU_ADD 24 18 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1d4 *)
Definition W_crc32_z_x1d4 : bv 32 := 26807475.
Lemma F_crc32_z_x1d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1d4)%Z)) : word) = Some W_crc32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d4 : decode_any W_crc32_z_x1d4 = Some (Op ALU_ADD 25 18 25, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1d8 *)
Definition W_crc32_z_x1d8 : bv 32 := 27856179.
Lemma F_crc32_z_x1d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1d8)%Z)) : word) = Some W_crc32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d8 : decode_any W_crc32_z_x1d8 = Some (Op ALU_ADD 26 18 26, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1dc *)
Definition W_crc32_z_x1dc : bv 32 := 28937651.
Lemma F_crc32_z_x1dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1dc)%Z)) : word) = Some W_crc32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1dc : decode_any W_crc32_z_x1dc = Some (Op ALU_ADD 27 19 27, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1e0 *)
Definition W_crc32_z_x1e0 : bv 32 := 1671347.
Lemma F_crc32_z_x1e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1e0)%Z)) : word) = Some W_crc32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e0 : decode_any W_crc32_z_x1e0 = Some (Op ALU_ADD 1 19 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1e4 *)
Definition W_crc32_z_x1e4 : bv 32 := 14255795.
Lemma F_crc32_z_x1e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1e4)%Z)) : word) = Some W_crc32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e4 : decode_any W_crc32_z_x1e4 = Some (Op ALU_ADD 13 19 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1e8 *)
Definition W_crc32_z_x1e8 : bv 32 := 863491.
Lemma F_crc32_z_x1e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1e8)%Z)) : word) = Some W_crc32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e8 : decode_any W_crc32_z_x1e8 = Some (Load SZ4 true 26 26 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1ec *)
Definition W_crc32_z_x1ec : bv 32 := 896387.
Lemma F_crc32_z_x1ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1ec)%Z)) : word) = Some W_crc32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1ec : decode_any W_crc32_z_x1ec = Some (Load SZ4 true 27 27 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1f0 *)
Definition W_crc32_z_x1f0 : bv 32 := 731907.
Lemma F_crc32_z_x1f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1f0)%Z)) : word) = Some W_crc32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f0 : decode_any W_crc32_z_x1f0 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1f4 *)
Definition W_crc32_z_x1f4 : bv 32 := 764803.
Lemma F_crc32_z_x1f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1f4)%Z)) : word) = Some W_crc32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f4 : decode_any W_crc32_z_x1f4 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1f8 *)
Definition W_crc32_z_x1f8 : bv 32 := 797699.
Lemma F_crc32_z_x1f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1f8)%Z)) : word) = Some W_crc32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f8 : decode_any W_crc32_z_x1f8 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x1fc *)
Definition W_crc32_z_x1fc : bv 32 := 830595.
Lemma F_crc32_z_x1fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x1fc)%Z)) : word) = Some W_crc32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1fc : decode_any W_crc32_z_x1fc = Some (Load SZ4 true 25 25 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x200 *)
Definition W_crc32_z_x200 : bv 32 := 41091.
Lemma F_crc32_z_x200 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x200)%Z)) : word) = Some W_crc32_z_x200.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x200 : decode_any W_crc32_z_x200 = Some (Load SZ4 true 1 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x204 *)
Definition W_crc32_z_x204 : bv 32 := 435843.
Lemma F_crc32_z_x204 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x204)%Z)) : word) = Some W_crc32_z_x204.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x204 : decode_any W_crc32_z_x204 = Some (Load SZ4 true 13 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x208 *)
Definition W_crc32_z_x208 : bv 32 := 23972659.
Lemma F_crc32_z_x208 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x208)%Z)) : word) = Some W_crc32_z_x208.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x208 : decode_any W_crc32_z_x208 = Some (Op ALU_XOR 22 27 22, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x20c *)
Definition W_crc32_z_x20c : bv 32 := 15162771.
Lemma F_crc32_z_x20c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x20c)%Z)) : word) = Some W_crc32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x20c : decode_any W_crc32_z_x20c = Some (ShiftImm ALU_SRL 27 14 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x210 *)
Definition W_crc32_z_x210 : bv 32 := 24169395.
Lemma F_crc32_z_x210 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x210)%Z)) : word) = Some W_crc32_z_x210.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x210 : decode_any W_crc32_z_x210 = Some (Op ALU_XOR 23 1 23, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x214 *)
Definition W_crc32_z_x214 : bv 32 := 14897299.
Lemma F_crc32_z_x214 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x214)%Z)) : word) = Some W_crc32_z_x214.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x214 : decode_any W_crc32_z_x214 = Some (ShiftImm ALU_SRL 1 6 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x218 *)
Definition W_crc32_z_x218 : bv 32 := 25609907.
Lemma F_crc32_z_x218 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x218)%Z)) : word) = Some W_crc32_z_x218.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x218 : decode_any W_crc32_z_x218 = Some (Op ALU_XOR 13 13 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x21c *)
Definition W_crc32_z_x21c : bv 32 := 15260691.
Lemma F_crc32_z_x21c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x21c)%Z)) : word) = Some W_crc32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x21c : decode_any W_crc32_z_x21c = Some (ShiftImm ALU_SRL 24 17 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x220 *)
Definition W_crc32_z_x220 : bv 32 := 1070530195.
Lemma F_crc32_z_x220 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x220)%Z)) : word) = Some W_crc32_z_x220.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x220 : decode_any W_crc32_z_x220 = Some (OpImm ALU_AND 29 29 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x224 *)
Definition W_crc32_z_x224 : bv 32 := 1070563091.
Lemma F_crc32_z_x224 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x224)%Z)) : word) = Some W_crc32_z_x224.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x224 : decode_any W_crc32_z_x224 = Some (OpImm ALU_AND 30 30 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x228 *)
Definition W_crc32_z_x228 : bv 32 := 1070464403.
Lemma F_crc32_z_x228 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x228)%Z)) : word) = Some W_crc32_z_x228.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x228 : decode_any W_crc32_z_x228 = Some (OpImm ALU_AND 27 27 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x22c *)
Definition W_crc32_z_x22c : bv 32 := 1069609107.
Lemma F_crc32_z_x22c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x22c)%Z)) : word) = Some W_crc32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x22c : decode_any W_crc32_z_x22c = Some (OpImm ALU_AND 1 1 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x230 *)
Definition W_crc32_z_x230 : bv 32 := 31035059.
Lemma F_crc32_z_x230 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x230)%Z)) : word) = Some W_crc32_z_x230.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x230 : decode_any W_crc32_z_x230 = Some (Op ALU_ADD 29 19 29, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x234 *)
Definition W_crc32_z_x234 : bv 32 := 32083763.
Lemma F_crc32_z_x234 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x234)%Z)) : word) = Some W_crc32_z_x234.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x234 : decode_any W_crc32_z_x234 = Some (Op ALU_ADD 30 19 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x238 *)
Definition W_crc32_z_x238 : bv 32 := 28970419.
Lemma F_crc32_z_x238 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x238)%Z)) : word) = Some W_crc32_z_x238.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x238 : decode_any W_crc32_z_x238 = Some (Op ALU_ADD 27 20 27, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x23c *)
Definition W_crc32_z_x23c : bv 32 := 1704115.
Lemma F_crc32_z_x23c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x23c)%Z)) : word) = Some W_crc32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x23c : decode_any W_crc32_z_x23c = Some (Op ALU_ADD 1 20 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x240 *)
Definition W_crc32_z_x240 : bv 32 := 962179.
Lemma F_crc32_z_x240 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x240)%Z)) : word) = Some W_crc32_z_x240.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x240 : decode_any W_crc32_z_x240 = Some (Load SZ4 true 29 29 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x244 *)
Definition W_crc32_z_x244 : bv 32 := 995075.
Lemma F_crc32_z_x244 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x244)%Z)) : word) = Some W_crc32_z_x244.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x244 : decode_any W_crc32_z_x244 = Some (Load SZ4 true 30 30 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x248 *)
Definition W_crc32_z_x248 : bv 32 := 896387.
Lemma F_crc32_z_x248 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x248)%Z)) : word) = Some W_crc32_z_x248.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x248 : decode_any W_crc32_z_x248 = Some (Load SZ4 true 27 27 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x24c *)
Definition W_crc32_z_x24c : bv 32 := 41091.
Lemma F_crc32_z_x24c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x24c)%Z)) : word) = Some W_crc32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x24c : decode_any W_crc32_z_x24c = Some (Load SZ4 true 1 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x250 *)
Definition W_crc32_z_x250 : bv 32 := 27184819.
Lemma F_crc32_z_x250 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x250)%Z)) : word) = Some W_crc32_z_x250.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x250 : decode_any W_crc32_z_x250 = Some (Op ALU_XOR 29 29 25, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x254 *)
Definition W_crc32_z_x254 : bv 32 := 15228051.
Lemma F_crc32_z_x254 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x254)%Z)) : word) = Some W_crc32_z_x254.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x254 : decode_any W_crc32_z_x254 = Some (ShiftImm ALU_SRL 25 16 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x258 *)
Definition W_crc32_z_x258 : bv 32 := 28266291.
Lemma F_crc32_z_x258 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x258)%Z)) : word) = Some W_crc32_z_x258.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x258 : decode_any W_crc32_z_x258 = Some (Op ALU_XOR 30 30 26, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x25c *)
Definition W_crc32_z_x25c : bv 32 := 15195411.
Lemma F_crc32_z_x25c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x25c)%Z)) : word) = Some W_crc32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x25c : decode_any W_crc32_z_x25c = Some (ShiftImm ALU_SRL 26 15 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x260 *)
Definition W_crc32_z_x260 : bv 32 := 25646875.
Lemma F_crc32_z_x260 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x260)%Z)) : word) = Some W_crc32_z_x260.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x260 : decode_any W_crc32_z_x260 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x264 *)
Definition W_crc32_z_x264 : bv 32 := 25383707.
Lemma F_crc32_z_x264 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x264)%Z)) : word) = Some W_crc32_z_x264.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x264 : decode_any W_crc32_z_x264 = Some (ShiftImm32 ALU_SRL 6 6 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x268 *)
Definition W_crc32_z_x268 : bv 32 := 25745563.
Lemma F_crc32_z_x268 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x268)%Z)) : word) = Some W_crc32_z_x268.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x268 : decode_any W_crc32_z_x268 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x26c *)
Definition W_crc32_z_x26c : bv 32 := 25712667.
Lemma F_crc32_z_x26c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x26c)%Z)) : word) = Some W_crc32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x26c : decode_any W_crc32_z_x26c = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x270 *)
Definition W_crc32_z_x270 : bv 32 := 25679771.
Lemma F_crc32_z_x270 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x270)%Z)) : word) = Some W_crc32_z_x270.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x270 : decode_any W_crc32_z_x270 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x274 *)
Definition W_crc32_z_x274 : bv 32 := 1070365715.
Lemma F_crc32_z_x274 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x274)%Z)) : word) = Some W_crc32_z_x274.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x274 : decode_any W_crc32_z_x274 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x278 *)
Definition W_crc32_z_x278 : bv 32 := 1070398611.
Lemma F_crc32_z_x278 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x278)%Z)) : word) = Some W_crc32_z_x278.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x278 : decode_any W_crc32_z_x278 = Some (OpImm ALU_AND 25 25 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x27c *)
Definition W_crc32_z_x27c : bv 32 := 1070431507.
Lemma F_crc32_z_x27c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x27c)%Z)) : word) = Some W_crc32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x27c : decode_any W_crc32_z_x27c = Some (OpImm ALU_AND 26 26 1020, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x280 *)
Definition W_crc32_z_x280 : bv 32 := 2561811.
Lemma F_crc32_z_x280 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x280)%Z)) : word) = Some W_crc32_z_x280.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x280 : decode_any W_crc32_z_x280 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x284 *)
Definition W_crc32_z_x284 : bv 32 := 2298643.
Lemma F_crc32_z_x284 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x284)%Z)) : word) = Some W_crc32_z_x284.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x284 : decode_any W_crc32_z_x284 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x288 *)
Definition W_crc32_z_x288 : bv 32 := 2660499.
Lemma F_crc32_z_x288 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x288)%Z)) : word) = Some W_crc32_z_x288.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x288 : decode_any W_crc32_z_x288 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x28c *)
Definition W_crc32_z_x28c : bv 32 := 2627603.
Lemma F_crc32_z_x28c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x28c)%Z)) : word) = Some W_crc32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x28c : decode_any W_crc32_z_x28c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x290 *)
Definition W_crc32_z_x290 : bv 32 := 2594707.
Lemma F_crc32_z_x290 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x290)%Z)) : word) = Some W_crc32_z_x290.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x290 : decode_any W_crc32_z_x290 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x294 *)
Definition W_crc32_z_x294 : bv 32 := 25824307.
Lemma F_crc32_z_x294 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x294)%Z)) : word) = Some W_crc32_z_x294.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x294 : decode_any W_crc32_z_x294 = Some (Op ALU_ADD 24 20 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x298 *)
Definition W_crc32_z_x298 : bv 32 := 26873011.
Lemma F_crc32_z_x298 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x298)%Z)) : word) = Some W_crc32_z_x298.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x298 : decode_any W_crc32_z_x298 = Some (Op ALU_ADD 25 20 25, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x29c *)
Definition W_crc32_z_x29c : bv 32 := 27921715.
Lemma F_crc32_z_x29c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x29c)%Z)) : word) = Some W_crc32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x29c : decode_any W_crc32_z_x29c = Some (Op ALU_ADD 26 20 26, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2a0 *)
Definition W_crc32_z_x2a0 : bv 32 := 15370035.
Lemma F_crc32_z_x2a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2a0)%Z)) : word) = Some W_crc32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a0 : decode_any W_crc32_z_x2a0 = Some (Op ALU_ADD 14 21 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2a4 *)
Definition W_crc32_z_x2a4 : bv 32 := 6980403.
Lemma F_crc32_z_x2a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2a4)%Z)) : word) = Some W_crc32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a4 : decode_any W_crc32_z_x2a4 = Some (Op ALU_ADD 6 21 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2a8 *)
Definition W_crc32_z_x2a8 : bv 32 := 18516147.
Lemma F_crc32_z_x2a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2a8)%Z)) : word) = Some W_crc32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a8 : decode_any W_crc32_z_x2a8 = Some (Op ALU_ADD 17 21 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2ac *)
Definition W_crc32_z_x2ac : bv 32 := 17467443.
Lemma F_crc32_z_x2ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2ac)%Z)) : word) = Some W_crc32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2ac : decode_any W_crc32_z_x2ac = Some (Op ALU_ADD 16 21 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2b0 *)
Definition W_crc32_z_x2b0 : bv 32 := 16418739.
Lemma F_crc32_z_x2b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2b0)%Z)) : word) = Some W_crc32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b0 : decode_any W_crc32_z_x2b0 = Some (Op ALU_ADD 15 21 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2b4 *)
Definition W_crc32_z_x2b4 : bv 32 := 797699.
Lemma F_crc32_z_x2b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2b4)%Z)) : word) = Some W_crc32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b4 : decode_any W_crc32_z_x2b4 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2b8 *)
Definition W_crc32_z_x2b8 : bv 32 := 830595.
Lemma F_crc32_z_x2b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2b8)%Z)) : word) = Some W_crc32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b8 : decode_any W_crc32_z_x2b8 = Some (Load SZ4 true 25 25 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2bc *)
Definition W_crc32_z_x2bc : bv 32 := 863491.
Lemma F_crc32_z_x2bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2bc)%Z)) : word) = Some W_crc32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2bc : decode_any W_crc32_z_x2bc = Some (Load SZ4 true 26 26 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2c0 *)
Definition W_crc32_z_x2c0 : bv 32 := 468739.
Lemma F_crc32_z_x2c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2c0)%Z)) : word) = Some W_crc32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c0 : decode_any W_crc32_z_x2c0 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2c4 *)
Definition W_crc32_z_x2c4 : bv 32 := 205571.
Lemma F_crc32_z_x2c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2c4)%Z)) : word) = Some W_crc32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c4 : decode_any W_crc32_z_x2c4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2c8 *)
Definition W_crc32_z_x2c8 : bv 32 := 567427.
Lemma F_crc32_z_x2c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2c8)%Z)) : word) = Some W_crc32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c8 : decode_any W_crc32_z_x2c8 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2cc *)
Definition W_crc32_z_x2cc : bv 32 := 534531.
Lemma F_crc32_z_x2cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2cc)%Z)) : word) = Some W_crc32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2cc : decode_any W_crc32_z_x2cc = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2d0 *)
Definition W_crc32_z_x2d0 : bv 32 := 501635.
Lemma F_crc32_z_x2d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2d0)%Z)) : word) = Some W_crc32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d0 : decode_any W_crc32_z_x2d0 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2d4 *)
Definition W_crc32_z_x2d4 : bv 32 := 28788531.
Lemma F_crc32_z_x2d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2d4)%Z)) : word) = Some W_crc32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d4 : decode_any W_crc32_z_x2d4 = Some (Op ALU_XOR 14 14 27, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2d8 *)
Definition W_crc32_z_x2d8 : bv 32 := 1262387.
Lemma F_crc32_z_x2d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2d8)%Z)) : word) = Some W_crc32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d8 : decode_any W_crc32_z_x2d8 = Some (Op ALU_XOR 6 6 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2dc *)
Definition W_crc32_z_x2dc : bv 32 := 25741491.
Lemma F_crc32_z_x2dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2dc)%Z)) : word) = Some W_crc32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2dc : decode_any W_crc32_z_x2dc = Some (Op ALU_XOR 17 17 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2e0 *)
Definition W_crc32_z_x2e0 : bv 32 := 26757171.
Lemma F_crc32_z_x2e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2e0)%Z)) : word) = Some W_crc32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e0 : decode_any W_crc32_z_x2e0 = Some (Op ALU_XOR 16 16 25, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2e4 *)
Definition W_crc32_z_x2e4 : bv 32 := 27772851.
Lemma F_crc32_z_x2e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2e4)%Z)) : word) = Some W_crc32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e4 : decode_any W_crc32_z_x2e4 = Some (Op ALU_XOR 15 15 26, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2e8 *)
Definition W_crc32_z_x2e8 : bv 32 := 23545651.
Lemma F_crc32_z_x2e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2e8)%Z)) : word) = Some W_crc32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e8 : decode_any W_crc32_z_x2e8 = Some (Op ALU_XOR 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2ec *)
Definition W_crc32_z_x2ec : bv 32 := 24331059.
Lemma F_crc32_z_x2ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2ec)%Z)) : word) = Some W_crc32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2ec : decode_any W_crc32_z_x2ec = Some (Op ALU_XOR 6 6 23, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2f0 *)
Definition W_crc32_z_x2f0 : bv 32 := 14207155.
Lemma F_crc32_z_x2f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2f0)%Z)) : word) = Some W_crc32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f0 : decode_any W_crc32_z_x2f0 = Some (Op ALU_XOR 17 17 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2f4 *)
Definition W_crc32_z_x2f4 : bv 32 := 30951475.
Lemma F_crc32_z_x2f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2f4)%Z)) : word) = Some W_crc32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f4 : decode_any W_crc32_z_x2f4 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2f8 *)
Definition W_crc32_z_x2f8 : bv 32 := 31967155.
Lemma F_crc32_z_x2f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2f8)%Z)) : word) = Some W_crc32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f8 : decode_any W_crc32_z_x2f8 = Some (Op ALU_XOR 15 15 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x2fc *)
Definition W_crc32_z_x2fc : bv 32 := 21333395.
Lemma F_crc32_z_x2fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x2fc)%Z)) : word) = Some W_crc32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2fc : decode_any W_crc32_z_x2fc = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x300 *)
Definition W_crc32_z_x300 : bv 32 := 3791887075.
Lemma F_crc32_z_x300 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x300)%Z)) : word) = Some W_crc32_z_x300.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x300 : decode_any W_crc32_z_x300 = Some (Branch BC_NE 7 0 7732, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x304 *)
Definition W_crc32_z_x304 : bv 32 := 165267.
Lemma F_crc32_z_x304 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x304)%Z)) : word) = Some W_crc32_z_x304.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x304 : decode_any W_crc32_z_x304 = Some (OpImm ALU_ADD 11 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x308 *)
Definition W_crc32_z_x308 : bv 32 := 3339923.
Lemma F_crc32_z_x308 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x308)%Z)) : word) = Some W_crc32_z_x308.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x308 : decode_any W_crc32_z_x308 = Some (OpImm ALU_AND 13 5 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x30c *)
Definition W_crc32_z_x30c : bv 32 := 33980515.
Lemma F_crc32_z_x30c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x30c)%Z)) : word) = Some W_crc32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x30c : decode_any W_crc32_z_x30c = Some (Branch BC_EQ 13 0 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x310 *)
Definition W_crc32_z_x310 : bv 32 := 1182793839.
Lemma F_crc32_z_x310 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x310)%Z)) : word) = Some W_crc32_z_x310.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x310 : decode_any W_crc32_z_x310 = Some (Jal 0 1128, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x314 *)
Definition W_crc32_z_x314 : bv 32 := 787.
Lemma F_crc32_z_x314 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x314)%Z)) : word) = Some W_crc32_z_x314.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x314 : decode_any W_crc32_z_x314 = Some (OpImm ALU_ADD 6 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x318 *)
Definition W_crc32_z_x318 : bv 32 := 2195.
Lemma F_crc32_z_x318 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x318)%Z)) : word) = Some W_crc32_z_x318.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x318 : decode_any W_crc32_z_x318 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x31c *)
Definition W_crc32_z_x31c : bv 32 := 2067.
Lemma F_crc32_z_x31c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x31c)%Z)) : word) = Some W_crc32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x31c : decode_any W_crc32_z_x31c = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x320 *)
Definition W_crc32_z_x320 : bv 32 := 1939.
Lemma F_crc32_z_x320 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x320)%Z)) : word) = Some W_crc32_z_x320.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x320 : decode_any W_crc32_z_x320 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x324 *)
Definition W_crc32_z_x324 : bv 32 := 3339923.
Lemma F_crc32_z_x324 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x324)%Z)) : word) = Some W_crc32_z_x324.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x324 : decode_any W_crc32_z_x324 = Some (OpImm ALU_AND 13 5 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x328 *)
Definition W_crc32_z_x328 : bv 32 := 1141282915.
Lemma F_crc32_z_x328 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x328)%Z)) : word) = Some W_crc32_z_x328.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x328 : decode_any W_crc32_z_x328 = Some (Branch BC_NE 13 0 1104, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x32c *)
Definition W_crc32_z_x32c : bv 32 := 4289726099.
Lemma F_crc32_z_x32c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x32c)%Z)) : word) = Some W_crc32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x32c : decode_any W_crc32_z_x32c = Some (OpImm ALU_ADD 13 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x330 *)
Definition W_crc32_z_x330 : bv 32 := 1152836707.
Lemma F_crc32_z_x330 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x330)%Z)) : word) = Some W_crc32_z_x330.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x330 : decode_any W_crc32_z_x330 = Some (Branch BC_LTU 13 11 1096, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x334 *)
Definition W_crc32_z_x334 : bv 32 := 4285531795.
Lemma F_crc32_z_x334 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x334)%Z)) : word) = Some W_crc32_z_x334.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x334 : decode_any W_crc32_z_x334 = Some (OpImm ALU_ADD 13 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x338 *)
Definition W_crc32_z_x338 : bv 32 := 1152835683.
Lemma F_crc32_z_x338 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x338)%Z)) : word) = Some W_crc32_z_x338.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x338 : decode_any W_crc32_z_x338 = Some (Branch BC_LTU 13 11 1088, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x33c *)
Definition W_crc32_z_x33c : bv 32 := 4281337491.
Lemma F_crc32_z_x33c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x33c)%Z)) : word) = Some W_crc32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x33c : decode_any W_crc32_z_x33c = Some (OpImm ALU_ADD 13 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x340 *)
Definition W_crc32_z_x340 : bv 32 := 1119284323.
Lemma F_crc32_z_x340 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x340)%Z)) : word) = Some W_crc32_z_x340.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x340 : decode_any W_crc32_z_x340 = Some (Branch BC_LTU 13 11 1080, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x344 *)
Definition W_crc32_z_x344 : bv 32 := 4277143187.
Lemma F_crc32_z_x344 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x344)%Z)) : word) = Some W_crc32_z_x344.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x344 : decode_any W_crc32_z_x344 = Some (OpImm ALU_ADD 13 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x348 *)
Definition W_crc32_z_x348 : bv 32 := 1119283299.
Lemma F_crc32_z_x348 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x348)%Z)) : word) = Some W_crc32_z_x348.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x348 : decode_any W_crc32_z_x348 = Some (Branch BC_LTU 13 11 1072, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x34c *)
Definition W_crc32_z_x34c : bv 32 := 4272948883.
Lemma F_crc32_z_x34c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x34c)%Z)) : word) = Some W_crc32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x34c : decode_any W_crc32_z_x34c = Some (OpImm ALU_ADD 13 0 4075, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x350 *)
Definition W_crc32_z_x350 : bv 32 := 1119282275.
Lemma F_crc32_z_x350 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x350)%Z)) : word) = Some W_crc32_z_x350.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x350 : decode_any W_crc32_z_x350 = Some (Branch BC_LTU 13 11 1064, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x354 *)
Definition W_crc32_z_x354 : bv 32 := 369283.
Lemma F_crc32_z_x354 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x354)%Z)) : word) = Some W_crc32_z_x354.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x354 : decode_any W_crc32_z_x354 = Some (Load SZ4 true 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x358 *)
Definition W_crc32_z_x358 : bv 32 := 4563843.
Lemma F_crc32_z_x358 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x358)%Z)) : word) = Some W_crc32_z_x358.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x358 : decode_any W_crc32_z_x358 = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x35c *)
Definition W_crc32_z_x35c : bv 32 := 8760835.
Lemma F_crc32_z_x35c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x35c)%Z)) : word) = Some W_crc32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x35c : decode_any W_crc32_z_x35c = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x360 *)
Definition W_crc32_z_x360 : bv 32 := 12955267.
Lemma F_crc32_z_x360 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x360)%Z)) : word) = Some W_crc32_z_x360.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x360 : decode_any W_crc32_z_x360 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x364 *)
Definition W_crc32_z_x364 : bv 32 := 14862003.
Lemma F_crc32_z_x364 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x364)%Z)) : word) = Some W_crc32_z_x364.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x364 : decode_any W_crc32_z_x364 = Some (Op ALU_XOR 13 5 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x368 *)
Definition W_crc32_z_x368 : bv 32 := 267843347.
Lemma F_crc32_z_x368 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x368)%Z)) : word) = Some W_crc32_z_x368.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x368 : decode_any W_crc32_z_x368 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x36c *)
Definition W_crc32_z_x36c : bv 32 := 2561811.
Lemma F_crc32_z_x36c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x36c)%Z)) : word) = Some W_crc32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x36c : decode_any W_crc32_z_x36c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x370 *)
Definition W_crc32_z_x370 : bv 32 := 15009587.
Lemma F_crc32_z_x370 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x370)%Z)) : word) = Some W_crc32_z_x370.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x370 : decode_any W_crc32_z_x370 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x374 *)
Definition W_crc32_z_x374 : bv 32 := 468739.
Lemma F_crc32_z_x374 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x374)%Z)) : word) = Some W_crc32_z_x374.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x374 : decode_any W_crc32_z_x374 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x378 *)
Definition W_crc32_z_x378 : bv 32 := 8836763.
Lemma F_crc32_z_x378 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x378)%Z)) : word) = Some W_crc32_z_x378.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x378 : decode_any W_crc32_z_x378 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x37c *)
Definition W_crc32_z_x37c : bv 32 := 14108339.
Lemma F_crc32_z_x37c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x37c)%Z)) : word) = Some W_crc32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x37c : decode_any W_crc32_z_x37c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x380 *)
Definition W_crc32_z_x380 : bv 32 := 267843347.
Lemma F_crc32_z_x380 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x380)%Z)) : word) = Some W_crc32_z_x380.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x380 : decode_any W_crc32_z_x380 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x384 *)
Definition W_crc32_z_x384 : bv 32 := 2561811.
Lemma F_crc32_z_x384 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x384)%Z)) : word) = Some W_crc32_z_x384.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x384 : decode_any W_crc32_z_x384 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x388 *)
Definition W_crc32_z_x388 : bv 32 := 15009587.
Lemma F_crc32_z_x388 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x388)%Z)) : word) = Some W_crc32_z_x388.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x388 : decode_any W_crc32_z_x388 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x38c *)
Definition W_crc32_z_x38c : bv 32 := 468739.
Lemma F_crc32_z_x38c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x38c)%Z)) : word) = Some W_crc32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x38c : decode_any W_crc32_z_x38c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x390 *)
Definition W_crc32_z_x390 : bv 32 := 8836763.
Lemma F_crc32_z_x390 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x390)%Z)) : word) = Some W_crc32_z_x390.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x390 : decode_any W_crc32_z_x390 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x394 *)
Definition W_crc32_z_x394 : bv 32 := 14108339.
Lemma F_crc32_z_x394 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x394)%Z)) : word) = Some W_crc32_z_x394.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x394 : decode_any W_crc32_z_x394 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x398 *)
Definition W_crc32_z_x398 : bv 32 := 267843347.
Lemma F_crc32_z_x398 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x398)%Z)) : word) = Some W_crc32_z_x398.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x398 : decode_any W_crc32_z_x398 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x39c *)
Definition W_crc32_z_x39c : bv 32 := 2561811.
Lemma F_crc32_z_x39c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x39c)%Z)) : word) = Some W_crc32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x39c : decode_any W_crc32_z_x39c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3a0 *)
Definition W_crc32_z_x3a0 : bv 32 := 15009587.
Lemma F_crc32_z_x3a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3a0)%Z)) : word) = Some W_crc32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a0 : decode_any W_crc32_z_x3a0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3a4 *)
Definition W_crc32_z_x3a4 : bv 32 := 468739.
Lemma F_crc32_z_x3a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3a4)%Z)) : word) = Some W_crc32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a4 : decode_any W_crc32_z_x3a4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3a8 *)
Definition W_crc32_z_x3a8 : bv 32 := 8836763.
Lemma F_crc32_z_x3a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3a8)%Z)) : word) = Some W_crc32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a8 : decode_any W_crc32_z_x3a8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3ac *)
Definition W_crc32_z_x3ac : bv 32 := 14108339.
Lemma F_crc32_z_x3ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3ac)%Z)) : word) = Some W_crc32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3ac : decode_any W_crc32_z_x3ac = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3b0 *)
Definition W_crc32_z_x3b0 : bv 32 := 267843347.
Lemma F_crc32_z_x3b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3b0)%Z)) : word) = Some W_crc32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b0 : decode_any W_crc32_z_x3b0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3b4 *)
Definition W_crc32_z_x3b4 : bv 32 := 2561811.
Lemma F_crc32_z_x3b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3b4)%Z)) : word) = Some W_crc32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b4 : decode_any W_crc32_z_x3b4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3b8 *)
Definition W_crc32_z_x3b8 : bv 32 := 15009587.
Lemma F_crc32_z_x3b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3b8)%Z)) : word) = Some W_crc32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b8 : decode_any W_crc32_z_x3b8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3bc *)
Definition W_crc32_z_x3bc : bv 32 := 468739.
Lemma F_crc32_z_x3bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3bc)%Z)) : word) = Some W_crc32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3bc : decode_any W_crc32_z_x3bc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3c0 *)
Definition W_crc32_z_x3c0 : bv 32 := 8836763.
Lemma F_crc32_z_x3c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3c0)%Z)) : word) = Some W_crc32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c0 : decode_any W_crc32_z_x3c0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3c4 *)
Definition W_crc32_z_x3c4 : bv 32 := 6735539.
Lemma F_crc32_z_x3c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3c4)%Z)) : word) = Some W_crc32_z_x3c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c4 : decode_any W_crc32_z_x3c4 = Some (Op ALU_XOR 13 13 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3c8 *)
Definition W_crc32_z_x3c8 : bv 32 := 7784115.
Lemma F_crc32_z_x3c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3c8)%Z)) : word) = Some W_crc32_z_x3c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c8 : decode_any W_crc32_z_x3c8 = Some (Op ALU_XOR 13 13 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3cc *)
Definition W_crc32_z_x3cc : bv 32 := 15124147.
Lemma F_crc32_z_x3cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3cc)%Z)) : word) = Some W_crc32_z_x3cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3cc : decode_any W_crc32_z_x3cc = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3d0 *)
Definition W_crc32_z_x3d0 : bv 32 := 267843347.
Lemma F_crc32_z_x3d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3d0)%Z)) : word) = Some W_crc32_z_x3d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d0 : decode_any W_crc32_z_x3d0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3d4 *)
Definition W_crc32_z_x3d4 : bv 32 := 2561811.
Lemma F_crc32_z_x3d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3d4)%Z)) : word) = Some W_crc32_z_x3d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d4 : decode_any W_crc32_z_x3d4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3d8 *)
Definition W_crc32_z_x3d8 : bv 32 := 15009587.
Lemma F_crc32_z_x3d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3d8)%Z)) : word) = Some W_crc32_z_x3d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d8 : decode_any W_crc32_z_x3d8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3dc *)
Definition W_crc32_z_x3dc : bv 32 := 468739.
Lemma F_crc32_z_x3dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3dc)%Z)) : word) = Some W_crc32_z_x3dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3dc : decode_any W_crc32_z_x3dc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3e0 *)
Definition W_crc32_z_x3e0 : bv 32 := 8836763.
Lemma F_crc32_z_x3e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3e0)%Z)) : word) = Some W_crc32_z_x3e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e0 : decode_any W_crc32_z_x3e0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3e4 *)
Definition W_crc32_z_x3e4 : bv 32 := 14108339.
Lemma F_crc32_z_x3e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3e4)%Z)) : word) = Some W_crc32_z_x3e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e4 : decode_any W_crc32_z_x3e4 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3e8 *)
Definition W_crc32_z_x3e8 : bv 32 := 267843347.
Lemma F_crc32_z_x3e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3e8)%Z)) : word) = Some W_crc32_z_x3e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e8 : decode_any W_crc32_z_x3e8 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3ec *)
Definition W_crc32_z_x3ec : bv 32 := 2561811.
Lemma F_crc32_z_x3ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3ec)%Z)) : word) = Some W_crc32_z_x3ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3ec : decode_any W_crc32_z_x3ec = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3f0 *)
Definition W_crc32_z_x3f0 : bv 32 := 15009587.
Lemma F_crc32_z_x3f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3f0)%Z)) : word) = Some W_crc32_z_x3f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f0 : decode_any W_crc32_z_x3f0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3f4 *)
Definition W_crc32_z_x3f4 : bv 32 := 468739.
Lemma F_crc32_z_x3f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3f4)%Z)) : word) = Some W_crc32_z_x3f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f4 : decode_any W_crc32_z_x3f4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3f8 *)
Definition W_crc32_z_x3f8 : bv 32 := 8836763.
Lemma F_crc32_z_x3f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3f8)%Z)) : word) = Some W_crc32_z_x3f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f8 : decode_any W_crc32_z_x3f8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x3fc *)
Definition W_crc32_z_x3fc : bv 32 := 14108339.
Lemma F_crc32_z_x3fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x3fc)%Z)) : word) = Some W_crc32_z_x3fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3fc : decode_any W_crc32_z_x3fc = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x400 *)
Definition W_crc32_z_x400 : bv 32 := 267843347.
Lemma F_crc32_z_x400 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x400)%Z)) : word) = Some W_crc32_z_x400.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x400 : decode_any W_crc32_z_x400 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x404 *)
Definition W_crc32_z_x404 : bv 32 := 2561811.
Lemma F_crc32_z_x404 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x404)%Z)) : word) = Some W_crc32_z_x404.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x404 : decode_any W_crc32_z_x404 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x408 *)
Definition W_crc32_z_x408 : bv 32 := 15009587.
Lemma F_crc32_z_x408 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x408)%Z)) : word) = Some W_crc32_z_x408.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x408 : decode_any W_crc32_z_x408 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x40c *)
Definition W_crc32_z_x40c : bv 32 := 468739.
Lemma F_crc32_z_x40c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x40c)%Z)) : word) = Some W_crc32_z_x40c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x40c : decode_any W_crc32_z_x40c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x410 *)
Definition W_crc32_z_x410 : bv 32 := 8836763.
Lemma F_crc32_z_x410 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x410)%Z)) : word) = Some W_crc32_z_x410.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x410 : decode_any W_crc32_z_x410 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x414 *)
Definition W_crc32_z_x414 : bv 32 := 14108339.
Lemma F_crc32_z_x414 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x414)%Z)) : word) = Some W_crc32_z_x414.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x414 : decode_any W_crc32_z_x414 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x418 *)
Definition W_crc32_z_x418 : bv 32 := 267843347.
Lemma F_crc32_z_x418 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x418)%Z)) : word) = Some W_crc32_z_x418.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x418 : decode_any W_crc32_z_x418 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x41c *)
Definition W_crc32_z_x41c : bv 32 := 2561811.
Lemma F_crc32_z_x41c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x41c)%Z)) : word) = Some W_crc32_z_x41c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x41c : decode_any W_crc32_z_x41c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x420 *)
Definition W_crc32_z_x420 : bv 32 := 15009587.
Lemma F_crc32_z_x420 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x420)%Z)) : word) = Some W_crc32_z_x420.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x420 : decode_any W_crc32_z_x420 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x424 *)
Definition W_crc32_z_x424 : bv 32 := 468739.
Lemma F_crc32_z_x424 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x424)%Z)) : word) = Some W_crc32_z_x424.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x424 : decode_any W_crc32_z_x424 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x428 *)
Definition W_crc32_z_x428 : bv 32 := 8836763.
Lemma F_crc32_z_x428 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x428)%Z)) : word) = Some W_crc32_z_x428.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x428 : decode_any W_crc32_z_x428 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x42c *)
Definition W_crc32_z_x42c : bv 32 := 18269875.
Lemma F_crc32_z_x42c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x42c)%Z)) : word) = Some W_crc32_z_x42c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x42c : decode_any W_crc32_z_x42c = Some (Op ALU_XOR 13 13 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x430 *)
Definition W_crc32_z_x430 : bv 32 := 29804211.
Lemma F_crc32_z_x430 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x430)%Z)) : word) = Some W_crc32_z_x430.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x430 : decode_any W_crc32_z_x430 = Some (Op ALU_XOR 13 13 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x434 *)
Definition W_crc32_z_x434 : bv 32 := 15124147.
Lemma F_crc32_z_x434 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x434)%Z)) : word) = Some W_crc32_z_x434.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x434 : decode_any W_crc32_z_x434 = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x438 *)
Definition W_crc32_z_x438 : bv 32 := 267843347.
Lemma F_crc32_z_x438 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x438)%Z)) : word) = Some W_crc32_z_x438.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x438 : decode_any W_crc32_z_x438 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x43c *)
Definition W_crc32_z_x43c : bv 32 := 2561811.
Lemma F_crc32_z_x43c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x43c)%Z)) : word) = Some W_crc32_z_x43c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x43c : decode_any W_crc32_z_x43c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x440 *)
Definition W_crc32_z_x440 : bv 32 := 15009587.
Lemma F_crc32_z_x440 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x440)%Z)) : word) = Some W_crc32_z_x440.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x440 : decode_any W_crc32_z_x440 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x444 *)
Definition W_crc32_z_x444 : bv 32 := 468739.
Lemma F_crc32_z_x444 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x444)%Z)) : word) = Some W_crc32_z_x444.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x444 : decode_any W_crc32_z_x444 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x448 *)
Definition W_crc32_z_x448 : bv 32 := 8836763.
Lemma F_crc32_z_x448 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x448)%Z)) : word) = Some W_crc32_z_x448.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x448 : decode_any W_crc32_z_x448 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x44c *)
Definition W_crc32_z_x44c : bv 32 := 14108339.
Lemma F_crc32_z_x44c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x44c)%Z)) : word) = Some W_crc32_z_x44c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x44c : decode_any W_crc32_z_x44c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x450 *)
Definition W_crc32_z_x450 : bv 32 := 267843347.
Lemma F_crc32_z_x450 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x450)%Z)) : word) = Some W_crc32_z_x450.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x450 : decode_any W_crc32_z_x450 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x454 *)
Definition W_crc32_z_x454 : bv 32 := 2561811.
Lemma F_crc32_z_x454 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x454)%Z)) : word) = Some W_crc32_z_x454.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x454 : decode_any W_crc32_z_x454 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x458 *)
Definition W_crc32_z_x458 : bv 32 := 15009587.
Lemma F_crc32_z_x458 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x458)%Z)) : word) = Some W_crc32_z_x458.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x458 : decode_any W_crc32_z_x458 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x45c *)
Definition W_crc32_z_x45c : bv 32 := 468739.
Lemma F_crc32_z_x45c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x45c)%Z)) : word) = Some W_crc32_z_x45c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x45c : decode_any W_crc32_z_x45c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x460 *)
Definition W_crc32_z_x460 : bv 32 := 8836763.
Lemma F_crc32_z_x460 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x460)%Z)) : word) = Some W_crc32_z_x460.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x460 : decode_any W_crc32_z_x460 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x464 *)
Definition W_crc32_z_x464 : bv 32 := 14108339.
Lemma F_crc32_z_x464 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x464)%Z)) : word) = Some W_crc32_z_x464.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x464 : decode_any W_crc32_z_x464 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x468 *)
Definition W_crc32_z_x468 : bv 32 := 267843347.
Lemma F_crc32_z_x468 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x468)%Z)) : word) = Some W_crc32_z_x468.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x468 : decode_any W_crc32_z_x468 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x46c *)
Definition W_crc32_z_x46c : bv 32 := 2561811.
Lemma F_crc32_z_x46c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x46c)%Z)) : word) = Some W_crc32_z_x46c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x46c : decode_any W_crc32_z_x46c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x470 *)
Definition W_crc32_z_x470 : bv 32 := 15009587.
Lemma F_crc32_z_x470 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x470)%Z)) : word) = Some W_crc32_z_x470.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x470 : decode_any W_crc32_z_x470 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x474 *)
Definition W_crc32_z_x474 : bv 32 := 468739.
Lemma F_crc32_z_x474 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x474)%Z)) : word) = Some W_crc32_z_x474.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x474 : decode_any W_crc32_z_x474 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x478 *)
Definition W_crc32_z_x478 : bv 32 := 8836763.
Lemma F_crc32_z_x478 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x478)%Z)) : word) = Some W_crc32_z_x478.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x478 : decode_any W_crc32_z_x478 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x47c *)
Definition W_crc32_z_x47c : bv 32 := 14108339.
Lemma F_crc32_z_x47c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x47c)%Z)) : word) = Some W_crc32_z_x47c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x47c : decode_any W_crc32_z_x47c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x480 *)
Definition W_crc32_z_x480 : bv 32 := 267843347.
Lemma F_crc32_z_x480 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x480)%Z)) : word) = Some W_crc32_z_x480.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x480 : decode_any W_crc32_z_x480 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x484 *)
Definition W_crc32_z_x484 : bv 32 := 2561811.
Lemma F_crc32_z_x484 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x484)%Z)) : word) = Some W_crc32_z_x484.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x484 : decode_any W_crc32_z_x484 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x488 *)
Definition W_crc32_z_x488 : bv 32 := 15009587.
Lemma F_crc32_z_x488 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x488)%Z)) : word) = Some W_crc32_z_x488.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x488 : decode_any W_crc32_z_x488 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x48c *)
Definition W_crc32_z_x48c : bv 32 := 468739.
Lemma F_crc32_z_x48c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x48c)%Z)) : word) = Some W_crc32_z_x48c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x48c : decode_any W_crc32_z_x48c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x490 *)
Definition W_crc32_z_x490 : bv 32 := 8836763.
Lemma F_crc32_z_x490 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x490)%Z)) : word) = Some W_crc32_z_x490.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x490 : decode_any W_crc32_z_x490 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x494 *)
Definition W_crc32_z_x494 : bv 32 := 17221299.
Lemma F_crc32_z_x494 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x494)%Z)) : word) = Some W_crc32_z_x494.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x494 : decode_any W_crc32_z_x494 = Some (Op ALU_XOR 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x498 *)
Definition W_crc32_z_x498 : bv 32 := 30852787.
Lemma F_crc32_z_x498 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x498)%Z)) : word) = Some W_crc32_z_x498.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x498 : decode_any W_crc32_z_x498 = Some (Op ALU_XOR 13 13 29, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x49c *)
Definition W_crc32_z_x49c : bv 32 := 15124147.
Lemma F_crc32_z_x49c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x49c)%Z)) : word) = Some W_crc32_z_x49c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x49c : decode_any W_crc32_z_x49c = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4a0 *)
Definition W_crc32_z_x4a0 : bv 32 := 267843347.
Lemma F_crc32_z_x4a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4a0)%Z)) : word) = Some W_crc32_z_x4a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a0 : decode_any W_crc32_z_x4a0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4a4 *)
Definition W_crc32_z_x4a4 : bv 32 := 2561811.
Lemma F_crc32_z_x4a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4a4)%Z)) : word) = Some W_crc32_z_x4a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a4 : decode_any W_crc32_z_x4a4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4a8 *)
Definition W_crc32_z_x4a8 : bv 32 := 15009587.
Lemma F_crc32_z_x4a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4a8)%Z)) : word) = Some W_crc32_z_x4a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a8 : decode_any W_crc32_z_x4a8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4ac *)
Definition W_crc32_z_x4ac : bv 32 := 468739.
Lemma F_crc32_z_x4ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4ac)%Z)) : word) = Some W_crc32_z_x4ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4ac : decode_any W_crc32_z_x4ac = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4b0 *)
Definition W_crc32_z_x4b0 : bv 32 := 8836763.
Lemma F_crc32_z_x4b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4b0)%Z)) : word) = Some W_crc32_z_x4b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b0 : decode_any W_crc32_z_x4b0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4b4 *)
Definition W_crc32_z_x4b4 : bv 32 := 14108339.
Lemma F_crc32_z_x4b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4b4)%Z)) : word) = Some W_crc32_z_x4b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b4 : decode_any W_crc32_z_x4b4 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4b8 *)
Definition W_crc32_z_x4b8 : bv 32 := 267843347.
Lemma F_crc32_z_x4b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4b8)%Z)) : word) = Some W_crc32_z_x4b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b8 : decode_any W_crc32_z_x4b8 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4bc *)
Definition W_crc32_z_x4bc : bv 32 := 2561811.
Lemma F_crc32_z_x4bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4bc)%Z)) : word) = Some W_crc32_z_x4bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4bc : decode_any W_crc32_z_x4bc = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4c0 *)
Definition W_crc32_z_x4c0 : bv 32 := 15009587.
Lemma F_crc32_z_x4c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4c0)%Z)) : word) = Some W_crc32_z_x4c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c0 : decode_any W_crc32_z_x4c0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4c4 *)
Definition W_crc32_z_x4c4 : bv 32 := 468739.
Lemma F_crc32_z_x4c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4c4)%Z)) : word) = Some W_crc32_z_x4c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c4 : decode_any W_crc32_z_x4c4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4c8 *)
Definition W_crc32_z_x4c8 : bv 32 := 8836763.
Lemma F_crc32_z_x4c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4c8)%Z)) : word) = Some W_crc32_z_x4c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c8 : decode_any W_crc32_z_x4c8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4cc *)
Definition W_crc32_z_x4cc : bv 32 := 14108339.
Lemma F_crc32_z_x4cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4cc)%Z)) : word) = Some W_crc32_z_x4cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4cc : decode_any W_crc32_z_x4cc = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4d0 *)
Definition W_crc32_z_x4d0 : bv 32 := 267843347.
Lemma F_crc32_z_x4d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4d0)%Z)) : word) = Some W_crc32_z_x4d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d0 : decode_any W_crc32_z_x4d0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4d4 *)
Definition W_crc32_z_x4d4 : bv 32 := 2561811.
Lemma F_crc32_z_x4d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4d4)%Z)) : word) = Some W_crc32_z_x4d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d4 : decode_any W_crc32_z_x4d4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4d8 *)
Definition W_crc32_z_x4d8 : bv 32 := 15009587.
Lemma F_crc32_z_x4d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4d8)%Z)) : word) = Some W_crc32_z_x4d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d8 : decode_any W_crc32_z_x4d8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4dc *)
Definition W_crc32_z_x4dc : bv 32 := 468739.
Lemma F_crc32_z_x4dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4dc)%Z)) : word) = Some W_crc32_z_x4dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4dc : decode_any W_crc32_z_x4dc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4e0 *)
Definition W_crc32_z_x4e0 : bv 32 := 17147907.
Lemma F_crc32_z_x4e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4e0)%Z)) : word) = Some W_crc32_z_x4e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e0 : decode_any W_crc32_z_x4e0 = Some (Load SZ4 true 16 11 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4e4 *)
Definition W_crc32_z_x4e4 : bv 32 := 8836763.
Lemma F_crc32_z_x4e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4e4)%Z)) : word) = Some W_crc32_z_x4e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e4 : decode_any W_crc32_z_x4e4 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4e8 *)
Definition W_crc32_z_x4e8 : bv 32 := 14108339.
Lemma F_crc32_z_x4e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4e8)%Z)) : word) = Some W_crc32_z_x4e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e8 : decode_any W_crc32_z_x4e8 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4ec *)
Definition W_crc32_z_x4ec : bv 32 := 267843347.
Lemma F_crc32_z_x4ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4ec)%Z)) : word) = Some W_crc32_z_x4ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4ec : decode_any W_crc32_z_x4ec = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4f0 *)
Definition W_crc32_z_x4f0 : bv 32 := 2561811.
Lemma F_crc32_z_x4f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4f0)%Z)) : word) = Some W_crc32_z_x4f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f0 : decode_any W_crc32_z_x4f0 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4f4 *)
Definition W_crc32_z_x4f4 : bv 32 := 15009587.
Lemma F_crc32_z_x4f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4f4)%Z)) : word) = Some W_crc32_z_x4f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f4 : decode_any W_crc32_z_x4f4 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4f8 *)
Definition W_crc32_z_x4f8 : bv 32 := 468739.
Lemma F_crc32_z_x4f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4f8)%Z)) : word) = Some W_crc32_z_x4f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f8 : decode_any W_crc32_z_x4f8 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x4fc *)
Definition W_crc32_z_x4fc : bv 32 := 8836763.
Lemma F_crc32_z_x4fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x4fc)%Z)) : word) = Some W_crc32_z_x4fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4fc : decode_any W_crc32_z_x4fc = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x500 *)
Definition W_crc32_z_x500 : bv 32 := 16172723.
Lemma F_crc32_z_x500 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x500)%Z)) : word) = Some W_crc32_z_x500.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x500 : decode_any W_crc32_z_x500 = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x504 *)
Definition W_crc32_z_x504 : bv 32 := 17221299.
Lemma F_crc32_z_x504 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x504)%Z)) : word) = Some W_crc32_z_x504.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x504 : decode_any W_crc32_z_x504 = Some (Op ALU_XOR 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x508 *)
Definition W_crc32_z_x508 : bv 32 := 15124147.
Lemma F_crc32_z_x508 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x508)%Z)) : word) = Some W_crc32_z_x508.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x508 : decode_any W_crc32_z_x508 = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x50c *)
Definition W_crc32_z_x50c : bv 32 := 267843347.
Lemma F_crc32_z_x50c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x50c)%Z)) : word) = Some W_crc32_z_x50c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x50c : decode_any W_crc32_z_x50c = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x510 *)
Definition W_crc32_z_x510 : bv 32 := 2561811.
Lemma F_crc32_z_x510 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x510)%Z)) : word) = Some W_crc32_z_x510.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x510 : decode_any W_crc32_z_x510 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x514 *)
Definition W_crc32_z_x514 : bv 32 := 15009587.
Lemma F_crc32_z_x514 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x514)%Z)) : word) = Some W_crc32_z_x514.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x514 : decode_any W_crc32_z_x514 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x518 *)
Definition W_crc32_z_x518 : bv 32 := 468739.
Lemma F_crc32_z_x518 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x518)%Z)) : word) = Some W_crc32_z_x518.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x518 : decode_any W_crc32_z_x518 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x51c *)
Definition W_crc32_z_x51c : bv 32 := 8836763.
Lemma F_crc32_z_x51c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x51c)%Z)) : word) = Some W_crc32_z_x51c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x51c : decode_any W_crc32_z_x51c = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x520 *)
Definition W_crc32_z_x520 : bv 32 := 14108339.
Lemma F_crc32_z_x520 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x520)%Z)) : word) = Some W_crc32_z_x520.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x520 : decode_any W_crc32_z_x520 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x524 *)
Definition W_crc32_z_x524 : bv 32 := 267843347.
Lemma F_crc32_z_x524 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x524)%Z)) : word) = Some W_crc32_z_x524.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x524 : decode_any W_crc32_z_x524 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x528 *)
Definition W_crc32_z_x528 : bv 32 := 2561811.
Lemma F_crc32_z_x528 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x528)%Z)) : word) = Some W_crc32_z_x528.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x528 : decode_any W_crc32_z_x528 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x52c *)
Definition W_crc32_z_x52c : bv 32 := 15009587.
Lemma F_crc32_z_x52c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x52c)%Z)) : word) = Some W_crc32_z_x52c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x52c : decode_any W_crc32_z_x52c = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x530 *)
Definition W_crc32_z_x530 : bv 32 := 468739.
Lemma F_crc32_z_x530 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x530)%Z)) : word) = Some W_crc32_z_x530.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x530 : decode_any W_crc32_z_x530 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x534 *)
Definition W_crc32_z_x534 : bv 32 := 8836763.
Lemma F_crc32_z_x534 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x534)%Z)) : word) = Some W_crc32_z_x534.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x534 : decode_any W_crc32_z_x534 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x538 *)
Definition W_crc32_z_x538 : bv 32 := 14108339.
Lemma F_crc32_z_x538 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x538)%Z)) : word) = Some W_crc32_z_x538.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x538 : decode_any W_crc32_z_x538 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x53c *)
Definition W_crc32_z_x53c : bv 32 := 267843347.
Lemma F_crc32_z_x53c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x53c)%Z)) : word) = Some W_crc32_z_x53c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x53c : decode_any W_crc32_z_x53c = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x540 *)
Definition W_crc32_z_x540 : bv 32 := 2561811.
Lemma F_crc32_z_x540 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x540)%Z)) : word) = Some W_crc32_z_x540.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x540 : decode_any W_crc32_z_x540 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x544 *)
Definition W_crc32_z_x544 : bv 32 := 15009587.
Lemma F_crc32_z_x544 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x544)%Z)) : word) = Some W_crc32_z_x544.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x544 : decode_any W_crc32_z_x544 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x548 *)
Definition W_crc32_z_x548 : bv 32 := 468739.
Lemma F_crc32_z_x548 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x548)%Z)) : word) = Some W_crc32_z_x548.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x548 : decode_any W_crc32_z_x548 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x54c *)
Definition W_crc32_z_x54c : bv 32 := 4273997715.
Lemma F_crc32_z_x54c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x54c)%Z)) : word) = Some W_crc32_z_x54c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x54c : decode_any W_crc32_z_x54c = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x550 *)
Definition W_crc32_z_x550 : bv 32 := 8836763.
Lemma F_crc32_z_x550 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x550)%Z)) : word) = Some W_crc32_z_x550.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x550 : decode_any W_crc32_z_x550 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x554 *)
Definition W_crc32_z_x554 : bv 32 := 14108339.
Lemma F_crc32_z_x554 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x554)%Z)) : word) = Some W_crc32_z_x554.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x554 : decode_any W_crc32_z_x554 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x558 *)
Definition W_crc32_z_x558 : bv 32 := 267843347.
Lemma F_crc32_z_x558 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x558)%Z)) : word) = Some W_crc32_z_x558.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x558 : decode_any W_crc32_z_x558 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x55c *)
Definition W_crc32_z_x55c : bv 32 := 2561811.
Lemma F_crc32_z_x55c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x55c)%Z)) : word) = Some W_crc32_z_x55c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x55c : decode_any W_crc32_z_x55c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x560 *)
Definition W_crc32_z_x560 : bv 32 := 15009587.
Lemma F_crc32_z_x560 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x560)%Z)) : word) = Some W_crc32_z_x560.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x560 : decode_any W_crc32_z_x560 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x564 *)
Definition W_crc32_z_x564 : bv 32 := 485123.
Lemma F_crc32_z_x564 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x564)%Z)) : word) = Some W_crc32_z_x564.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x564 : decode_any W_crc32_z_x564 = Some (Load SZ4 false 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x568 *)
Definition W_crc32_z_x568 : bv 32 := 79875.
Lemma F_crc32_z_x568 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x568)%Z)) : word) = Some W_crc32_z_x568.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x568 : decode_any W_crc32_z_x568 = Some (Load SZ8 true 16 2 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x56c *)
Definition W_crc32_z_x56c : bv 32 := 49809331.
Lemma F_crc32_z_x56c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x56c)%Z)) : word) = Some W_crc32_z_x56c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x56c : decode_any W_crc32_z_x56c = Some (Mul M_MUL 15 16 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x570 *)
Definition W_crc32_z_x570 : bv 32 := 13076019.
Lemma F_crc32_z_x570 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x570)%Z)) : word) = Some W_crc32_z_x570.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x570 : decode_any W_crc32_z_x570 = Some (Op ALU_ADD 12 15 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x574 *)
Definition W_crc32_z_x574 : bv 32 := 8836763.
Lemma F_crc32_z_x574 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x574)%Z)) : word) = Some W_crc32_z_x574.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x574 : decode_any W_crc32_z_x574 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x578 *)
Definition W_crc32_z_x578 : bv 32 := 14108467.
Lemma F_crc32_z_x578 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x578)%Z)) : word) = Some W_crc32_z_x578.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x578 : decode_any W_crc32_z_x578 = Some (Op ALU_XOR 14 14 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x57c *)
Definition W_crc32_z_x57c : bv 32 := 21333395.
Lemma F_crc32_z_x57c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x57c)%Z)) : word) = Some W_crc32_z_x57c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x57c : decode_any W_crc32_z_x57c = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x580 *)
Definition W_crc32_z_x580 : bv 32 := 8390291.
Lemma F_crc32_z_x580 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x580)%Z)) : word) = Some W_crc32_z_x580.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x580 : decode_any W_crc32_z_x580 = Some (OpImm ALU_ADD 13 0 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x584 *)
Definition W_crc32_z_x584 : bv 32 := 349597283.
Lemma F_crc32_z_x584 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x584)%Z)) : word) = Some W_crc32_z_x584.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x584 : decode_any W_crc32_z_x584 = Some (Branch BC_LTU 12 13 348, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x588 *)
Definition W_crc32_z_x588 : bv 32 := 4293920403.
Lemma F_crc32_z_x588 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x588)%Z)) : word) = Some W_crc32_z_x588.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x588 : decode_any W_crc32_z_x588 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x58c *)
Definition W_crc32_z_x58c : bv 32 := 4292872083.
Lemma F_crc32_z_x58c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x58c)%Z)) : word) = Some W_crc32_z_x58c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x58c : decode_any W_crc32_z_x58c = Some (OpImm ALU_ADD 15 0 4094, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x590 *)
Definition W_crc32_z_x590 : bv 32 := 7342099.
Lemma F_crc32_z_x590 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x590)%Z)) : word) = Some W_crc32_z_x590.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x590 : decode_any W_crc32_z_x590 = Some (OpImm ALU_ADD 16 0 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x594 *)
Definition W_crc32_z_x594 : bv 32 := 517309027.
Lemma F_crc32_z_x594 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x594)%Z)) : word) = Some W_crc32_z_x594.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x594 : decode_any W_crc32_z_x594 = Some (Branch BC_EQ 11 13 484, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x598 *)
Definition W_crc32_z_x598 : bv 32 := 362643.
Lemma F_crc32_z_x598 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x598)%Z)) : word) = Some W_crc32_z_x598.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x598 : decode_any W_crc32_z_x598 = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x59c *)
Definition W_crc32_z_x59c : bv 32 := 1410451.
Lemma F_crc32_z_x59c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x59c)%Z)) : word) = Some W_crc32_z_x59c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x59c : decode_any W_crc32_z_x59c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5a0 *)
Definition W_crc32_z_x5a0 : bv 32 := 483757155.
Lemma F_crc32_z_x5a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5a0)%Z)) : word) = Some W_crc32_z_x5a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a0 : decode_any W_crc32_z_x5a0 = Some (Branch BC_EQ 11 13 472, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5a4 *)
Definition W_crc32_z_x5a4 : bv 32 := 1410451.
Lemma F_crc32_z_x5a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5a4)%Z)) : word) = Some W_crc32_z_x5a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a4 : decode_any W_crc32_z_x5a4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5a8 *)
Definition W_crc32_z_x5a8 : bv 32 := 483756131.
Lemma F_crc32_z_x5a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5a8)%Z)) : word) = Some W_crc32_z_x5a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a8 : decode_any W_crc32_z_x5a8 = Some (Branch BC_EQ 11 13 464, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5ac *)
Definition W_crc32_z_x5ac : bv 32 := 1410451.
Lemma F_crc32_z_x5ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5ac)%Z)) : word) = Some W_crc32_z_x5ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5ac : decode_any W_crc32_z_x5ac = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5b0 *)
Definition W_crc32_z_x5b0 : bv 32 := 483755107.
Lemma F_crc32_z_x5b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5b0)%Z)) : word) = Some W_crc32_z_x5b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b0 : decode_any W_crc32_z_x5b0 = Some (Branch BC_EQ 11 13 456, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5b4 *)
Definition W_crc32_z_x5b4 : bv 32 := 1410451.
Lemma F_crc32_z_x5b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5b4)%Z)) : word) = Some W_crc32_z_x5b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b4 : decode_any W_crc32_z_x5b4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5b8 *)
Definition W_crc32_z_x5b8 : bv 32 := 483754083.
Lemma F_crc32_z_x5b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5b8)%Z)) : word) = Some W_crc32_z_x5b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b8 : decode_any W_crc32_z_x5b8 = Some (Branch BC_EQ 11 13 448, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5bc *)
Definition W_crc32_z_x5bc : bv 32 := 1410451.
Lemma F_crc32_z_x5bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5bc)%Z)) : word) = Some W_crc32_z_x5bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5bc : decode_any W_crc32_z_x5bc = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5c0 *)
Definition W_crc32_z_x5c0 : bv 32 := 450202723.
Lemma F_crc32_z_x5c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5c0)%Z)) : word) = Some W_crc32_z_x5c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c0 : decode_any W_crc32_z_x5c0 = Some (Branch BC_EQ 11 13 440, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5c4 *)
Definition W_crc32_z_x5c4 : bv 32 := 452299363.
Lemma F_crc32_z_x5c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5c4)%Z)) : word) = Some W_crc32_z_x5c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c4 : decode_any W_crc32_z_x5c4 = Some (Branch BC_EQ 11 15 436, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5c8 *)
Definition W_crc32_z_x5c8 : bv 32 := 2459027.
Lemma F_crc32_z_x5c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5c8)%Z)) : word) = Some W_crc32_z_x5c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c8 : decode_any W_crc32_z_x5c8 = Some (OpImm ALU_ADD 11 11 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5cc *)
Definition W_crc32_z_x5cc : bv 32 := 450201187.
Lemma F_crc32_z_x5cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5cc)%Z)) : word) = Some W_crc32_z_x5cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5cc : decode_any W_crc32_z_x5cc = Some (Branch BC_EQ 11 13 428, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5d0 *)
Definition W_crc32_z_x5d0 : bv 32 := 4288004739.
Lemma F_crc32_z_x5d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5d0)%Z)) : word) = Some W_crc32_z_x5d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d0 : decode_any W_crc32_z_x5d0 = Some (Load SZ1 false 5 11 4089, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5d4 *)
Definition W_crc32_z_x5d4 : bv 32 := 4289053443.
Lemma F_crc32_z_x5d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5d4)%Z)) : word) = Some W_crc32_z_x5d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d4 : decode_any W_crc32_z_x5d4 = Some (Load SZ1 false 6 11 4090, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5d8 *)
Definition W_crc32_z_x5d8 : bv 32 := 4290102147.
Lemma F_crc32_z_x5d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5d8)%Z)) : word) = Some W_crc32_z_x5d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d8 : decode_any W_crc32_z_x5d8 = Some (Load SZ1 false 7 11 4091, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5dc *)
Definition W_crc32_z_x5dc : bv 32 := 4291153411.
Lemma F_crc32_z_x5dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5dc)%Z)) : word) = Some W_crc32_z_x5dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5dc : decode_any W_crc32_z_x5dc = Some (Load SZ1 false 28 11 4092, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5e0 *)
Definition W_crc32_z_x5e0 : bv 32 := 14860979.
Lemma F_crc32_z_x5e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5e0)%Z)) : word) = Some W_crc32_z_x5e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e0 : decode_any W_crc32_z_x5e0 = Some (Op ALU_XOR 5 5 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5e4 *)
Definition W_crc32_z_x5e4 : bv 32 := 267580051.
Lemma F_crc32_z_x5e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5e4)%Z)) : word) = Some W_crc32_z_x5e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e4 : decode_any W_crc32_z_x5e4 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5e8 *)
Definition W_crc32_z_x5e8 : bv 32 := 2265747.
Lemma F_crc32_z_x5e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5e8)%Z)) : word) = Some W_crc32_z_x5e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e8 : decode_any W_crc32_z_x5e8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5ec *)
Definition W_crc32_z_x5ec : bv 32 := 5571251.
Lemma F_crc32_z_x5ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5ec)%Z)) : word) = Some W_crc32_z_x5ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5ec : decode_any W_crc32_z_x5ec = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5f0 *)
Definition W_crc32_z_x5f0 : bv 32 := 189059.
Lemma F_crc32_z_x5f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5f0)%Z)) : word) = Some W_crc32_z_x5f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f0 : decode_any W_crc32_z_x5f0 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5f4 *)
Definition W_crc32_z_x5f4 : bv 32 := 8869651.
Lemma F_crc32_z_x5f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5f4)%Z)) : word) = Some W_crc32_z_x5f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f4 : decode_any W_crc32_z_x5f4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5f8 *)
Definition W_crc32_z_x5f8 : bv 32 := 5719859.
Lemma F_crc32_z_x5f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5f8)%Z)) : word) = Some W_crc32_z_x5f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f8 : decode_any W_crc32_z_x5f8 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x5fc *)
Definition W_crc32_z_x5fc : bv 32 := 14893747.
Lemma F_crc32_z_x5fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x5fc)%Z)) : word) = Some W_crc32_z_x5fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5fc : decode_any W_crc32_z_x5fc = Some (Op ALU_XOR 5 6 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x600 *)
Definition W_crc32_z_x600 : bv 32 := 267580051.
Lemma F_crc32_z_x600 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x600)%Z)) : word) = Some W_crc32_z_x600.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x600 : decode_any W_crc32_z_x600 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x604 *)
Definition W_crc32_z_x604 : bv 32 := 2265747.
Lemma F_crc32_z_x604 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x604)%Z)) : word) = Some W_crc32_z_x604.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x604 : decode_any W_crc32_z_x604 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x608 *)
Definition W_crc32_z_x608 : bv 32 := 5571251.
Lemma F_crc32_z_x608 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x608)%Z)) : word) = Some W_crc32_z_x608.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x608 : decode_any W_crc32_z_x608 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x60c *)
Definition W_crc32_z_x60c : bv 32 := 189059.
Lemma F_crc32_z_x60c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x60c)%Z)) : word) = Some W_crc32_z_x60c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x60c : decode_any W_crc32_z_x60c = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x610 *)
Definition W_crc32_z_x610 : bv 32 := 8869651.
Lemma F_crc32_z_x610 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x610)%Z)) : word) = Some W_crc32_z_x610.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x610 : decode_any W_crc32_z_x610 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x614 *)
Definition W_crc32_z_x614 : bv 32 := 5719859.
Lemma F_crc32_z_x614 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x614)%Z)) : word) = Some W_crc32_z_x614.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x614 : decode_any W_crc32_z_x614 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x618 *)
Definition W_crc32_z_x618 : bv 32 := 14926515.
Lemma F_crc32_z_x618 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x618)%Z)) : word) = Some W_crc32_z_x618.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x618 : decode_any W_crc32_z_x618 = Some (Op ALU_XOR 5 7 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x61c *)
Definition W_crc32_z_x61c : bv 32 := 267580051.
Lemma F_crc32_z_x61c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x61c)%Z)) : word) = Some W_crc32_z_x61c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x61c : decode_any W_crc32_z_x61c = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x620 *)
Definition W_crc32_z_x620 : bv 32 := 2265747.
Lemma F_crc32_z_x620 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x620)%Z)) : word) = Some W_crc32_z_x620.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x620 : decode_any W_crc32_z_x620 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x624 *)
Definition W_crc32_z_x624 : bv 32 := 5571251.
Lemma F_crc32_z_x624 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x624)%Z)) : word) = Some W_crc32_z_x624.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x624 : decode_any W_crc32_z_x624 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x628 *)
Definition W_crc32_z_x628 : bv 32 := 189059.
Lemma F_crc32_z_x628 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x628)%Z)) : word) = Some W_crc32_z_x628.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x628 : decode_any W_crc32_z_x628 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x62c *)
Definition W_crc32_z_x62c : bv 32 := 8869651.
Lemma F_crc32_z_x62c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x62c)%Z)) : word) = Some W_crc32_z_x62c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x62c : decode_any W_crc32_z_x62c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x630 *)
Definition W_crc32_z_x630 : bv 32 := 5719859.
Lemma F_crc32_z_x630 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x630)%Z)) : word) = Some W_crc32_z_x630.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x630 : decode_any W_crc32_z_x630 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x634 *)
Definition W_crc32_z_x634 : bv 32 := 15614643.
Lemma F_crc32_z_x634 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x634)%Z)) : word) = Some W_crc32_z_x634.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x634 : decode_any W_crc32_z_x634 = Some (Op ALU_XOR 5 28 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x638 *)
Definition W_crc32_z_x638 : bv 32 := 267580051.
Lemma F_crc32_z_x638 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x638)%Z)) : word) = Some W_crc32_z_x638.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x638 : decode_any W_crc32_z_x638 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x63c *)
Definition W_crc32_z_x63c : bv 32 := 2265747.
Lemma F_crc32_z_x63c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x63c)%Z)) : word) = Some W_crc32_z_x63c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x63c : decode_any W_crc32_z_x63c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x640 *)
Definition W_crc32_z_x640 : bv 32 := 5571251.
Lemma F_crc32_z_x640 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x640)%Z)) : word) = Some W_crc32_z_x640.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x640 : decode_any W_crc32_z_x640 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x644 *)
Definition W_crc32_z_x644 : bv 32 := 189059.
Lemma F_crc32_z_x644 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x644)%Z)) : word) = Some W_crc32_z_x644.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x644 : decode_any W_crc32_z_x644 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x648 *)
Definition W_crc32_z_x648 : bv 32 := 8869651.
Lemma F_crc32_z_x648 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x648)%Z)) : word) = Some W_crc32_z_x648.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x648 : decode_any W_crc32_z_x648 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x64c *)
Definition W_crc32_z_x64c : bv 32 := 5719859.
Lemma F_crc32_z_x64c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x64c)%Z)) : word) = Some W_crc32_z_x64c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x64c : decode_any W_crc32_z_x64c = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x650 *)
Definition W_crc32_z_x650 : bv 32 := 4292199043.
Lemma F_crc32_z_x650 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x650)%Z)) : word) = Some W_crc32_z_x650.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x650 : decode_any W_crc32_z_x650 = Some (Load SZ1 false 5 11 4093, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x654 *)
Definition W_crc32_z_x654 : bv 32 := 4293247747.
Lemma F_crc32_z_x654 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x654)%Z)) : word) = Some W_crc32_z_x654.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x654 : decode_any W_crc32_z_x654 = Some (Load SZ1 false 6 11 4094, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x658 *)
Definition W_crc32_z_x658 : bv 32 := 4294296451.
Lemma F_crc32_z_x658 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x658)%Z)) : word) = Some W_crc32_z_x658.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x658 : decode_any W_crc32_z_x658 = Some (Load SZ1 false 7 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x65c *)
Definition W_crc32_z_x65c : bv 32 := 380419.
Lemma F_crc32_z_x65c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x65c)%Z)) : word) = Some W_crc32_z_x65c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x65c : decode_any W_crc32_z_x65c = Some (Load SZ1 false 28 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x660 *)
Definition W_crc32_z_x660 : bv 32 := 14860979.
Lemma F_crc32_z_x660 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x660)%Z)) : word) = Some W_crc32_z_x660.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x660 : decode_any W_crc32_z_x660 = Some (Op ALU_XOR 5 5 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x664 *)
Definition W_crc32_z_x664 : bv 32 := 267580051.
Lemma F_crc32_z_x664 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x664)%Z)) : word) = Some W_crc32_z_x664.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x664 : decode_any W_crc32_z_x664 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x668 *)
Definition W_crc32_z_x668 : bv 32 := 2265747.
Lemma F_crc32_z_x668 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x668)%Z)) : word) = Some W_crc32_z_x668.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x668 : decode_any W_crc32_z_x668 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x66c *)
Definition W_crc32_z_x66c : bv 32 := 5571251.
Lemma F_crc32_z_x66c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x66c)%Z)) : word) = Some W_crc32_z_x66c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x66c : decode_any W_crc32_z_x66c = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x670 *)
Definition W_crc32_z_x670 : bv 32 := 189059.
Lemma F_crc32_z_x670 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x670)%Z)) : word) = Some W_crc32_z_x670.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x670 : decode_any W_crc32_z_x670 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x674 *)
Definition W_crc32_z_x674 : bv 32 := 8869651.
Lemma F_crc32_z_x674 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x674)%Z)) : word) = Some W_crc32_z_x674.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x674 : decode_any W_crc32_z_x674 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x678 *)
Definition W_crc32_z_x678 : bv 32 := 5719859.
Lemma F_crc32_z_x678 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x678)%Z)) : word) = Some W_crc32_z_x678.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x678 : decode_any W_crc32_z_x678 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x67c *)
Definition W_crc32_z_x67c : bv 32 := 14893747.
Lemma F_crc32_z_x67c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x67c)%Z)) : word) = Some W_crc32_z_x67c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x67c : decode_any W_crc32_z_x67c = Some (Op ALU_XOR 5 6 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x680 *)
Definition W_crc32_z_x680 : bv 32 := 267580051.
Lemma F_crc32_z_x680 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x680)%Z)) : word) = Some W_crc32_z_x680.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x680 : decode_any W_crc32_z_x680 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x684 *)
Definition W_crc32_z_x684 : bv 32 := 2265747.
Lemma F_crc32_z_x684 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x684)%Z)) : word) = Some W_crc32_z_x684.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x684 : decode_any W_crc32_z_x684 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x688 *)
Definition W_crc32_z_x688 : bv 32 := 5571251.
Lemma F_crc32_z_x688 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x688)%Z)) : word) = Some W_crc32_z_x688.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x688 : decode_any W_crc32_z_x688 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x68c *)
Definition W_crc32_z_x68c : bv 32 := 189059.
Lemma F_crc32_z_x68c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x68c)%Z)) : word) = Some W_crc32_z_x68c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x68c : decode_any W_crc32_z_x68c = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x690 *)
Definition W_crc32_z_x690 : bv 32 := 8869651.
Lemma F_crc32_z_x690 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x690)%Z)) : word) = Some W_crc32_z_x690.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x690 : decode_any W_crc32_z_x690 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x694 *)
Definition W_crc32_z_x694 : bv 32 := 5719859.
Lemma F_crc32_z_x694 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x694)%Z)) : word) = Some W_crc32_z_x694.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x694 : decode_any W_crc32_z_x694 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x698 *)
Definition W_crc32_z_x698 : bv 32 := 14926515.
Lemma F_crc32_z_x698 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x698)%Z)) : word) = Some W_crc32_z_x698.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x698 : decode_any W_crc32_z_x698 = Some (Op ALU_XOR 5 7 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x69c *)
Definition W_crc32_z_x69c : bv 32 := 267580051.
Lemma F_crc32_z_x69c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x69c)%Z)) : word) = Some W_crc32_z_x69c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x69c : decode_any W_crc32_z_x69c = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6a0 *)
Definition W_crc32_z_x6a0 : bv 32 := 2265747.
Lemma F_crc32_z_x6a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6a0)%Z)) : word) = Some W_crc32_z_x6a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a0 : decode_any W_crc32_z_x6a0 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6a4 *)
Definition W_crc32_z_x6a4 : bv 32 := 5571251.
Lemma F_crc32_z_x6a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6a4)%Z)) : word) = Some W_crc32_z_x6a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a4 : decode_any W_crc32_z_x6a4 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6a8 *)
Definition W_crc32_z_x6a8 : bv 32 := 189059.
Lemma F_crc32_z_x6a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6a8)%Z)) : word) = Some W_crc32_z_x6a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a8 : decode_any W_crc32_z_x6a8 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6ac *)
Definition W_crc32_z_x6ac : bv 32 := 8869651.
Lemma F_crc32_z_x6ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6ac)%Z)) : word) = Some W_crc32_z_x6ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6ac : decode_any W_crc32_z_x6ac = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6b0 *)
Definition W_crc32_z_x6b0 : bv 32 := 5719859.
Lemma F_crc32_z_x6b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6b0)%Z)) : word) = Some W_crc32_z_x6b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b0 : decode_any W_crc32_z_x6b0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6b4 *)
Definition W_crc32_z_x6b4 : bv 32 := 15614643.
Lemma F_crc32_z_x6b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6b4)%Z)) : word) = Some W_crc32_z_x6b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b4 : decode_any W_crc32_z_x6b4 = Some (Op ALU_XOR 5 28 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6b8 *)
Definition W_crc32_z_x6b8 : bv 32 := 267580051.
Lemma F_crc32_z_x6b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6b8)%Z)) : word) = Some W_crc32_z_x6b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b8 : decode_any W_crc32_z_x6b8 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6bc *)
Definition W_crc32_z_x6bc : bv 32 := 2265747.
Lemma F_crc32_z_x6bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6bc)%Z)) : word) = Some W_crc32_z_x6bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6bc : decode_any W_crc32_z_x6bc = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6c0 *)
Definition W_crc32_z_x6c0 : bv 32 := 5571251.
Lemma F_crc32_z_x6c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6c0)%Z)) : word) = Some W_crc32_z_x6c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c0 : decode_any W_crc32_z_x6c0 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6c4 *)
Definition W_crc32_z_x6c4 : bv 32 := 189059.
Lemma F_crc32_z_x6c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6c4)%Z)) : word) = Some W_crc32_z_x6c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c4 : decode_any W_crc32_z_x6c4 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6c8 *)
Definition W_crc32_z_x6c8 : bv 32 := 4286973459.
Lemma F_crc32_z_x6c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6c8)%Z)) : word) = Some W_crc32_z_x6c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c8 : decode_any W_crc32_z_x6c8 = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6cc *)
Definition W_crc32_z_x6cc : bv 32 := 8869651.
Lemma F_crc32_z_x6cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6cc)%Z)) : word) = Some W_crc32_z_x6cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6cc : decode_any W_crc32_z_x6cc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6d0 *)
Definition W_crc32_z_x6d0 : bv 32 := 5719859.
Lemma F_crc32_z_x6d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6d0)%Z)) : word) = Some W_crc32_z_x6d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d0 : decode_any W_crc32_z_x6d0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6d4 *)
Definition W_crc32_z_x6d4 : bv 32 := 1410451.
Lemma F_crc32_z_x6d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6d4)%Z)) : word) = Some W_crc32_z_x6d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d4 : decode_any W_crc32_z_x6d4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6d8 *)
Definition W_crc32_z_x6d8 : bv 32 := 3939004131.
Lemma F_crc32_z_x6d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6d8)%Z)) : word) = Some W_crc32_z_x6d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d8 : decode_any W_crc32_z_x6d8 = Some (Branch BC_LTU 16 12 7868, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6dc *)
Definition W_crc32_z_x6dc : bv 32 := 8947091.
Lemma F_crc32_z_x6dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6dc)%Z)) : word) = Some W_crc32_z_x6dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6dc : decode_any W_crc32_z_x6dc = Some (OpImm ALU_ADD 11 17 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6e0 *)
Definition W_crc32_z_x6e0 : bv 32 := 67504227.
Lemma F_crc32_z_x6e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6e0)%Z)) : word) = Some W_crc32_z_x6e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e0 : decode_any W_crc32_z_x6e0 = Some (Branch BC_EQ 12 0 80, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6e4 *)
Definition W_crc32_z_x6e4 : bv 32 := 4294297235.
Lemma F_crc32_z_x6e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6e4)%Z)) : word) = Some W_crc32_z_x6e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e4 : decode_any W_crc32_z_x6e4 = Some (OpImm ALU_XOR 13 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6e8 *)
Definition W_crc32_z_x6e8 : bv 32 := 4294313491.
Lemma F_crc32_z_x6e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6e8)%Z)) : word) = Some W_crc32_z_x6e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e8 : decode_any W_crc32_z_x6e8 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6ec *)
Definition W_crc32_z_x6ec : bv 32 := 13034595.
Lemma F_crc32_z_x6ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6ec)%Z)) : word) = Some W_crc32_z_x6ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6ec : decode_any W_crc32_z_x6ec = Some (Branch BC_LTU 13 12 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6f0 *)
Definition W_crc32_z_x6f0 : bv 32 := 394899.
Lemma F_crc32_z_x6f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6f0)%Z)) : word) = Some W_crc32_z_x6f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f0 : decode_any W_crc32_z_x6f0 = Some (OpImm ALU_ADD 13 12 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6f4 *)
Definition W_crc32_z_x6f4 : bv 32 := 11961907.
Lemma F_crc32_z_x6f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6f4)%Z)) : word) = Some W_crc32_z_x6f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f4 : decode_any W_crc32_z_x6f4 = Some (Op ALU_ADD 12 13 11, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6f8 *)
Definition W_crc32_z_x6f8 : bv 32 := 1443347.
Lemma F_crc32_z_x6f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6f8)%Z)) : word) = Some W_crc32_z_x6f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f8 : decode_any W_crc32_z_x6f8 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x6fc *)
Definition W_crc32_z_x6fc : bv 32 := 4293920403.
Lemma F_crc32_z_x6fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x6fc)%Z)) : word) = Some W_crc32_z_x6fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6fc : decode_any W_crc32_z_x6fc = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x700 *)
Definition W_crc32_z_x700 : bv 32 := 114658403.
Lemma F_crc32_z_x700 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x700)%Z)) : word) = Some W_crc32_z_x700.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x700 : decode_any W_crc32_z_x700 = Some (Branch BC_EQ 11 13 120, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x704 *)
Definition W_crc32_z_x704 : bv 32 := 378755.
Lemma F_crc32_z_x704 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x704)%Z)) : word) = Some W_crc32_z_x704.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x704 : decode_any W_crc32_z_x704 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x708 *)
Definition W_crc32_z_x708 : bv 32 := 15189939.
Lemma F_crc32_z_x708 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x708)%Z)) : word) = Some W_crc32_z_x708.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x708 : decode_any W_crc32_z_x708 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x70c *)
Definition W_crc32_z_x70c : bv 32 := 267909011.
Lemma F_crc32_z_x70c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x70c)%Z)) : word) = Some W_crc32_z_x70c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x70c : decode_any W_crc32_z_x70c = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x710 *)
Definition W_crc32_z_x710 : bv 32 := 2594707.
Lemma F_crc32_z_x710 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x710)%Z)) : word) = Some W_crc32_z_x710.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x710 : decode_any W_crc32_z_x710 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x714 *)
Definition W_crc32_z_x714 : bv 32 := 16058291.
Lemma F_crc32_z_x714 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x714)%Z)) : word) = Some W_crc32_z_x714.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x714 : decode_any W_crc32_z_x714 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x718 *)
Definition W_crc32_z_x718 : bv 32 := 518019.
Lemma F_crc32_z_x718 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x718)%Z)) : word) = Some W_crc32_z_x718.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x718 : decode_any W_crc32_z_x718 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x71c *)
Definition W_crc32_z_x71c : bv 32 := 1411091.
Lemma F_crc32_z_x71c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x71c)%Z)) : word) = Some W_crc32_z_x71c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x71c : decode_any W_crc32_z_x71c = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x720 *)
Definition W_crc32_z_x720 : bv 32 := 8869651.
Lemma F_crc32_z_x720 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x720)%Z)) : word) = Some W_crc32_z_x720.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x720 : decode_any W_crc32_z_x720 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x724 *)
Definition W_crc32_z_x724 : bv 32 := 16205619.
Lemma F_crc32_z_x724 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x724)%Z)) : word) = Some W_crc32_z_x724.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x724 : decode_any W_crc32_z_x724 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x728 *)
Definition W_crc32_z_x728 : bv 32 := 525715.
Lemma F_crc32_z_x728 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x728)%Z)) : word) = Some W_crc32_z_x728.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x728 : decode_any W_crc32_z_x728 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x72c *)
Definition W_crc32_z_x72c : bv 32 := 4240972515.
Lemma F_crc32_z_x72c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x72c)%Z)) : word) = Some W_crc32_z_x72c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x72c : decode_any W_crc32_z_x72c = Some (Branch BC_NE 16 12 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x730 *)
Definition W_crc32_z_x730 : bv 32 := 4293920019.
Lemma F_crc32_z_x730 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x730)%Z)) : word) = Some W_crc32_z_x730.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x730 : decode_any W_crc32_z_x730 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x734 *)
Definition W_crc32_z_x734 : bv 32 := 33903891.
Lemma F_crc32_z_x734 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x734)%Z)) : word) = Some W_crc32_z_x734.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x734 : decode_any W_crc32_z_x734 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x738 *)
Definition W_crc32_z_x738 : bv 32 := 10962227.
Lemma F_crc32_z_x738 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x738)%Z)) : word) = Some W_crc32_z_x738.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x738 : decode_any W_crc32_z_x738 = Some (Op ALU_XOR 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x73c *)
Definition W_crc32_z_x73c : bv 32 := 109129859.
Lemma F_crc32_z_x73c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x73c)%Z)) : word) = Some W_crc32_z_x73c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x73c : decode_any W_crc32_z_x73c = Some (Load SZ8 true 1 2 104, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x740 *)
Definition W_crc32_z_x740 : bv 32 := 100742147.
Lemma F_crc32_z_x740 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x740)%Z)) : word) = Some W_crc32_z_x740.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x740 : decode_any W_crc32_z_x740 = Some (Load SZ8 true 8 2 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x744 *)
Definition W_crc32_z_x744 : bv 32 := 92353667.
Lemma F_crc32_z_x744 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x744)%Z)) : word) = Some W_crc32_z_x744.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x744 : decode_any W_crc32_z_x744 = Some (Load SZ8 true 9 2 88, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x748 *)
Definition W_crc32_z_x748 : bv 32 := 83966211.
Lemma F_crc32_z_x748 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x748)%Z)) : word) = Some W_crc32_z_x748.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x748 : decode_any W_crc32_z_x748 = Some (Load SZ8 true 18 2 80, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x74c *)
Definition W_crc32_z_x74c : bv 32 := 75577731.
Lemma F_crc32_z_x74c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x74c)%Z)) : word) = Some W_crc32_z_x74c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x74c : decode_any W_crc32_z_x74c = Some (Load SZ8 true 19 2 72, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x750 *)
Definition W_crc32_z_x750 : bv 32 := 67189251.
Lemma F_crc32_z_x750 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x750)%Z)) : word) = Some W_crc32_z_x750.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x750 : decode_any W_crc32_z_x750 = Some (Load SZ8 true 20 2 64, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x754 *)
Definition W_crc32_z_x754 : bv 32 := 58800771.
Lemma F_crc32_z_x754 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x754)%Z)) : word) = Some W_crc32_z_x754.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x754 : decode_any W_crc32_z_x754 = Some (Load SZ8 true 21 2 56, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x758 *)
Definition W_crc32_z_x758 : bv 32 := 50412291.
Lemma F_crc32_z_x758 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x758)%Z)) : word) = Some W_crc32_z_x758.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x758 : decode_any W_crc32_z_x758 = Some (Load SZ8 true 22 2 48, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x75c *)
Definition W_crc32_z_x75c : bv 32 := 42023811.
Lemma F_crc32_z_x75c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x75c)%Z)) : word) = Some W_crc32_z_x75c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x75c : decode_any W_crc32_z_x75c = Some (Load SZ8 true 23 2 40, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x760 *)
Definition W_crc32_z_x760 : bv 32 := 33635331.
Lemma F_crc32_z_x760 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x760)%Z)) : word) = Some W_crc32_z_x760.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x760 : decode_any W_crc32_z_x760 = Some (Load SZ8 true 24 2 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x764 *)
Definition W_crc32_z_x764 : bv 32 := 25246851.
Lemma F_crc32_z_x764 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x764)%Z)) : word) = Some W_crc32_z_x764.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x764 : decode_any W_crc32_z_x764 = Some (Load SZ8 true 25 2 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x768 *)
Definition W_crc32_z_x768 : bv 32 := 16858371.
Lemma F_crc32_z_x768 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x768)%Z)) : word) = Some W_crc32_z_x768.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x768 : decode_any W_crc32_z_x768 = Some (Load SZ8 true 26 2 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x76c *)
Definition W_crc32_z_x76c : bv 32 := 8469891.
Lemma F_crc32_z_x76c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x76c)%Z)) : word) = Some W_crc32_z_x76c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x76c : decode_any W_crc32_z_x76c = Some (Load SZ8 true 27 2 8, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x770 *)
Definition W_crc32_z_x770 : bv 32 := 117506323.
Lemma F_crc32_z_x770 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x770)%Z)) : word) = Some W_crc32_z_x770.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x770 : decode_any W_crc32_z_x770 = Some (OpImm ALU_ADD 2 2 112, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x774 *)
Definition W_crc32_z_x774 : bv 32 := 32871.
Lemma F_crc32_z_x774 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x774)%Z)) : word) = Some W_crc32_z_x774.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x774 : decode_any W_crc32_z_x774 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_z+0x778 *)
Definition W_crc32_z_x778 : bv 32 := 3221229683.
Lemma F_crc32_z_x778 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_z + 0x778)%Z)) : word) = Some W_crc32_z_x778.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x778 : decode_any W_crc32_z_x778 = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* crc32+0x0 *)
Definition W_crc32_x0 : bv 32 := 33953299.
Lemma F_crc32_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32 + 0x0)%Z)) : word) = Some W_crc32_x0.
Proof. vm_refl. Qed.
Lemma D_crc32_x0 : decode_any W_crc32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32+0x4 *)
Definition W_crc32_x4 : bv 32 := 33969683.
Lemma F_crc32_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32 + 0x4)%Z)) : word) = Some W_crc32_x4.
Proof. vm_refl. Qed.
Lemma D_crc32_x4 : decode_any W_crc32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32+0x8 *)
Definition W_crc32_x8 : bv 32 := 2279600239.
Lemma F_crc32_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32 + 0x8)%Z)) : word) = Some W_crc32_x8.
Proof. vm_refl. Qed.
Lemma D_crc32_x8 : decode_any W_crc32_x8 = Some (Jal 0 2095228, 4%Z).
Proof. vm_refl. Qed.


(*                   (1.4): the 213 carried facts of compress / compress2 / compressBound / crc32_combine / _gen / _op are dropped (1.4 CHANGED those functions; the facts sat at wrong pcs:                        , then ducache_check 886 / 886). Below: code facts of crc32_combine_gen / crc32_combine_op / crc32_combine at the 1.4 ubsan image, N-prefixed (       's U0Fuzz_code14 carried by                       decodes copied word for word, the x2n_table auipc + addi pair rebuilt; every word read from the stripped 1.4 ELF) *)

(* crc32_combine_gen + 0x0 (1.4) *)
Definition NW_1d5b0 : bv 32 := 168117859.
Lemma NF_1d5b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x0)%Z)) : word) = Some NW_1d5b0.
Proof. vm_refl. Qed.
Lemma ND_1d5b0 : decode_any NW_1d5b0 = Some (Branch BC_LT 10 0 172, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x4 (1.4) *)
Definition NW_1d5b4 : bv 32 := 1050003.
Lemma NF_1d5b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x4)%Z)) : word) = Some NW_1d5b4.
Proof. vm_refl. Qed.
Lemma ND_1d5b4 : decode_any NW_1d5b4 = Some (OpImm ALU_ADD 11 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x8 (1.4) *)
Definition NW_1d5b8 : bv 32 := 168101475.
Lemma NF_1d5b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x8)%Z)) : word) = Some NW_1d5b8.
Proof. vm_refl. Qed.
Lemma ND_1d5b8 : decode_any NW_1d5b8 = Some (Branch BC_EQ 10 0 172, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xc (1.4) *)
Definition NW_1d5bc : bv 32 := 3147283.
Lemma NF_1d5bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xc)%Z)) : word) = Some NW_1d5bc.
Proof. vm_refl. Qed.
Lemma ND_1d5bc : decode_any NW_1d5bc = Some (OpImm ALU_ADD 12 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x10 (1.4) *)
Definition NW_1d5c0 : bv 32 := 32872083.
Lemma NF_1d5c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x10)%Z)) : word) = Some NW_1d5c0.
Proof. vm_refl. Qed.
Lemma ND_1d5c0 : decode_any NW_1d5c0 = Some (ShiftImm ALU_SLL 13 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x14 (1.4) *)
Definition NW_1d5c4 : bv 32 := 4294927767.
Lemma NF_1d5c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x14)%Z)) : word) = Some NW_1d5c4.
Proof. vm_refl. Qed.
Lemma ND_1d5c4 : decode_any NW_1d5c4 = Some (Auipc 11 1048566, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x18 (1.4) *)
Definition NW_1d5c8 : bv 32 := 498538423.
Lemma NF_1d5c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x18)%Z)) : word) = Some NW_1d5c8.
Proof. vm_refl. Qed.
Lemma ND_1d5c8 : decode_any NW_1d5c8 = Some (Lui 15 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x1c (1.4) *)
Definition NW_1d5cc : bv 32 := 4005922579.
Lemma NF_1d5cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x1c)%Z)) : word) = Some NW_1d5cc.
Proof. vm_refl. Qed.
Lemma ND_1d5cc : decode_any NW_1d5cc = Some (OpImm ALU_ADD 14 11 3820, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x20 (1.4) *)
Definition NW_1d5d0 : bv 32 := 3642771.
Lemma NF_1d5d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x20)%Z)) : word) = Some NW_1d5d0.
Proof. vm_refl. Qed.
Lemma ND_1d5d0 : decode_any NW_1d5d0 = Some (ShiftImm ALU_SLL 11 15 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x24 (1.4) *)
Definition NW_1d5d4 : bv 32 := 4294395795.
Lemma NF_1d5d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x24)%Z)) : word) = Some NW_1d5d4.
Proof. vm_refl. Qed.
Lemma ND_1d5d4 : decode_any NW_1d5d4 = Some (OpImm ALU_XOR 15 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x28 (1.4) *)
Definition NW_1d5d8 : bv 32 := 839223315.
Lemma NF_1d5d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x28)%Z)) : word) = Some NW_1d5d8.
Proof. vm_refl. Qed.
Lemma ND_1d5d8 : decode_any NW_1d5d8 = Some (OpImm ALU_ADD 16 11 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x2c (1.4) *)
Definition NW_1d5dc : bv 32 := 428179.
Lemma NF_1d5dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x2c)%Z)) : word) = Some NW_1d5dc.
Proof. vm_refl. Qed.
Lemma ND_1d5dc : decode_any NW_1d5dc = Some (OpImm ALU_ADD 17 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x30 (1.4) *)
Definition NW_1d5e0 : bv 32 := 25165935.
Lemma NF_1d5e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x30)%Z)) : word) = Some NW_1d5e0.
Proof. vm_refl. Qed.
Lemma ND_1d5e0 : decode_any NW_1d5e0 = Some (Jal 0 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x34 (1.4) *)
Definition NW_1d5e4 : bv 32 := 558483.
Lemma NF_1d5e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x34)%Z)) : word) = Some NW_1d5e4.
Proof. vm_refl. Qed.
Lemma ND_1d5e4 : decode_any NW_1d5e4 = Some (OpImm ALU_ADD 11 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x38 (1.4) *)
Definition NW_1d5e8 : bv 32 := 1398035.
Lemma NF_1d5e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x38)%Z)) : word) = Some NW_1d5e8.
Proof. vm_refl. Qed.
Lemma ND_1d5e8 : decode_any NW_1d5e8 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x3c (1.4) *)
Definition NW_1d5ec : bv 32 := 1443347.
Lemma NF_1d5ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x3c)%Z)) : word) = Some NW_1d5ec.
Proof. vm_refl. Qed.
Lemma ND_1d5ec : decode_any NW_1d5ec = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x40 (1.4) *)
Definition NW_1d5f0 : bv 32 := 362643.
Lemma NF_1d5f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x40)%Z)) : word) = Some NW_1d5f0.
Proof. vm_refl. Qed.
Lemma ND_1d5f0 : decode_any NW_1d5f0 = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x44 (1.4) *)
Definition NW_1d5f4 : bv 32 := 100991075.
Lemma NF_1d5f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x44)%Z)) : word) = Some NW_1d5f4.
Proof. vm_refl. Qed.
Lemma ND_1d5f4 : decode_any NW_1d5f4 = Some (Branch BC_EQ 10 0 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x48 (1.4) *)
Definition NW_1d5f8 : bv 32 := 1406355.
Lemma NF_1d5f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x48)%Z)) : word) = Some NW_1d5f8.
Proof. vm_refl. Qed.
Lemma ND_1d5f8 : decode_any NW_1d5f8 = Some (OpImm ALU_AND 11 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x4c (1.4) *)
Definition NW_1d5fc : bv 32 := 4261774563.
Lemma NF_1d5fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x4c)%Z)) : word) = Some NW_1d5fc.
Proof. vm_refl. Qed.
Lemma ND_1d5fc : decode_any NW_1d5fc = Some (Branch BC_EQ 11 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x50 (1.4) *)
Definition NW_1d600 : bv 32 := 32928403.
Lemma NF_1d600 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x50)%Z)) : word) = Some NW_1d600.
Proof. vm_refl. Qed.
Lemma ND_1d600 : decode_any NW_1d600 = Some (OpImm ALU_AND 5 12 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x54 (1.4) *)
Definition NW_1d604 : bv 32 := 2265747.
Lemma NF_1d604 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x54)%Z)) : word) = Some NW_1d604.
Proof. vm_refl. Qed.
Lemma ND_1d604 : decode_any NW_1d604 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x58 (1.4) *)
Definition NW_1d608 : bv 32 := 106422883.
Lemma NF_1d608 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x58)%Z)) : word) = Some NW_1d608.
Proof. vm_refl. Qed.
Lemma ND_1d608 : decode_any NW_1d608 = Some (Branch BC_LTU 15 5 100, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x5c (1.4) *)
Definition NW_1d60c : bv 32 := 1427.
Lemma NF_1d60c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x5c)%Z)) : word) = Some NW_1d60c.
Proof. vm_refl. Qed.
Lemma ND_1d60c : decode_any NW_1d60c = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x60 (1.4) *)
Definition NW_1d610 : bv 32 := 5702323.
Lemma NF_1d610 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x60)%Z)) : word) = Some NW_1d610.
Proof. vm_refl. Qed.
Lemma ND_1d610 : decode_any NW_1d610 = Some (Op ALU_ADD 5 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x64 (1.4) *)
Definition NW_1d614 : bv 32 := 189059.
Lemma NF_1d614 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x64)%Z)) : word) = Some NW_1d614.
Proof. vm_refl. Qed.
Lemma ND_1d614 : decode_any NW_1d614 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x68 (1.4) *)
Definition NW_1d618 : bv 32 := 426771.
Lemma NF_1d618 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x68)%Z)) : word) = Some NW_1d618.
Proof. vm_refl. Qed.
Lemma ND_1d618 : decode_any NW_1d618 = Some (OpImm ALU_ADD 6 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x6c (1.4) *)
Definition NW_1d61c : bv 32 := 29360239.
Lemma NF_1d61c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x6c)%Z)) : word) = Some NW_1d61c.
Proof. vm_refl. Qed.
Lemma ND_1d61c : decode_any NW_1d61c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x70 (1.4) *)
Definition NW_1d620 : bv 32 := 1266451.
Lemma NF_1d620 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x70)%Z)) : word) = Some NW_1d620.
Proof. vm_refl. Qed.
Lemma ND_1d620 : decode_any NW_1d620 = Some (ShiftImm ALU_SRL 6 6 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x74 (1.4) *)
Definition NW_1d624 : bv 32 := 66622355.
Lemma NF_1d624 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x74)%Z)) : word) = Some NW_1d624.
Proof. vm_refl. Qed.
Lemma ND_1d624 : decode_any NW_1d624 = Some (ShiftImm ALU_SLL 7 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x78 (1.4) *)
Definition NW_1d628 : bv 32 := 1140052883.
Lemma NF_1d628 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x78)%Z)) : word) = Some NW_1d628.
Proof. vm_refl. Qed.
Lemma ND_1d628 : decode_any NW_1d628 = Some (ShiftImm ALU_SRA 7 7 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x7c (1.4) *)
Definition NW_1d62c : bv 32 := 1628307.
Lemma NF_1d62c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x7c)%Z)) : word) = Some NW_1d62c.
Proof. vm_refl. Qed.
Lemma ND_1d62c : decode_any NW_1d62c = Some (ShiftImm ALU_SRL 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x80 (1.4) *)
Definition NW_1d630 : bv 32 := 17036211.
Lemma NF_1d630 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x80)%Z)) : word) = Some NW_1d630.
Proof. vm_refl. Qed.
Lemma ND_1d630 : decode_any NW_1d630 = Some (Op ALU_AND 7 7 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x84 (1.4) *)
Definition NW_1d634 : bv 32 := 7915699.
Lemma NF_1d634 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x84)%Z)) : word) = Some NW_1d634.
Proof. vm_refl. Qed.
Lemma ND_1d634 : decode_any NW_1d634 = Some (Op ALU_XOR 17 17 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x88 (1.4) *)
Definition NW_1d638 : bv 32 := 5469107.
Lemma NF_1d638 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x88)%Z)) : word) = Some NW_1d638.
Proof. vm_refl. Qed.
Lemma ND_1d638 : decode_any NW_1d638 = Some (Op ALU_AND 7 6 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x8c (1.4) *)
Definition NW_1d63c : bv 32 := 4261642979.
Lemma NF_1d63c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x8c)%Z)) : word) = Some NW_1d63c.
Proof. vm_refl. Qed.
Lemma ND_1d63c : decode_any NW_1d63c = Some (Branch BC_EQ 7 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x90 (1.4) *)
Definition NW_1d640 : bv 32 := 4294116243.
Lemma NF_1d640 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x90)%Z)) : word) = Some NW_1d640.
Proof. vm_refl. Qed.
Lemma ND_1d640 : decode_any NW_1d640 = Some (OpImm ALU_ADD 7 6 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x94 (1.4) *)
Definition NW_1d644 : bv 32 := 5501875.
Lemma NF_1d644 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x94)%Z)) : word) = Some NW_1d644.
Proof. vm_refl. Qed.
Lemma ND_1d644 : decode_any NW_1d644 = Some (Op ALU_AND 7 7 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x98 (1.4) *)
Definition NW_1d648 : bv 32 := 18204083.
Lemma NF_1d648 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x98)%Z)) : word) = Some NW_1d648.
Proof. vm_refl. Qed.
Lemma ND_1d648 : decode_any NW_1d648 = Some (Op ALU_XOR 11 11 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x9c (1.4) *)
Definition NW_1d64c : bv 32 := 4228094691.
Lemma NF_1d64c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0x9c)%Z)) : word) = Some NW_1d64c.
Proof. vm_refl. Qed.
Lemma ND_1d64c : decode_any NW_1d64c = Some (Branch BC_NE 7 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa0 (1.4) *)
Definition NW_1d650 : bv 32 := 4188008559.
Lemma NF_1d650 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xa0)%Z)) : word) = Some NW_1d650.
Proof. vm_refl. Qed.
Lemma ND_1d650 : decode_any NW_1d650 = Some (Jal 0 2097048, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa4 (1.4) *)
Definition NW_1d654 : bv 32 := 361747.
Lemma NF_1d654 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xa4)%Z)) : word) = Some NW_1d654.
Proof. vm_refl. Qed.
Lemma ND_1d654 : decode_any NW_1d654 = Some (OpImm ALU_ADD 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa8 (1.4) *)
Definition NW_1d658 : bv 32 := 32871.
Lemma NF_1d658 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xa8)%Z)) : word) = Some NW_1d658.
Proof. vm_refl. Qed.
Lemma ND_1d658 : decode_any NW_1d658 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xac (1.4) *)
Definition NW_1d65c : bv 32 := 1299.
Lemma NF_1d65c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xac)%Z)) : word) = Some NW_1d65c.
Proof. vm_refl. Qed.
Lemma ND_1d65c : decode_any NW_1d65c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xb0 (1.4) *)
Definition NW_1d660 : bv 32 := 32871.
Lemma NF_1d660 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xb0)%Z)) : word) = Some NW_1d660.
Proof. vm_refl. Qed.
Lemma ND_1d660 : decode_any NW_1d660 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xb4 (1.4) *)
Definition NW_1d664 : bv 32 := 32871699.
Lemma NF_1d664 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xb4)%Z)) : word) = Some NW_1d664.
Proof. vm_refl. Qed.
Lemma ND_1d664 : decode_any NW_1d664 = Some (ShiftImm ALU_SLL 10 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xb8 (1.4) *)
Definition NW_1d668 : bv 32 := 32871.
Lemma NF_1d668 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xb8)%Z)) : word) = Some NW_1d668.
Proof. vm_refl. Qed.
Lemma ND_1d668 : decode_any NW_1d668 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xbc (1.4) *)
Definition NW_1d66c : bv 32 := 3221229683.
Lemma NF_1d66c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_gen + 0xbc)%Z)) : word) = Some NW_1d66c.
Proof. vm_refl. Qed.
Lemma ND_1d66c : decode_any NW_1d66c = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x0 (1.4) *)
Definition NW_1d670 : bv 32 := 101058147.
Lemma NF_1d670 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x0)%Z)) : word) = Some NW_1d670.
Proof. vm_refl. Qed.
Lemma ND_1d670 : decode_any NW_1d670 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x4 (1.4) *)
Definition NW_1d674 : bv 32 := 1683.
Lemma NF_1d674 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x4)%Z)) : word) = Some NW_1d674.
Proof. vm_refl. Qed.
Lemma ND_1d674 : decode_any NW_1d674 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x8 (1.4) *)
Definition NW_1d678 : bv 32 := 4293920531.
Lemma NF_1d678 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x8)%Z)) : word) = Some NW_1d678.
Proof. vm_refl. Qed.
Lemma ND_1d678 : decode_any NW_1d678 = Some (OpImm ALU_ADD 14 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0xc (1.4) *)
Definition NW_1d67c : bv 32 := 33888147.
Lemma NF_1d67c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0xc)%Z)) : word) = Some NW_1d67c.
Proof. vm_refl. Qed.
Lemma ND_1d67c : decode_any NW_1d67c = Some (ShiftImm ALU_SLL 15 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x10 (1.4) *)
Definition NW_1d680 : bv 32 := 1050643.
Lemma NF_1d680 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x10)%Z)) : word) = Some NW_1d680.
Proof. vm_refl. Qed.
Lemma ND_1d680 : decode_any NW_1d680 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x14 (1.4) *)
Definition NW_1d684 : bv 32 := 498538679.
Lemma NF_1d684 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x14)%Z)) : word) = Some NW_1d684.
Proof. vm_refl. Qed.
Lemma ND_1d684 : decode_any NW_1d684 = Some (Lui 17 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x18 (1.4) *)
Definition NW_1d688 : bv 32 := 34034963.
Lemma NF_1d688 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x18)%Z)) : word) = Some NW_1d688.
Proof. vm_refl. Qed.
Lemma ND_1d688 : decode_any NW_1d688 = Some (ShiftImm ALU_SRL 10 14 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x1c (1.4) *)
Definition NW_1d68c : bv 32 := 34068371.
Lemma NF_1d68c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x1c)%Z)) : word) = Some NW_1d68c.
Proof. vm_refl. Qed.
Lemma ND_1d68c : decode_any NW_1d68c = Some (ShiftImm ALU_SRL 15 15 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x20 (1.4) *)
Definition NW_1d690 : bv 32 := 33036051.
Lemma NF_1d690 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x20)%Z)) : word) = Some NW_1d690.
Proof. vm_refl. Qed.
Lemma ND_1d690 : decode_any NW_1d690 = Some (ShiftImm ALU_SLL 14 16 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x24 (1.4) *)
Definition NW_1d694 : bv 32 := 3709075.
Lemma NF_1d694 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x24)%Z)) : word) = Some NW_1d694.
Proof. vm_refl. Qed.
Lemma ND_1d694 : decode_any NW_1d694 = Some (ShiftImm ALU_SLL 17 17 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x28 (1.4) *)
Definition NW_1d698 : bv 32 := 839419923.
Lemma NF_1d698 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x28)%Z)) : word) = Some NW_1d698.
Proof. vm_refl. Qed.
Lemma ND_1d698 : decode_any NW_1d698 = Some (OpImm ALU_ADD 16 17 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x2c (1.4) *)
Definition NW_1d69c : bv 32 := 29360239.
Lemma NF_1d69c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x2c)%Z)) : word) = Some NW_1d69c.
Proof. vm_refl. Qed.
Lemma ND_1d69c : decode_any NW_1d69c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x30 (1.4) *)
Definition NW_1d6a0 : bv 32 := 1529619.
Lemma NF_1d6a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x30)%Z)) : word) = Some NW_1d6a0.
Proof. vm_refl. Qed.
Lemma ND_1d6a0 : decode_any NW_1d6a0 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x34 (1.4) *)
Definition NW_1d6a4 : bv 32 := 66558099.
Lemma NF_1d6a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x34)%Z)) : word) = Some NW_1d6a4.
Proof. vm_refl. Qed.
Lemma ND_1d6a4 : decode_any NW_1d6a4 = Some (ShiftImm ALU_SLL 17 15 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x38 (1.4) *)
Definition NW_1d6a8 : bv 32 := 1140381843.
Lemma NF_1d6a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x38)%Z)) : word) = Some NW_1d6a8.
Proof. vm_refl. Qed.
Lemma ND_1d6a8 : decode_any NW_1d6a8 = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x3c (1.4) *)
Definition NW_1d6ac : bv 32 := 1562515.
Lemma NF_1d6ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x3c)%Z)) : word) = Some NW_1d6ac.
Proof. vm_refl. Qed.
Lemma ND_1d6ac : decode_any NW_1d6ac = Some (ShiftImm ALU_SRL 15 15 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x40 (1.4) *)
Definition NW_1d6b0 : bv 32 := 17365171.
Lemma NF_1d6b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x40)%Z)) : word) = Some NW_1d6b0.
Proof. vm_refl. Qed.
Lemma ND_1d6b0 : decode_any NW_1d6b0 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x44 (1.4) *)
Definition NW_1d6b4 : bv 32 := 18335667.
Lemma NF_1d6b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x44)%Z)) : word) = Some NW_1d6b4.
Proof. vm_refl. Qed.
Lemma ND_1d6b4 : decode_any NW_1d6b4 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x48 (1.4) *)
Definition NW_1d6b8 : bv 32 := 13072563.
Lemma NF_1d6b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x48)%Z)) : word) = Some NW_1d6b8.
Proof. vm_refl. Qed.
Lemma ND_1d6b8 : decode_any NW_1d6b8 = Some (Op ALU_AND 17 14 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x4c (1.4) *)
Definition NW_1d6bc : bv 32 := 4261970659.
Lemma NF_1d6bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x4c)%Z)) : word) = Some NW_1d6bc.
Proof. vm_refl. Qed.
Lemma ND_1d6bc : decode_any NW_1d6bc = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x50 (1.4) *)
Definition NW_1d6c0 : bv 32 := 4294379667.
Lemma NF_1d6c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x50)%Z)) : word) = Some NW_1d6c0.
Proof. vm_refl. Qed.
Lemma ND_1d6c0 : decode_any NW_1d6c0 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x54 (1.4) *)
Definition NW_1d6c4 : bv 32 := 13170867.
Lemma NF_1d6c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x54)%Z)) : word) = Some NW_1d6c4.
Proof. vm_refl. Qed.
Lemma ND_1d6c4 : decode_any NW_1d6c4 = Some (Op ALU_AND 17 17 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x58 (1.4) *)
Definition NW_1d6c8 : bv 32 := 16172723.
Lemma NF_1d6c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x58)%Z)) : word) = Some NW_1d6c8.
Proof. vm_refl. Qed.
Lemma ND_1d6c8 : decode_any NW_1d6c8 = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x5c (1.4) *)
Definition NW_1d6cc : bv 32 := 4228422371.
Lemma NF_1d6cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x5c)%Z)) : word) = Some NW_1d6cc.
Proof. vm_refl. Qed.
Lemma ND_1d6cc : decode_any NW_1d6cc = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x60 (1.4) *)
Definition NW_1d6d0 : bv 32 := 10876211.
Lemma NF_1d6d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x60)%Z)) : word) = Some NW_1d6d0.
Proof. vm_refl. Qed.
Lemma ND_1d6d0 : decode_any NW_1d6d0 = Some (Op ALU_AND 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x64 (1.4) *)
Definition NW_1d6d4 : bv 32 := 10929459.
Lemma NF_1d6d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x64)%Z)) : word) = Some NW_1d6d4.
Proof. vm_refl. Qed.
Lemma ND_1d6d4 : decode_any NW_1d6d4 = Some (Op ALU_XOR 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x68 (1.4) *)
Definition NW_1d6d8 : bv 32 := 32871.
Lemma NF_1d6d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x68)%Z)) : word) = Some NW_1d6d8.
Proof. vm_refl. Qed.
Lemma ND_1d6d8 : decode_any NW_1d6d8 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x6c (1.4) *)
Definition NW_1d6dc : bv 32 := 1299.
Lemma NF_1d6dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x6c)%Z)) : word) = Some NW_1d6dc.
Proof. vm_refl. Qed.
Lemma ND_1d6dc : decode_any NW_1d6dc = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x70 (1.4) *)
Definition NW_1d6e0 : bv 32 := 32871.
Lemma NF_1d6e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine_op + 0x70)%Z)) : word) = Some NW_1d6e0.
Proof. vm_refl. Qed.
Lemma ND_1d6e0 : decode_any NW_1d6e0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x0 (1.4) *)
Definition NW_1d6e4 : bv 32 := 235294307.
Lemma NF_1d6e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x0)%Z)) : word) = Some NW_1d6e4.
Proof. vm_refl. Qed.
Lemma ND_1d6e4 : decode_any NW_1d6e4 = Some (Branch BC_LT 12 0 252, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x4 (1.4) *)
Definition NW_1d6e8 : bv 32 := 4293920403.
Lemma NF_1d6e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x4)%Z)) : word) = Some NW_1d6e8.
Proof. vm_refl. Qed.
Lemma ND_1d6e8 : decode_any NW_1d6e8 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x8 (1.4) *)
Definition NW_1d6ec : bv 32 := 498538295.
Lemma NF_1d6ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x8)%Z)) : word) = Some NW_1d6ec.
Proof. vm_refl. Qed.
Lemma ND_1d6ec : decode_any NW_1d6ec = Some (Lui 14 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc (1.4) *)
Definition NW_1d6f0 : bv 32 := 1049235.
Lemma NF_1d6f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xc)%Z)) : word) = Some NW_1d6f0.
Proof. vm_refl. Qed.
Lemma ND_1d6f0 : decode_any NW_1d6f0 = Some (OpImm ALU_ADD 5 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x10 (1.4) *)
Definition NW_1d6f4 : bv 32 := 34002579.
Lemma NF_1d6f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x10)%Z)) : word) = Some NW_1d6f4.
Proof. vm_refl. Qed.
Lemma ND_1d6f4 : decode_any NW_1d6f4 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x14 (1.4) *)
Definition NW_1d6f8 : bv 32 := 3610515.
Lemma NF_1d6f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x14)%Z)) : word) = Some NW_1d6f8.
Proof. vm_refl. Qed.
Lemma ND_1d6f8 : decode_any NW_1d6f8 = Some (ShiftImm ALU_SLL 15 14 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x18 (1.4) *)
Definition NW_1d6fc : bv 32 := 32675603.
Lemma NF_1d6fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x18)%Z)) : word) = Some NW_1d6fc.
Proof. vm_refl. Qed.
Lemma ND_1d6fc : decode_any NW_1d6fc = Some (ShiftImm ALU_SLL 14 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x1c (1.4) *)
Definition NW_1d700 : bv 32 := 839354259.
Lemma NF_1d700 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x1c)%Z)) : word) = Some NW_1d700.
Proof. vm_refl. Qed.
Lemma ND_1d700 : decode_any NW_1d700 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x20 (1.4) *)
Definition NW_1d704 : bv 32 := 460819.
Lemma NF_1d704 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x20)%Z)) : word) = Some NW_1d704.
Proof. vm_refl. Qed.
Lemma ND_1d704 : decode_any NW_1d704 = Some (OpImm ALU_ADD 16 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x24 (1.4) *)
Definition NW_1d708 : bv 32 := 134613091.
Lemma NF_1d708 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x24)%Z)) : word) = Some NW_1d708.
Proof. vm_refl. Qed.
Lemma ND_1d708 : decode_any NW_1d708 = Some (Branch BC_EQ 12 0 144, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x28 (1.4) *)
Definition NW_1d70c : bv 32 := 3147923.
Lemma NF_1d70c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x28)%Z)) : word) = Some NW_1d70c.
Proof. vm_refl. Qed.
Lemma ND_1d70c : decode_any NW_1d70c = Some (OpImm ALU_ADD 17 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x2c (1.4) *)
Definition NW_1d710 : bv 32 := 32674451.
Lemma NF_1d710 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x2c)%Z)) : word) = Some NW_1d710.
Proof. vm_refl. Qed.
Lemma ND_1d710 : decode_any NW_1d710 = Some (ShiftImm ALU_SLL 5 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x30 (1.4) *)
Definition NW_1d714 : bv 32 := 4294928407.
Lemma NF_1d714 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x30)%Z)) : word) = Some NW_1d714.
Proof. vm_refl. Qed.
Lemma ND_1d714 : decode_any NW_1d714 = Some (Auipc 16 1048566, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x34 (1.4) *)
Definition NW_1d718 : bv 32 := 3653763859.
Lemma NF_1d718 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x34)%Z)) : word) = Some NW_1d718.
Proof. vm_refl. Qed.
Lemma ND_1d718 : decode_any NW_1d718 = Some (OpImm ALU_ADD 6 16 3484, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x38 (1.4) *)
Definition NW_1d71c : bv 32 := 4294132627.
Lemma NF_1d71c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x38)%Z)) : word) = Some NW_1d71c.
Proof. vm_refl. Qed.
Lemma ND_1d71c : decode_any NW_1d71c = Some (OpImm ALU_XOR 7 6 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x3c (1.4) *)
Definition NW_1d720 : bv 32 := 165907.
Lemma NF_1d720 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x3c)%Z)) : word) = Some NW_1d720.
Proof. vm_refl. Qed.
Lemma ND_1d720 : decode_any NW_1d720 = Some (OpImm ALU_ADD 16 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x40 (1.4) *)
Definition NW_1d724 : bv 32 := 16777327.
Lemma NF_1d724 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x40)%Z)) : word) = Some NW_1d724.
Proof. vm_refl. Qed.
Lemma ND_1d724 : decode_any NW_1d724 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x44 (1.4) *)
Definition NW_1d728 : bv 32 := 1463827.
Lemma NF_1d728 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x44)%Z)) : word) = Some NW_1d728.
Proof. vm_refl. Qed.
Lemma ND_1d728 : decode_any NW_1d728 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x48 (1.4) *)
Definition NW_1d72c : bv 32 := 1607827.
Lemma NF_1d72c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x48)%Z)) : word) = Some NW_1d72c.
Proof. vm_refl. Qed.
Lemma ND_1d72c : decode_any NW_1d72c = Some (OpImm ALU_ADD 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x4c (1.4) *)
Definition NW_1d730 : bv 32 := 101057123.
Lemma NF_1d730 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x4c)%Z)) : word) = Some NW_1d730.
Proof. vm_refl. Qed.
Lemma ND_1d730 : decode_any NW_1d730 = Some (Branch BC_EQ 12 0 100, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x50 (1.4) *)
Definition NW_1d734 : bv 32 := 1474067.
Lemma NF_1d734 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x50)%Z)) : word) = Some NW_1d734.
Proof. vm_refl. Qed.
Lemma ND_1d734 : decode_any NW_1d734 = Some (OpImm ALU_AND 28 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x54 (1.4) *)
Definition NW_1d738 : bv 32 := 4262332643.
Lemma NF_1d738 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x54)%Z)) : word) = Some NW_1d738.
Proof. vm_refl. Qed.
Lemma ND_1d738 : decode_any NW_1d738 = Some (Branch BC_EQ 28 0 8176, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x58 (1.4) *)
Definition NW_1d73c : bv 32 := 33095187.
Lemma NF_1d73c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x58)%Z)) : word) = Some NW_1d73c.
Proof. vm_refl. Qed.
Lemma ND_1d73c : decode_any NW_1d73c = Some (OpImm ALU_AND 28 17 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x5c (1.4) *)
Definition NW_1d740 : bv 32 := 3022355.
Lemma NF_1d740 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x5c)%Z)) : word) = Some NW_1d740.
Proof. vm_refl. Qed.
Lemma ND_1d740 : decode_any NW_1d740 = Some (ShiftImm ALU_SLL 28 28 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x60 (1.4) *)
Definition NW_1d744 : bv 32 := 197386851.
Lemma NF_1d744 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x60)%Z)) : word) = Some NW_1d744.
Proof. vm_refl. Qed.
Lemma ND_1d744 : decode_any NW_1d744 = Some (Branch BC_LTU 7 28 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x64 (1.4) *)
Definition NW_1d748 : bv 32 := 29560371.
Lemma NF_1d748 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x64)%Z)) : word) = Some NW_1d748.
Proof. vm_refl. Qed.
Lemma ND_1d748 : decode_any NW_1d748 = Some (Op ALU_ADD 28 6 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x68 (1.4) *)
Definition NW_1d74c : bv 32 := 945667.
Lemma NF_1d74c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x68)%Z)) : word) = Some NW_1d74c.
Proof. vm_refl. Qed.
Lemma ND_1d74c : decode_any NW_1d74c = Some (Load SZ4 false 28 28 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x6c (1.4) *)
Definition NW_1d750 : bv 32 := 528147.
Lemma NF_1d750 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x6c)%Z)) : word) = Some NW_1d750.
Proof. vm_refl. Qed.
Lemma ND_1d750 : decode_any NW_1d750 = Some (OpImm ALU_ADD 30 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x70 (1.4) *)
Definition NW_1d754 : bv 32 := 167571.
Lemma NF_1d754 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x70)%Z)) : word) = Some NW_1d754.
Proof. vm_refl. Qed.
Lemma ND_1d754 : decode_any NW_1d754 = Some (OpImm ALU_ADD 29 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x74 (1.4) *)
Definition NW_1d758 : bv 32 := 2067.
Lemma NF_1d758 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x74)%Z)) : word) = Some NW_1d758.
Proof. vm_refl. Qed.
Lemma ND_1d758 : decode_any NW_1d758 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x78 (1.4) *)
Definition NW_1d75c : bv 32 := 29360239.
Lemma NF_1d75c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x78)%Z)) : word) = Some NW_1d75c.
Proof. vm_refl. Qed.
Lemma ND_1d75c : decode_any NW_1d75c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x7c (1.4) *)
Definition NW_1d760 : bv 32 := 2023059.
Lemma NF_1d760 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x7c)%Z)) : word) = Some NW_1d760.
Proof. vm_refl. Qed.
Lemma ND_1d760 : decode_any NW_1d760 = Some (ShiftImm ALU_SRL 29 29 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x80 (1.4) *)
Definition NW_1d764 : bv 32 := 67051411.
Lemma NF_1d764 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x80)%Z)) : word) = Some NW_1d764.
Proof. vm_refl. Qed.
Lemma ND_1d764 : decode_any NW_1d764 = Some (ShiftImm ALU_SLL 31 30 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x84 (1.4) *)
Definition NW_1d768 : bv 32 := 1140842387.
Lemma NF_1d768 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x84)%Z)) : word) = Some NW_1d768.
Proof. vm_refl. Qed.
Lemma ND_1d768 : decode_any NW_1d768 = Some (ShiftImm ALU_SRA 31 31 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x88 (1.4) *)
Definition NW_1d76c : bv 32 := 2055955.
Lemma NF_1d76c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x88)%Z)) : word) = Some NW_1d76c.
Proof. vm_refl. Qed.
Lemma ND_1d76c : decode_any NW_1d76c = Some (ShiftImm ALU_SRL 30 30 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x8c (1.4) *)
Definition NW_1d770 : bv 32 := 16777139.
Lemma NF_1d770 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x8c)%Z)) : word) = Some NW_1d770.
Proof. vm_refl. Qed.
Lemma ND_1d770 : decode_any NW_1d770 = Some (Op ALU_AND 31 31 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x90 (1.4) *)
Definition NW_1d774 : bv 32 := 33509171.
Lemma NF_1d774 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x90)%Z)) : word) = Some NW_1d774.
Proof. vm_refl. Qed.
Lemma ND_1d774 : decode_any NW_1d774 = Some (Op ALU_XOR 30 30 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x94 (1.4) *)
Definition NW_1d778 : bv 32 := 30343091.
Lemma NF_1d778 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x94)%Z)) : word) = Some NW_1d778.
Proof. vm_refl. Qed.
Lemma ND_1d778 : decode_any NW_1d778 = Some (Op ALU_AND 31 29 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x98 (1.4) *)
Definition NW_1d77c : bv 32 := 4262429411.
Lemma NF_1d77c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x98)%Z)) : word) = Some NW_1d77c.
Proof. vm_refl. Qed.
Lemma ND_1d77c : decode_any NW_1d77c = Some (Branch BC_EQ 31 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x9c (1.4) *)
Definition NW_1d780 : bv 32 := 14585779.
Lemma NF_1d780 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x9c)%Z)) : word) = Some NW_1d780.
Proof. vm_refl. Qed.
Lemma ND_1d780 : decode_any NW_1d780 = Some (Op ALU_ADD 31 29 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa0 (1.4) *)
Definition NW_1d784 : bv 32 := 30408627.
Lemma NF_1d784 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xa0)%Z)) : word) = Some NW_1d784.
Proof. vm_refl. Qed.
Lemma ND_1d784 : decode_any NW_1d784 = Some (Op ALU_AND 31 31 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa4 (1.4) *)
Definition NW_1d788 : bv 32 := 32000051.
Lemma NF_1d788 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xa4)%Z)) : word) = Some NW_1d788.
Proof. vm_refl. Qed.
Lemma ND_1d788 : decode_any NW_1d788 = Some (Op ALU_XOR 16 16 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa8 (1.4) *)
Definition NW_1d78c : bv 32 := 4228881123.
Lemma NF_1d78c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xa8)%Z)) : word) = Some NW_1d78c.
Proof. vm_refl. Qed.
Lemma ND_1d78c : decode_any NW_1d78c = Some (Branch BC_NE 31 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xac (1.4) *)
Definition NW_1d790 : bv 32 := 4188008559.
Lemma NF_1d790 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xac)%Z)) : word) = Some NW_1d790.
Proof. vm_refl. Qed.
Lemma ND_1d790 : decode_any NW_1d790 = Some (Jal 0 2097048, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb0 (1.4) *)
Definition NW_1d794 : bv 32 := 67634787.
Lemma NF_1d794 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xb0)%Z)) : word) = Some NW_1d794.
Proof. vm_refl. Qed.
Lemma ND_1d794 : decode_any NW_1d794 = Some (Branch BC_EQ 16 0 76, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb4 (1.4) *)
Definition NW_1d798 : bv 32 := 1555.
Lemma NF_1d798 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xb4)%Z)) : word) = Some NW_1d798.
Proof. vm_refl. Qed.
Lemma ND_1d798 : decode_any NW_1d798 = Some (OpImm ALU_ADD 12 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb8 (1.4) *)
Definition NW_1d79c : bv 32 := 13989171.
Lemma NF_1d79c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xb8)%Z)) : word) = Some NW_1d79c.
Proof. vm_refl. Qed.
Lemma ND_1d79c : decode_any NW_1d79c = Some (Op ALU_AND 10 10 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xbc (1.4) *)
Definition NW_1d7a0 : bv 32 := 29360239.
Lemma NF_1d7a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xbc)%Z)) : word) = Some NW_1d7a0.
Proof. vm_refl. Qed.
Lemma ND_1d7a0 : decode_any NW_1d7a0 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc0 (1.4) *)
Definition NW_1d7a4 : bv 32 := 1529619.
Lemma NF_1d7a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xc0)%Z)) : word) = Some NW_1d7a4.
Proof. vm_refl. Qed.
Lemma ND_1d7a4 : decode_any NW_1d7a4 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc4 (1.4) *)
Definition NW_1d7a8 : bv 32 := 66394259.
Lemma NF_1d7a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xc4)%Z)) : word) = Some NW_1d7a8.
Proof. vm_refl. Qed.
Lemma ND_1d7a8 : decode_any NW_1d7a8 = Some (ShiftImm ALU_SLL 17 10 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc8 (1.4) *)
Definition NW_1d7ac : bv 32 := 1140381843.
Lemma NF_1d7ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xc8)%Z)) : word) = Some NW_1d7ac.
Proof. vm_refl. Qed.
Lemma ND_1d7ac : decode_any NW_1d7ac = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xcc (1.4) *)
Definition NW_1d7b0 : bv 32 := 1398035.
Lemma NF_1d7b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xcc)%Z)) : word) = Some NW_1d7b0.
Proof. vm_refl. Qed.
Lemma ND_1d7b0 : decode_any NW_1d7b0 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd0 (1.4) *)
Definition NW_1d7b4 : bv 32 := 16316595.
Lemma NF_1d7b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xd0)%Z)) : word) = Some NW_1d7b4.
Proof. vm_refl. Qed.
Lemma ND_1d7b4 : decode_any NW_1d7b4 = Some (Op ALU_AND 17 17 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd4 (1.4) *)
Definition NW_1d7b8 : bv 32 := 18171187.
Lemma NF_1d7b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xd4)%Z)) : word) = Some NW_1d7b8.
Proof. vm_refl. Qed.
Lemma ND_1d7b8 : decode_any NW_1d7b8 = Some (Op ALU_XOR 10 10 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd8 (1.4) *)
Definition NW_1d7bc : bv 32 := 17266867.
Lemma NF_1d7bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xd8)%Z)) : word) = Some NW_1d7bc.
Proof. vm_refl. Qed.
Lemma ND_1d7bc : decode_any NW_1d7bc = Some (Op ALU_AND 17 14 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xdc (1.4) *)
Definition NW_1d7c0 : bv 32 := 4261970659.
Lemma NF_1d7c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xdc)%Z)) : word) = Some NW_1d7c0.
Proof. vm_refl. Qed.
Lemma ND_1d7c0 : decode_any NW_1d7c0 = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe0 (1.4) *)
Definition NW_1d7c4 : bv 32 := 4294379667.
Lemma NF_1d7c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xe0)%Z)) : word) = Some NW_1d7c4.
Proof. vm_refl. Qed.
Lemma ND_1d7c4 : decode_any NW_1d7c4 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe4 (1.4) *)
Definition NW_1d7c8 : bv 32 := 17365171.
Lemma NF_1d7c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xe4)%Z)) : word) = Some NW_1d7c8.
Proof. vm_refl. Qed.
Lemma ND_1d7c8 : decode_any NW_1d7c8 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe8 (1.4) *)
Definition NW_1d7cc : bv 32 := 10896947.
Lemma NF_1d7cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xe8)%Z)) : word) = Some NW_1d7cc.
Proof. vm_refl. Qed.
Lemma ND_1d7cc : decode_any NW_1d7cc = Some (Op ALU_XOR 12 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xec (1.4) *)
Definition NW_1d7d0 : bv 32 := 4228422371.
Lemma NF_1d7d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xec)%Z)) : word) = Some NW_1d7d0.
Proof. vm_refl. Qed.
Lemma ND_1d7d0 : decode_any NW_1d7d0 = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf0 (1.4) *)
Definition NW_1d7d4 : bv 32 := 14021939.
Lemma NF_1d7d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xf0)%Z)) : word) = Some NW_1d7d4.
Proof. vm_refl. Qed.
Lemma ND_1d7d4 : decode_any NW_1d7d4 = Some (Op ALU_AND 10 11 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf4 (1.4) *)
Definition NW_1d7d8 : bv 32 := 10896691.
Lemma NF_1d7d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xf4)%Z)) : word) = Some NW_1d7d8.
Proof. vm_refl. Qed.
Lemma ND_1d7d8 : decode_any NW_1d7d8 = Some (Op ALU_XOR 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf8 (1.4) *)
Definition NW_1d7dc : bv 32 := 32871.
Lemma NF_1d7dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xf8)%Z)) : word) = Some NW_1d7dc.
Proof. vm_refl. Qed.
Lemma ND_1d7dc : decode_any NW_1d7dc = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xfc (1.4) *)
Definition NW_1d7e0 : bv 32 := 1299.
Lemma NF_1d7e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0xfc)%Z)) : word) = Some NW_1d7e0.
Proof. vm_refl. Qed.
Lemma ND_1d7e0 : decode_any NW_1d7e0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x100 (1.4) *)
Definition NW_1d7e4 : bv 32 := 32871.
Lemma NF_1d7e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x100)%Z)) : word) = Some NW_1d7e4.
Proof. vm_refl. Qed.
Lemma ND_1d7e4 : decode_any NW_1d7e4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x104 (1.4) *)
Definition NW_1d7e8 : bv 32 := 3221229683.
Lemma NF_1d7e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr ((SymR2U.s_crc32_combine + 0x104)%Z)) : word) = Some NW_1d7e8.
Proof. vm_refl. Qed.
Lemma ND_1d7e8 : decode_any NW_1d7e8 = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.
