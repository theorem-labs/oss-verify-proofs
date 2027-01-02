(* AUTO-GENERATED decode cache:           gen (md5         ), pc-risk -- DO NOT EDIT BY HAND; regenerate.
   Spec:                                                                               (md5         ): 334 instructions in 2 functions
   Table:                                                                                         (md5         ; build the DELIVERED UBSan image (the issued program + patch 17b); decode cache made at the delivered image (pc-inflate           ))
   Image:                                                                                                                              (md5 54270015)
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

(* f_adler32_z + 0x0 = adler32_z+0x0: f8010113 *)
Definition W_adler32_z_x0 : bv 32 := 0xf8010113.
Lemma F_adler32_z_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x0)%Z) (bv 64)) : word) = Some W_adler32_z_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x0 : decode_any W_adler32_z_x0 = Some (OpImm ALU_ADD 2 2 3968, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4 = adler32_z+0x4: 06113c23 *)
Definition W_adler32_z_x4 : bv 32 := 0x06113c23.
Lemma F_adler32_z_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4)%Z) (bv 64)) : word) = Some W_adler32_z_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4 : decode_any W_adler32_z_x4 = Some (Store SZ8 2 1 120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8 = adler32_z+0x8:          *)
Definition W_adler32_z_x8 : bv 32 := 0x06813823.
Lemma F_adler32_z_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x8)%Z) (bv 64)) : word) = Some W_adler32_z_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8 : decode_any W_adler32_z_x8 = Some (Store SZ8 2 8 112, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc = adler32_z+0xc:          *)
Definition W_adler32_z_xc : bv 32 := 0x06913423.
Lemma F_adler32_z_xc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xc)%Z) (bv 64)) : word) = Some W_adler32_z_xc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc : decode_any W_adler32_z_xc = Some (Store SZ8 2 9 104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10 = adler32_z+0x10:          *)
Definition W_adler32_z_x10 : bv 32 := 0x07213023.
Lemma F_adler32_z_x10 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x10)%Z) (bv 64)) : word) = Some W_adler32_z_x10.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10 : decode_any W_adler32_z_x10 = Some (Store SZ8 2 18 96, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14 = adler32_z+0x14: 05313c23 *)
Definition W_adler32_z_x14 : bv 32 := 0x05313c23.
Lemma F_adler32_z_x14 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x14)%Z) (bv 64)) : word) = Some W_adler32_z_x14.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14 : decode_any W_adler32_z_x14 = Some (Store SZ8 2 19 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18 = adler32_z+0x18:          *)
Definition W_adler32_z_x18 : bv 32 := 0x05413823.
Lemma F_adler32_z_x18 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x18)%Z) (bv 64)) : word) = Some W_adler32_z_x18.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18 : decode_any W_adler32_z_x18 = Some (Store SZ8 2 20 80, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c = adler32_z+0x1c:          *)
Definition W_adler32_z_x1c : bv 32 := 0x05513423.
Lemma F_adler32_z_x1c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1c)%Z) (bv 64)) : word) = Some W_adler32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c : decode_any W_adler32_z_x1c = Some (Store SZ8 2 21 72, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20 = adler32_z+0x20:          *)
Definition W_adler32_z_x20 : bv 32 := 0x05613023.
Lemma F_adler32_z_x20 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x20)%Z) (bv 64)) : word) = Some W_adler32_z_x20.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20 : decode_any W_adler32_z_x20 = Some (Store SZ8 2 22 64, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24 = adler32_z+0x24: 03713c23 *)
Definition W_adler32_z_x24 : bv 32 := 0x03713c23.
Lemma F_adler32_z_x24 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x24)%Z) (bv 64)) : word) = Some W_adler32_z_x24.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24 : decode_any W_adler32_z_x24 = Some (Store SZ8 2 23 56, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28 = adler32_z+0x28:          *)
Definition W_adler32_z_x28 : bv 32 := 0x03813823.
Lemma F_adler32_z_x28 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x28)%Z) (bv 64)) : word) = Some W_adler32_z_x28.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28 : decode_any W_adler32_z_x28 = Some (Store SZ8 2 24 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c = adler32_z+0x2c:          *)
Definition W_adler32_z_x2c : bv 32 := 0x03913423.
Lemma F_adler32_z_x2c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2c)%Z) (bv 64)) : word) = Some W_adler32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c : decode_any W_adler32_z_x2c = Some (Store SZ8 2 25 40, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30 = adler32_z+0x30: 03a13023 *)
Definition W_adler32_z_x30 : bv 32 := 0x03a13023.
Lemma F_adler32_z_x30 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x30)%Z) (bv 64)) : word) = Some W_adler32_z_x30.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30 : decode_any W_adler32_z_x30 = Some (Store SZ8 2 26 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34 = adler32_z+0x34: 01b13c23 *)
Definition W_adler32_z_x34 : bv 32 := 0x01b13c23.
Lemma F_adler32_z_x34 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x34)%Z) (bv 64)) : word) = Some W_adler32_z_x34.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34 : decode_any W_adler32_z_x34 = Some (Store SZ8 2 27 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38 = adler32_z+0x38: 0105569b *)
Definition W_adler32_z_x38 : bv 32 := 0x0105569b.
Lemma F_adler32_z_x38 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x38)%Z) (bv 64)) : word) = Some W_adler32_z_x38.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38 : decode_any W_adler32_z_x38 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c = adler32_z+0x3c:          *)
Definition W_adler32_z_x3c : bv 32 := 0x03051713.
Lemma F_adler32_z_x3c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3c)%Z) (bv 64)) : word) = Some W_adler32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c : decode_any W_adler32_z_x3c = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x40 = adler32_z+0x40:          *)
Definition W_adler32_z_x40 : bv 32 := 0x00100513.
Lemma F_adler32_z_x40 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x40)%Z) (bv 64)) : word) = Some W_adler32_z_x40.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40 : decode_any W_adler32_z_x40 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x44 = adler32_z+0x44:          *)
Definition W_adler32_z_x44 : bv 32 := 0x03075713.
Lemma F_adler32_z_x44 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x44)%Z) (bv 64)) : word) = Some W_adler32_z_x44.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44 : decode_any W_adler32_z_x44 = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x48 = adler32_z+0x48: 04a61c63 *)
Definition W_adler32_z_x48 : bv 32 := 0x04a61c63.
Lemma F_adler32_z_x48 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x48)%Z) (bv 64)) : word) = Some W_adler32_z_x48.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48 : decode_any W_adler32_z_x48 = Some (Branch BC_NE 12 10 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c = adler32_z+0x4c: 4e058063 *)
Definition W_adler32_z_x4c : bv 32 := 0x4e058063.
Lemma F_adler32_z_x4c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4c)%Z) (bv 64)) : word) = Some W_adler32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c : decode_any W_adler32_z_x4c = Some (Branch BC_EQ 11 0 1248, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x50 = adler32_z+0x50: 0005c503 *)
Definition W_adler32_z_x50 : bv 32 := 0x0005c503.
Lemma F_adler32_z_x50 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x50)%Z) (bv 64)) : word) = Some W_adler32_z_x50.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50 : decode_any W_adler32_z_x50 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x54 = adler32_z+0x54: 000105b7 *)
Definition W_adler32_z_x54 : bv 32 := 0x000105b7.
Lemma F_adler32_z_x54 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x54)%Z) (bv 64)) : word) = Some W_adler32_z_x54.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x54 : decode_any W_adler32_z_x54 = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x58 = adler32_z+0x58: ffff0637 *)
Definition W_adler32_z_x58 : bv 32 := 0xffff0637.
Lemma F_adler32_z_x58 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x58)%Z) (bv 64)) : word) = Some W_adler32_z_x58.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x58 : decode_any W_adler32_z_x58 = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x5c = adler32_z+0x5c: ff05859b *)
Definition W_adler32_z_x5c : bv 32 := 0xff05859b.
Lemma F_adler32_z_x5c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x5c)%Z) (bv 64)) : word) = Some W_adler32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x5c : decode_any W_adler32_z_x5c = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x60 = adler32_z+0x60: 00f6061b *)
Definition W_adler32_z_x60 : bv 32 := 0x00f6061b.
Lemma F_adler32_z_x60 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x60)%Z) (bv 64)) : word) = Some W_adler32_z_x60.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x60 : decode_any W_adler32_z_x60 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x64 = adler32_z+0x64: 00a70533 *)
Definition W_adler32_z_x64 : bv 32 := 0x00a70533.
Lemma F_adler32_z_x64 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x64)%Z) (bv 64)) : word) = Some W_adler32_z_x64.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x64 : decode_any W_adler32_z_x64 = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x68 = adler32_z+0x68: 00a5b733 *)
Definition W_adler32_z_x68 : bv 32 := 0x00a5b733.
Lemma F_adler32_z_x68 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x68)%Z) (bv 64)) : word) = Some W_adler32_z_x68.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x68 : decode_any W_adler32_z_x68 = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x6c = adler32_z+0x6c: 40e00733 *)
Definition W_adler32_z_x6c : bv 32 := 0x40e00733.
Lemma F_adler32_z_x6c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x6c)%Z) (bv 64)) : word) = Some W_adler32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x6c : decode_any W_adler32_z_x6c = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x70 = adler32_z+0x70: 00c77633 *)
Definition W_adler32_z_x70 : bv 32 := 0x00c77633.
Lemma F_adler32_z_x70 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x70)%Z) (bv 64)) : word) = Some W_adler32_z_x70.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x70 : decode_any W_adler32_z_x70 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x74 = adler32_z+0x74: f000f737 *)
Definition W_adler32_z_x74 : bv 32 := 0xf000f737.
Lemma F_adler32_z_x74 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x74)%Z) (bv 64)) : word) = Some W_adler32_z_x74.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x74 : decode_any W_adler32_z_x74 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x78 = adler32_z+0x78: 00c50533 *)
Definition W_adler32_z_x78 : bv 32 := 0x00c50533.
Lemma F_adler32_z_x78 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x78)%Z) (bv 64)) : word) = Some W_adler32_z_x78.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x78 : decode_any W_adler32_z_x78 = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x7c = adler32_z+0x7c: 00d506b3 *)
Definition W_adler32_z_x7c : bv 32 := 0x00d506b3.
Lemma F_adler32_z_x7c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x7c)%Z) (bv 64)) : word) = Some W_adler32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x7c : decode_any W_adler32_z_x7c = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x80 = adler32_z+0x80: 00d5b5b3 *)
Definition W_adler32_z_x80 : bv 32 := 0x00d5b5b3.
Lemma F_adler32_z_x80 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x80)%Z) (bv 64)) : word) = Some W_adler32_z_x80.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x80 : decode_any W_adler32_z_x80 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x84 = adler32_z+0x84:          *)
Definition W_adler32_z_x84 : bv 32 := 0x01069693.
Lemma F_adler32_z_x84 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x84)%Z) (bv 64)) : word) = Some W_adler32_z_x84.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x84 : decode_any W_adler32_z_x84 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x88 = adler32_z+0x88: 40b005b3 *)
Definition W_adler32_z_x88 : bv 32 := 0x40b005b3.
Lemma F_adler32_z_x88 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x88)%Z) (bv 64)) : word) = Some W_adler32_z_x88.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x88 : decode_any W_adler32_z_x88 = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8c = adler32_z+0x8c:          *)
Definition W_adler32_z_x8c : bv 32 := 0x00471713.
Lemma F_adler32_z_x8c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x8c)%Z) (bv 64)) : word) = Some W_adler32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8c : decode_any W_adler32_z_x8c = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x90 = adler32_z+0x90: 00e5f5b3 *)
Definition W_adler32_z_x90 : bv 32 := 0x00e5f5b3.
Lemma F_adler32_z_x90 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x90)%Z) (bv 64)) : word) = Some W_adler32_z_x90.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x90 : decode_any W_adler32_z_x90 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x94 = adler32_z+0x94: 00b685b3 *)
Definition W_adler32_z_x94 : bv 32 := 0x00b685b3.
Lemma F_adler32_z_x94 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x94)%Z) (bv 64)) : word) = Some W_adler32_z_x94.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x94 : decode_any W_adler32_z_x94 = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x98 = adler32_z+0x98: 00a5e533 *)
Definition W_adler32_z_x98 : bv 32 := 0x00a5e533.
Lemma F_adler32_z_x98 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x98)%Z) (bv 64)) : word) = Some W_adler32_z_x98.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x98 : decode_any W_adler32_z_x98 = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x9c = adler32_z+0x9c: 4540006f *)
Definition W_adler32_z_x9c : bv 32 := 0x4540006f.
Lemma F_adler32_z_x9c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x9c)%Z) (bv 64)) : word) = Some W_adler32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x9c : decode_any W_adler32_z_x9c = Some (Jal 0 1108, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa0 = adler32_z+0xa0: 44058863 *)
Definition W_adler32_z_xa0 : bv 32 := 0x44058863.
Lemma F_adler32_z_xa0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xa0)%Z) (bv 64)) : word) = Some W_adler32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa0 : decode_any W_adler32_z_xa0 = Some (Branch BC_EQ 11 0 1104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa4 = adler32_z+0xa4:          *)
Definition W_adler32_z_xa4 : bv 32 := 0x01000513.
Lemma F_adler32_z_xa4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xa4)%Z) (bv 64)) : word) = Some W_adler32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa4 : decode_any W_adler32_z_xa4 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa8 = adler32_z+0xa8: 08a67a63 *)
Definition W_adler32_z_xa8 : bv 32 := 0x08a67a63.
Lemma F_adler32_z_xa8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xa8)%Z) (bv 64)) : word) = Some W_adler32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa8 : decode_any W_adler32_z_xa8 = Some (Branch BC_GEU 12 10 148, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xac = adler32_z+0xac: 02060e63 *)
Definition W_adler32_z_xac : bv 32 := 0x02060e63.
Lemma F_adler32_z_xac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xac)%Z) (bv 64)) : word) = Some W_adler32_z_xac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xac : decode_any W_adler32_z_xac = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb0 = adler32_z+0xb0: fff5c513 *)
Definition W_adler32_z_xb0 : bv 32 := 0xfff5c513.
Lemma F_adler32_z_xb0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xb0)%Z) (bv 64)) : word) = Some W_adler32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb0 : decode_any W_adler32_z_xb0 = Some (OpImm ALU_XOR 10 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb4 = adler32_z+0xb4: fff60613 *)
Definition W_adler32_z_xb4 : bv 32 := 0xfff60613.
Lemma F_adler32_z_xb4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xb4)%Z) (bv 64)) : word) = Some W_adler32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb4 : decode_any W_adler32_z_xb4 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb8 = adler32_z+0xb8: 00c56463 *)
Definition W_adler32_z_xb8 : bv 32 := 0x00c56463.
Lemma F_adler32_z_xb8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xb8)%Z) (bv 64)) : word) = Some W_adler32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb8 : decode_any W_adler32_z_xb8 = Some (Branch BC_LTU 10 12 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xbc = adler32_z+0xbc: 00060513 *)
Definition W_adler32_z_xbc : bv 32 := 0x00060513.
Lemma F_adler32_z_xbc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xbc)%Z) (bv 64)) : word) = Some W_adler32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xbc : decode_any W_adler32_z_xbc = Some (OpImm ALU_ADD 10 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc0 = adler32_z+0xc0: 00b50533 *)
Definition W_adler32_z_xc0 : bv 32 := 0x00b50533.
Lemma F_adler32_z_xc0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xc0)%Z) (bv 64)) : word) = Some W_adler32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc0 : decode_any W_adler32_z_xc0 = Some (Op ALU_ADD 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc4 = adler32_z+0xc4:          *)
Definition W_adler32_z_xc4 : bv 32 := 0x00150513.
Lemma F_adler32_z_xc4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xc4)%Z) (bv 64)) : word) = Some W_adler32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc4 : decode_any W_adler32_z_xc4 = Some (OpImm ALU_ADD 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc8 = adler32_z+0xc8: fff00613 *)
Definition W_adler32_z_xc8 : bv 32 := 0xfff00613.
Lemma F_adler32_z_xc8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xc8)%Z) (bv 64)) : word) = Some W_adler32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc8 : decode_any W_adler32_z_xc8 = Some (OpImm ALU_ADD 12 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xcc = adler32_z+0xcc: 46c58063 *)
Definition W_adler32_z_xcc : bv 32 := 0x46c58063.
Lemma F_adler32_z_xcc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xcc)%Z) (bv 64)) : word) = Some W_adler32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xcc : decode_any W_adler32_z_xcc = Some (Branch BC_EQ 11 12 1120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd0 = adler32_z+0xd0: 0005c783 *)
Definition W_adler32_z_xd0 : bv 32 := 0x0005c783.
Lemma F_adler32_z_xd0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xd0)%Z) (bv 64)) : word) = Some W_adler32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd0 : decode_any W_adler32_z_xd0 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd4 = adler32_z+0xd4:          *)
Definition W_adler32_z_xd4 : bv 32 := 0x00158813.
Lemma F_adler32_z_xd4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xd4)%Z) (bv 64)) : word) = Some W_adler32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd4 : decode_any W_adler32_z_xd4 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd8 = adler32_z+0xd8: 00f70733 *)
Definition W_adler32_z_xd8 : bv 32 := 0x00f70733.
Lemma F_adler32_z_xd8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xd8)%Z) (bv 64)) : word) = Some W_adler32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd8 : decode_any W_adler32_z_xd8 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xdc = adler32_z+0xdc: 00d706b3 *)
Definition W_adler32_z_xdc : bv 32 := 0x00d706b3.
Lemma F_adler32_z_xdc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xdc)%Z) (bv 64)) : word) = Some W_adler32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xdc : decode_any W_adler32_z_xdc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe0 = adler32_z+0xe0:          *)
Definition W_adler32_z_xe0 : bv 32 := 0x00080593.
Lemma F_adler32_z_xe0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xe0)%Z) (bv 64)) : word) = Some W_adler32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe0 : decode_any W_adler32_z_xe0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe4 = adler32_z+0xe4: fea814e3 *)
Definition W_adler32_z_xe4 : bv 32 := 0xfea814e3.
Lemma F_adler32_z_xe4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xe4)%Z) (bv 64)) : word) = Some W_adler32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe4 : decode_any W_adler32_z_xe4 = Some (Branch BC_NE 16 10 8168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe8 = adler32_z+0xe8: 00010537 *)
Definition W_adler32_z_xe8 : bv 32 := 0x00010537.
Lemma F_adler32_z_xe8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xe8)%Z) (bv 64)) : word) = Some W_adler32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe8 : decode_any W_adler32_z_xe8 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xec = adler32_z+0xec: ffff05b7 *)
Definition W_adler32_z_xec : bv 32 := 0xffff05b7.
Lemma F_adler32_z_xec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xec)%Z) (bv 64)) : word) = Some W_adler32_z_xec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xec : decode_any W_adler32_z_xec = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf0 = adler32_z+0xf0: ffff5617 *)
Definition W_adler32_z_xf0 : bv 32 := 0xffff6617.
Lemma F_adler32_z_xf0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xf0)%Z) (bv 64)) : word) = Some W_adler32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf0 : decode_any W_adler32_z_xf0 = Some (Auipc 12 1048566, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf4 = adler32_z+0xf4: ff05079b *)
Definition W_adler32_z_xf4 : bv 32 := 0xff05079b.
Lemma F_adler32_z_xf4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xf4)%Z) (bv 64)) : word) = Some W_adler32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf4 : decode_any W_adler32_z_xf4 = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf8 = adler32_z+0xf8: 00f5859b *)
Definition W_adler32_z_xf8 : bv 32 := 0x00f5859b.
Lemma F_adler32_z_xf8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xf8)%Z) (bv 64)) : word) = Some W_adler32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf8 : decode_any W_adler32_z_xf8 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xfc = adler32_z+0xfc:          *)
Definition W_adler32_z_xfc : bv 32 := 0x8b863603.
Lemma F_adler32_z_xfc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0xfc)%Z) (bv 64)) : word) = Some W_adler32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xfc : decode_any W_adler32_z_xfc = Some (Load SZ8 true 12 12 2232, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x100 = adler32_z+0x100: 00e7b7b3 *)
Definition W_adler32_z_x100 : bv 32 := 0x00e7b7b3.
Lemma F_adler32_z_x100 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x100)%Z) (bv 64)) : word) = Some W_adler32_z_x100.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x100 : decode_any W_adler32_z_x100 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x104 = adler32_z+0x104: 40f007b3 *)
Definition W_adler32_z_x104 : bv 32 := 0x40f007b3.
Lemma F_adler32_z_x104 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x104)%Z) (bv 64)) : word) = Some W_adler32_z_x104.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x104 : decode_any W_adler32_z_x104 = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x108 = adler32_z+0x108: 00b7f5b3 *)
Definition W_adler32_z_x108 : bv 32 := 0x00b7f5b3.
Lemma F_adler32_z_x108 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x108)%Z) (bv 64)) : word) = Some W_adler32_z_x108.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x108 : decode_any W_adler32_z_x108 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10c = adler32_z+0x10c: 00b705b3 *)
Definition W_adler32_z_x10c : bv 32 := 0x00b705b3.
Lemma F_adler32_z_x10c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x10c)%Z) (bv 64)) : word) = Some W_adler32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10c : decode_any W_adler32_z_x10c = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x110 = adler32_z+0x110: 02c6b633 *)
Definition W_adler32_z_x110 : bv 32 := 0x02c6b633.
Lemma F_adler32_z_x110 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x110)%Z) (bv 64)) : word) = Some W_adler32_z_x110.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x110 : decode_any W_adler32_z_x110 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x114 = adler32_z+0x114: 40c68733 *)
Definition W_adler32_z_x114 : bv 32 := 0x40c68733.
Lemma F_adler32_z_x114 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x114)%Z) (bv 64)) : word) = Some W_adler32_z_x114.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x114 : decode_any W_adler32_z_x114 = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x118 = adler32_z+0x118:          *)
Definition W_adler32_z_x118 : bv 32 := 0x00175713.
Lemma F_adler32_z_x118 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x118)%Z) (bv 64)) : word) = Some W_adler32_z_x118.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x118 : decode_any W_adler32_z_x118 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x11c = adler32_z+0x11c: 00c70633 *)
Definition W_adler32_z_x11c : bv 32 := 0x00c70633.
Lemma F_adler32_z_x11c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x11c)%Z) (bv 64)) : word) = Some W_adler32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x11c : decode_any W_adler32_z_x11c = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x120 = adler32_z+0x120: 00f65613 *)
Definition W_adler32_z_x120 : bv 32 := 0x00f65613.
Lemma F_adler32_z_x120 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x120)%Z) (bv 64)) : word) = Some W_adler32_z_x120.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x120 : decode_any W_adler32_z_x120 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x124 = adler32_z+0x124: ff15051b *)
Definition W_adler32_z_x124 : bv 32 := 0xff15051b.
Lemma F_adler32_z_x124 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x124)%Z) (bv 64)) : word) = Some W_adler32_z_x124.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x124 : decode_any W_adler32_z_x124 = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x128 = adler32_z+0x128: 02a60533 *)
Definition W_adler32_z_x128 : bv 32 := 0x02a60533.
Lemma F_adler32_z_x128 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x128)%Z) (bv 64)) : word) = Some W_adler32_z_x128.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x128 : decode_any W_adler32_z_x128 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x12c = adler32_z+0x12c: 40a686b3 *)
Definition W_adler32_z_x12c : bv 32 := 0x40a686b3.
Lemma F_adler32_z_x12c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x12c)%Z) (bv 64)) : word) = Some W_adler32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x12c : decode_any W_adler32_z_x12c = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x130 = adler32_z+0x130:          *)
Definition W_adler32_z_x130 : bv 32 := 0x01069513.
Lemma F_adler32_z_x130 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x130)%Z) (bv 64)) : word) = Some W_adler32_z_x130.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x130 : decode_any W_adler32_z_x130 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x134 = adler32_z+0x134: 00b56533 *)
Definition W_adler32_z_x134 : bv 32 := 0x00b56533.
Lemma F_adler32_z_x134 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x134)%Z) (bv 64)) : word) = Some W_adler32_z_x134.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x134 : decode_any W_adler32_z_x134 = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x138 = adler32_z+0x138: 3b80006f *)
Definition W_adler32_z_x138 : bv 32 := 0x3b80006f.
Lemma F_adler32_z_x138 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x138)%Z) (bv 64)) : word) = Some W_adler32_z_x138.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x138 : decode_any W_adler32_z_x138 = Some (Jal 0 952, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x13c = adler32_z+0x13c:          *)
Definition W_adler32_z_x13c : bv 32 := 0x00465513.
Lemma F_adler32_z_x13c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x13c)%Z) (bv 64)) : word) = Some W_adler32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x13c : decode_any W_adler32_z_x13c = Some (ShiftImm ALU_SRL 10 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x140 = adler32_z+0x140: 15b00793 *)
Definition W_adler32_z_x140 : bv 32 := 0x15b00793.
Lemma F_adler32_z_x140 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x140)%Z) (bv 64)) : word) = Some W_adler32_z_x140.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x140 : decode_any W_adler32_z_x140 = Some (OpImm ALU_ADD 15 0 347, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x144 = adler32_z+0x144: 1ef56063 *)
Definition W_adler32_z_x144 : bv 32 := 0x1ef56063.
Lemma F_adler32_z_x144 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x144)%Z) (bv 64)) : word) = Some W_adler32_z_x144.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x144 : decode_any W_adler32_z_x144 = Some (Branch BC_LTU 10 15 480, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x148 = adler32_z+0x148: fffffab7 *)
Definition W_adler32_z_x148 : bv 32 := 0xfffffab7.
Lemma F_adler32_z_x148 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x148)%Z) (bv 64)) : word) = Some W_adler32_z_x148.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x148 : decode_any W_adler32_z_x148 = Some (Lui 21 1048575, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14c = adler32_z+0x14c: 00001b37 *)
Definition W_adler32_z_x14c : bv 32 := 0x00001b37.
Lemma F_adler32_z_x14c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x14c)%Z) (bv 64)) : word) = Some W_adler32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14c : decode_any W_adler32_z_x14c = Some (Lui 22 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x150 = adler32_z+0x150: fff00513 *)
Definition W_adler32_z_x150 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x150 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x150)%Z) (bv 64)) : word) = Some W_adler32_z_x150.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x150 : decode_any W_adler32_z_x150 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x154 = adler32_z+0x154: ffd00793 *)
Definition W_adler32_z_x154 : bv 32 := 0xffd00793.
Lemma F_adler32_z_x154 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x154)%Z) (bv 64)) : word) = Some W_adler32_z_x154.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x154 : decode_any W_adler32_z_x154 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x158 = adler32_z+0x158: ffc00813 *)
Definition W_adler32_z_x158 : bv 32 := 0xffc00813.
Lemma F_adler32_z_x158 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x158)%Z) (bv 64)) : word) = Some W_adler32_z_x158.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x158 : decode_any W_adler32_z_x158 = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x15c = adler32_z+0x15c: ffb00893 *)
Definition W_adler32_z_x15c : bv 32 := 0xffb00893.
Lemma F_adler32_z_x15c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x15c)%Z) (bv 64)) : word) = Some W_adler32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x15c : decode_any W_adler32_z_x15c = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x160 = adler32_z+0x160: ffa00293 *)
Definition W_adler32_z_x160 : bv 32 := 0xffa00293.
Lemma F_adler32_z_x160 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x160)%Z) (bv 64)) : word) = Some W_adler32_z_x160.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x160 : decode_any W_adler32_z_x160 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x164 = adler32_z+0x164: ff900313 *)
Definition W_adler32_z_x164 : bv 32 := 0xff900313.
Lemma F_adler32_z_x164 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x164)%Z) (bv 64)) : word) = Some W_adler32_z_x164.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x164 : decode_any W_adler32_z_x164 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x168 = adler32_z+0x168: ff800393 *)
Definition W_adler32_z_x168 : bv 32 := 0xff800393.
Lemma F_adler32_z_x168 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x168)%Z) (bv 64)) : word) = Some W_adler32_z_x168.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x168 : decode_any W_adler32_z_x168 = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x16c = adler32_z+0x16c: ff700e13 *)
Definition W_adler32_z_x16c : bv 32 := 0xff700e13.
Lemma F_adler32_z_x16c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x16c)%Z) (bv 64)) : word) = Some W_adler32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x16c : decode_any W_adler32_z_x16c = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x170 = adler32_z+0x170: ff600e93 *)
Definition W_adler32_z_x170 : bv 32 := 0xff600e93.
Lemma F_adler32_z_x170 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x170)%Z) (bv 64)) : word) = Some W_adler32_z_x170.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x170 : decode_any W_adler32_z_x170 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x174 = adler32_z+0x174: ff500f13 *)
Definition W_adler32_z_x174 : bv 32 := 0xff500f13.
Lemma F_adler32_z_x174 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x174)%Z) (bv 64)) : word) = Some W_adler32_z_x174.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x174 : decode_any W_adler32_z_x174 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x178 = adler32_z+0x178: ff400f93 *)
Definition W_adler32_z_x178 : bv 32 := 0xff400f93.
Lemma F_adler32_z_x178 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x178)%Z) (bv 64)) : word) = Some W_adler32_z_x178.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x178 : decode_any W_adler32_z_x178 = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x17c = adler32_z+0x17c: ff300413 *)
Definition W_adler32_z_x17c : bv 32 := 0xff300413.
Lemma F_adler32_z_x17c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x17c)%Z) (bv 64)) : word) = Some W_adler32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x17c : decode_any W_adler32_z_x17c = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x180 = adler32_z+0x180: ff200493 *)
Definition W_adler32_z_x180 : bv 32 := 0xff200493.
Lemma F_adler32_z_x180 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x180)%Z) (bv 64)) : word) = Some W_adler32_z_x180.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x180 : decode_any W_adler32_z_x180 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x184 = adler32_z+0x184: ff100913 *)
Definition W_adler32_z_x184 : bv 32 := 0xff100913.
Lemma F_adler32_z_x184 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x184)%Z) (bv 64)) : word) = Some W_adler32_z_x184.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x184 : decode_any W_adler32_z_x184 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x188 = adler32_z+0x188: ff000993 *)
Definition W_adler32_z_x188 : bv 32 := 0xff000993.
Lemma F_adler32_z_x188 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x188)%Z) (bv 64)) : word) = Some W_adler32_z_x188.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x188 : decode_any W_adler32_z_x188 = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18c = adler32_z+0x18c: fef00a13 *)
Definition W_adler32_z_x18c : bv 32 := 0xfef00a13.
Lemma F_adler32_z_x18c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x18c)%Z) (bv 64)) : word) = Some W_adler32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18c : decode_any W_adler32_z_x18c = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x190 = adler32_z+0x190: ffff5b97 *)
Definition W_adler32_z_x190 : bv 32 := 0xffff6b97.
Lemma F_adler32_z_x190 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x190)%Z) (bv 64)) : word) = Some W_adler32_z_x190.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x190 : decode_any W_adler32_z_x190 = Some (Auipc 23 1048566, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x194 = adler32_z+0x194: a50a8a9b *)
Definition W_adler32_z_x194 : bv 32 := 0xa50a8a9b.
Lemma F_adler32_z_x194 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x194)%Z) (bv 64)) : word) = Some W_adler32_z_x194.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x194 : decode_any W_adler32_z_x194 = Some (OpImm32 21 21 2640, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x198 = adler32_z+0x198:          *)
Definition W_adler32_z_x198 : bv 32 := 0x01513823.
Lemma F_adler32_z_x198 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x198)%Z) (bv 64)) : word) = Some W_adler32_z_x198.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x198 : decode_any W_adler32_z_x198 = Some (Store SZ8 2 21 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x19c = adler32_z+0x19c: 5b0b0a9b *)
Definition W_adler32_z_x19c : bv 32 := 0x5b0b0a9b.
Lemma F_adler32_z_x19c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x19c)%Z) (bv 64)) : word) = Some W_adler32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x19c : decode_any W_adler32_z_x19c = Some (OpImm32 21 22 1456, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a0 = adler32_z+0x1a0:          *)
Definition W_adler32_z_x1a0 : bv 32 := 0x01513423.
Lemma F_adler32_z_x1a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1a0)%Z) (bv 64)) : word) = Some W_adler32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a0 : decode_any W_adler32_z_x1a0 = Some (Store SZ8 2 21 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a4 = adler32_z+0x1a4: fd0bbb83 *)
Definition W_adler32_z_x1a4 : bv 32 := 0x818bbb83.
Lemma F_adler32_z_x1a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1a4)%Z) (bv 64)) : word) = Some W_adler32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a4 : decode_any W_adler32_z_x1a4 = Some (Load SZ8 true 23 23 2072, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a8 = adler32_z+0x1a8: 00010c37 *)
Definition W_adler32_z_x1a8 : bv 32 := 0x00010c37.
Lemma F_adler32_z_x1a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1a8)%Z) (bv 64)) : word) = Some W_adler32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a8 : decode_any W_adler32_z_x1a8 = Some (Lui 24 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ac = adler32_z+0x1ac: ff1c0c1b *)
Definition W_adler32_z_x1ac : bv 32 := 0xff1c0c1b.
Lemma F_adler32_z_x1ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1ac)%Z) (bv 64)) : word) = Some W_adler32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ac : decode_any W_adler32_z_x1ac = Some (OpImm32 24 24 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b0 = adler32_z+0x1b0: 00058d13 *)
Definition W_adler32_z_x1b0 : bv 32 := 0x00058d13.
Lemma F_adler32_z_x1b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1b0)%Z) (bv 64)) : word) = Some W_adler32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b0 : decode_any W_adler32_z_x1b0 = Some (OpImm ALU_ADD 26 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b4 = adler32_z+0x1b4:          *)
Definition W_adler32_z_x1b4 : bv 32 := 0x01013583.
Lemma F_adler32_z_x1b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1b4)%Z) (bv 64)) : word) = Some W_adler32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b4 : decode_any W_adler32_z_x1b4 = Some (Load SZ8 true 11 2 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b8 = adler32_z+0x1b8: 00b60633 *)
Definition W_adler32_z_x1b8 : bv 32 := 0x00b60633.
Lemma F_adler32_z_x1b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1b8)%Z) (bv 64)) : word) = Some W_adler32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b8 : decode_any W_adler32_z_x1b8 = Some (Op ALU_ADD 12 12 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1bc = adler32_z+0x1bc:          *)
Definition W_adler32_z_x1bc : bv 32 := 0x00813583.
Lemma F_adler32_z_x1bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1bc)%Z) (bv 64)) : word) = Some W_adler32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1bc : decode_any W_adler32_z_x1bc = Some (Load SZ8 true 11 2 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c0 = adler32_z+0x1c0: 00bd05b3 *)
Definition W_adler32_z_x1c0 : bv 32 := 0x00bd05b3.
Lemma F_adler32_z_x1c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1c0)%Z) (bv 64)) : word) = Some W_adler32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c0 : decode_any W_adler32_z_x1c0 = Some (Op ALU_ADD 11 26 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c4 = adler32_z+0x1c4: ea500d93 *)
Definition W_adler32_z_x1c4 : bv 32 := 0xea500d93.
Lemma F_adler32_z_x1c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1c4)%Z) (bv 64)) : word) = Some W_adler32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c4 : decode_any W_adler32_z_x1c4 = Some (OpImm ALU_ADD 27 0 3749, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c8 = adler32_z+0x1c8: 36ad0263 *)
Definition W_adler32_z_x1c8 : bv 32 := 0x36ad0263.
Lemma F_adler32_z_x1c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1c8)%Z) (bv 64)) : word) = Some W_adler32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c8 : decode_any W_adler32_z_x1c8 = Some (Branch BC_EQ 26 10 868, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1cc = adler32_z+0x1cc: 37a7e063 *)
Definition W_adler32_z_x1cc : bv 32 := 0x37a7e063.
Lemma F_adler32_z_x1cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1cc)%Z) (bv 64)) : word) = Some W_adler32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1cc : decode_any W_adler32_z_x1cc = Some (Branch BC_LTU 15 26 864, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d0 = adler32_z+0x1d0: 35a86e63 *)
Definition W_adler32_z_x1d0 : bv 32 := 0x35a86e63.
Lemma F_adler32_z_x1d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1d0)%Z) (bv 64)) : word) = Some W_adler32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d0 : decode_any W_adler32_z_x1d0 = Some (Branch BC_LTU 16 26 860, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d4 = adler32_z+0x1d4: 35a8ec63 *)
Definition W_adler32_z_x1d4 : bv 32 := 0x35a8ec63.
Lemma F_adler32_z_x1d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1d4)%Z) (bv 64)) : word) = Some W_adler32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d4 : decode_any W_adler32_z_x1d4 = Some (Branch BC_LTU 17 26 856, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d8 = adler32_z+0x1d8: 35a2ea63 *)
Definition W_adler32_z_x1d8 : bv 32 := 0x35a2ea63.
Lemma F_adler32_z_x1d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1d8)%Z) (bv 64)) : word) = Some W_adler32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d8 : decode_any W_adler32_z_x1d8 = Some (Branch BC_LTU 5 26 852, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1dc = adler32_z+0x1dc: 35a36863 *)
Definition W_adler32_z_x1dc : bv 32 := 0x35a36863.
Lemma F_adler32_z_x1dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1dc)%Z) (bv 64)) : word) = Some W_adler32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1dc : decode_any W_adler32_z_x1dc = Some (Branch BC_LTU 6 26 848, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e0 = adler32_z+0x1e0: 35a3e663 *)
Definition W_adler32_z_x1e0 : bv 32 := 0x35a3e663.
Lemma F_adler32_z_x1e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1e0)%Z) (bv 64)) : word) = Some W_adler32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e0 : decode_any W_adler32_z_x1e0 = Some (Branch BC_LTU 7 26 844, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e4 = adler32_z+0x1e4: 35ae6463 *)
Definition W_adler32_z_x1e4 : bv 32 := 0x35ae6463.
Lemma F_adler32_z_x1e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1e4)%Z) (bv 64)) : word) = Some W_adler32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e4 : decode_any W_adler32_z_x1e4 = Some (Branch BC_LTU 28 26 840, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e8 = adler32_z+0x1e8: 35aee263 *)
Definition W_adler32_z_x1e8 : bv 32 := 0x35aee263.
Lemma F_adler32_z_x1e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1e8)%Z) (bv 64)) : word) = Some W_adler32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e8 : decode_any W_adler32_z_x1e8 = Some (Branch BC_LTU 29 26 836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ec = adler32_z+0x1ec: 35af6063 *)
Definition W_adler32_z_x1ec : bv 32 := 0x35af6063.
Lemma F_adler32_z_x1ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1ec)%Z) (bv 64)) : word) = Some W_adler32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ec : decode_any W_adler32_z_x1ec = Some (Branch BC_LTU 30 26 832, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f0 = adler32_z+0x1f0: 33afee63 *)
Definition W_adler32_z_x1f0 : bv 32 := 0x33afee63.
Lemma F_adler32_z_x1f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1f0)%Z) (bv 64)) : word) = Some W_adler32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f0 : decode_any W_adler32_z_x1f0 = Some (Branch BC_LTU 31 26 828, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f4 = adler32_z+0x1f4: 33a46c63 *)
Definition W_adler32_z_x1f4 : bv 32 := 0x33a46c63.
Lemma F_adler32_z_x1f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1f4)%Z) (bv 64)) : word) = Some W_adler32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f4 : decode_any W_adler32_z_x1f4 = Some (Branch BC_LTU 8 26 824, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f8 = adler32_z+0x1f8: 33a4ea63 *)
Definition W_adler32_z_x1f8 : bv 32 := 0x33a4ea63.
Lemma F_adler32_z_x1f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1f8)%Z) (bv 64)) : word) = Some W_adler32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f8 : decode_any W_adler32_z_x1f8 = Some (Branch BC_LTU 9 26 820, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1fc = adler32_z+0x1fc: 33a96863 *)
Definition W_adler32_z_x1fc : bv 32 := 0x33a96863.
Lemma F_adler32_z_x1fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x1fc)%Z) (bv 64)) : word) = Some W_adler32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1fc : decode_any W_adler32_z_x1fc = Some (Branch BC_LTU 18 26 816, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x200 = adler32_z+0x200: 33a9e663 *)
Definition W_adler32_z_x200 : bv 32 := 0x33a9e663.
Lemma F_adler32_z_x200 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x200)%Z) (bv 64)) : word) = Some W_adler32_z_x200.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x200 : decode_any W_adler32_z_x200 = Some (Branch BC_LTU 19 26 812, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x204 = adler32_z+0x204: 33aa6463 *)
Definition W_adler32_z_x204 : bv 32 := 0x33aa6463.
Lemma F_adler32_z_x204 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x204)%Z) (bv 64)) : word) = Some W_adler32_z_x204.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x204 : decode_any W_adler32_z_x204 = Some (Branch BC_LTU 20 26 808, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x208 = adler32_z+0x208: 000d4083 *)
Definition W_adler32_z_x208 : bv 32 := 0x000d4083.
Lemma F_adler32_z_x208 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x208)%Z) (bv 64)) : word) = Some W_adler32_z_x208.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x208 : decode_any W_adler32_z_x208 = Some (Load SZ1 false 1 26 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20c = adler32_z+0x20c: 001d4c83 *)
Definition W_adler32_z_x20c : bv 32 := 0x001d4c83.
Lemma F_adler32_z_x20c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x20c)%Z) (bv 64)) : word) = Some W_adler32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20c : decode_any W_adler32_z_x20c = Some (Load SZ1 false 25 26 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x210 = adler32_z+0x210: 002d4a83 *)
Definition W_adler32_z_x210 : bv 32 := 0x002d4a83.
Lemma F_adler32_z_x210 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x210)%Z) (bv 64)) : word) = Some W_adler32_z_x210.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x210 : decode_any W_adler32_z_x210 = Some (Load SZ1 false 21 26 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x214 = adler32_z+0x214: 003d4b03 *)
Definition W_adler32_z_x214 : bv 32 := 0x003d4b03.
Lemma F_adler32_z_x214 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x214)%Z) (bv 64)) : word) = Some W_adler32_z_x214.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x214 : decode_any W_adler32_z_x214 = Some (Load SZ1 false 22 26 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x218 = adler32_z+0x218:          *)
Definition W_adler32_z_x218 : bv 32 := 0x00170733.
Lemma F_adler32_z_x218 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x218)%Z) (bv 64)) : word) = Some W_adler32_z_x218.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x218 : decode_any W_adler32_z_x218 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x21c = adler32_z+0x21c: 00d706b3 *)
Definition W_adler32_z_x21c : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x21c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x21c)%Z) (bv 64)) : word) = Some W_adler32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x21c : decode_any W_adler32_z_x21c = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x220 = adler32_z+0x220:          *)
Definition W_adler32_z_x220 : bv 32 := 0x01970733.
Lemma F_adler32_z_x220 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x220)%Z) (bv 64)) : word) = Some W_adler32_z_x220.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x220 : decode_any W_adler32_z_x220 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x224 = adler32_z+0x224: 00e686b3 *)
Definition W_adler32_z_x224 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x224 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x224)%Z) (bv 64)) : word) = Some W_adler32_z_x224.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x224 : decode_any W_adler32_z_x224 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x228 = adler32_z+0x228:          *)
Definition W_adler32_z_x228 : bv 32 := 0x01570733.
Lemma F_adler32_z_x228 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x228)%Z) (bv 64)) : word) = Some W_adler32_z_x228.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x228 : decode_any W_adler32_z_x228 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x22c = adler32_z+0x22c: 00e686b3 *)
Definition W_adler32_z_x22c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x22c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x22c)%Z) (bv 64)) : word) = Some W_adler32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x22c : decode_any W_adler32_z_x22c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x230 = adler32_z+0x230:          *)
Definition W_adler32_z_x230 : bv 32 := 0x01670733.
Lemma F_adler32_z_x230 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x230)%Z) (bv 64)) : word) = Some W_adler32_z_x230.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x230 : decode_any W_adler32_z_x230 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x234 = adler32_z+0x234: 004d4a83 *)
Definition W_adler32_z_x234 : bv 32 := 0x004d4a83.
Lemma F_adler32_z_x234 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x234)%Z) (bv 64)) : word) = Some W_adler32_z_x234.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x234 : decode_any W_adler32_z_x234 = Some (Load SZ1 false 21 26 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x238 = adler32_z+0x238: 005d4b03 *)
Definition W_adler32_z_x238 : bv 32 := 0x005d4b03.
Lemma F_adler32_z_x238 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x238)%Z) (bv 64)) : word) = Some W_adler32_z_x238.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x238 : decode_any W_adler32_z_x238 = Some (Load SZ1 false 22 26 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x23c = adler32_z+0x23c: 006d4c83 *)
Definition W_adler32_z_x23c : bv 32 := 0x006d4c83.
Lemma F_adler32_z_x23c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x23c)%Z) (bv 64)) : word) = Some W_adler32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x23c : decode_any W_adler32_z_x23c = Some (Load SZ1 false 25 26 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x240 = adler32_z+0x240: 007d4083 *)
Definition W_adler32_z_x240 : bv 32 := 0x007d4083.
Lemma F_adler32_z_x240 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x240)%Z) (bv 64)) : word) = Some W_adler32_z_x240.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x240 : decode_any W_adler32_z_x240 = Some (Load SZ1 false 1 26 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x244 = adler32_z+0x244: 00e686b3 *)
Definition W_adler32_z_x244 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x244 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x244)%Z) (bv 64)) : word) = Some W_adler32_z_x244.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x244 : decode_any W_adler32_z_x244 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x248 = adler32_z+0x248:          *)
Definition W_adler32_z_x248 : bv 32 := 0x01570733.
Lemma F_adler32_z_x248 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x248)%Z) (bv 64)) : word) = Some W_adler32_z_x248.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x248 : decode_any W_adler32_z_x248 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24c = adler32_z+0x24c: 00e686b3 *)
Definition W_adler32_z_x24c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x24c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x24c)%Z) (bv 64)) : word) = Some W_adler32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24c : decode_any W_adler32_z_x24c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x250 = adler32_z+0x250:          *)
Definition W_adler32_z_x250 : bv 32 := 0x01670733.
Lemma F_adler32_z_x250 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x250)%Z) (bv 64)) : word) = Some W_adler32_z_x250.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x250 : decode_any W_adler32_z_x250 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x254 = adler32_z+0x254: 00e686b3 *)
Definition W_adler32_z_x254 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x254 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x254)%Z) (bv 64)) : word) = Some W_adler32_z_x254.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x254 : decode_any W_adler32_z_x254 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x258 = adler32_z+0x258:          *)
Definition W_adler32_z_x258 : bv 32 := 0x01970733.
Lemma F_adler32_z_x258 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x258)%Z) (bv 64)) : word) = Some W_adler32_z_x258.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x258 : decode_any W_adler32_z_x258 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x25c = adler32_z+0x25c: 00e686b3 *)
Definition W_adler32_z_x25c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x25c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x25c)%Z) (bv 64)) : word) = Some W_adler32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x25c : decode_any W_adler32_z_x25c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x260 = adler32_z+0x260:          *)
Definition W_adler32_z_x260 : bv 32 := 0x00170733.
Lemma F_adler32_z_x260 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x260)%Z) (bv 64)) : word) = Some W_adler32_z_x260.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x260 : decode_any W_adler32_z_x260 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x264 = adler32_z+0x264: 008d4a83 *)
Definition W_adler32_z_x264 : bv 32 := 0x008d4a83.
Lemma F_adler32_z_x264 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x264)%Z) (bv 64)) : word) = Some W_adler32_z_x264.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x264 : decode_any W_adler32_z_x264 = Some (Load SZ1 false 21 26 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x268 = adler32_z+0x268: 009d4b03 *)
Definition W_adler32_z_x268 : bv 32 := 0x009d4b03.
Lemma F_adler32_z_x268 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x268)%Z) (bv 64)) : word) = Some W_adler32_z_x268.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x268 : decode_any W_adler32_z_x268 = Some (Load SZ1 false 22 26 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x26c = adler32_z+0x26c: 00ad4c83 *)
Definition W_adler32_z_x26c : bv 32 := 0x00ad4c83.
Lemma F_adler32_z_x26c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x26c)%Z) (bv 64)) : word) = Some W_adler32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x26c : decode_any W_adler32_z_x26c = Some (Load SZ1 false 25 26 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x270 = adler32_z+0x270: 00bd4083 *)
Definition W_adler32_z_x270 : bv 32 := 0x00bd4083.
Lemma F_adler32_z_x270 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x270)%Z) (bv 64)) : word) = Some W_adler32_z_x270.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x270 : decode_any W_adler32_z_x270 = Some (Load SZ1 false 1 26 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x274 = adler32_z+0x274: 00e686b3 *)
Definition W_adler32_z_x274 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x274 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x274)%Z) (bv 64)) : word) = Some W_adler32_z_x274.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x274 : decode_any W_adler32_z_x274 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x278 = adler32_z+0x278:          *)
Definition W_adler32_z_x278 : bv 32 := 0x01570733.
Lemma F_adler32_z_x278 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x278)%Z) (bv 64)) : word) = Some W_adler32_z_x278.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x278 : decode_any W_adler32_z_x278 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x27c = adler32_z+0x27c: 00e686b3 *)
Definition W_adler32_z_x27c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x27c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x27c)%Z) (bv 64)) : word) = Some W_adler32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x27c : decode_any W_adler32_z_x27c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x280 = adler32_z+0x280:          *)
Definition W_adler32_z_x280 : bv 32 := 0x01670733.
Lemma F_adler32_z_x280 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x280)%Z) (bv 64)) : word) = Some W_adler32_z_x280.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x280 : decode_any W_adler32_z_x280 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x284 = adler32_z+0x284: 00e686b3 *)
Definition W_adler32_z_x284 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x284 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x284)%Z) (bv 64)) : word) = Some W_adler32_z_x284.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x284 : decode_any W_adler32_z_x284 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x288 = adler32_z+0x288:          *)
Definition W_adler32_z_x288 : bv 32 := 0x01970733.
Lemma F_adler32_z_x288 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x288)%Z) (bv 64)) : word) = Some W_adler32_z_x288.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x288 : decode_any W_adler32_z_x288 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28c = adler32_z+0x28c: 00e686b3 *)
Definition W_adler32_z_x28c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x28c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x28c)%Z) (bv 64)) : word) = Some W_adler32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28c : decode_any W_adler32_z_x28c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x290 = adler32_z+0x290:          *)
Definition W_adler32_z_x290 : bv 32 := 0x00170733.
Lemma F_adler32_z_x290 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x290)%Z) (bv 64)) : word) = Some W_adler32_z_x290.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x290 : decode_any W_adler32_z_x290 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x294 = adler32_z+0x294: 00cd4a83 *)
Definition W_adler32_z_x294 : bv 32 := 0x00cd4a83.
Lemma F_adler32_z_x294 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x294)%Z) (bv 64)) : word) = Some W_adler32_z_x294.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x294 : decode_any W_adler32_z_x294 = Some (Load SZ1 false 21 26 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x298 = adler32_z+0x298: 00dd4b03 *)
Definition W_adler32_z_x298 : bv 32 := 0x00dd4b03.
Lemma F_adler32_z_x298 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x298)%Z) (bv 64)) : word) = Some W_adler32_z_x298.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x298 : decode_any W_adler32_z_x298 = Some (Load SZ1 false 22 26 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x29c = adler32_z+0x29c: 00ed4c83 *)
Definition W_adler32_z_x29c : bv 32 := 0x00ed4c83.
Lemma F_adler32_z_x29c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x29c)%Z) (bv 64)) : word) = Some W_adler32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x29c : decode_any W_adler32_z_x29c = Some (Load SZ1 false 25 26 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a0 = adler32_z+0x2a0: 00fd4083 *)
Definition W_adler32_z_x2a0 : bv 32 := 0x00fd4083.
Lemma F_adler32_z_x2a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2a0)%Z) (bv 64)) : word) = Some W_adler32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a0 : decode_any W_adler32_z_x2a0 = Some (Load SZ1 false 1 26 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a4 = adler32_z+0x2a4: 00e686b3 *)
Definition W_adler32_z_x2a4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2a4)%Z) (bv 64)) : word) = Some W_adler32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a4 : decode_any W_adler32_z_x2a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a8 = adler32_z+0x2a8:          *)
Definition W_adler32_z_x2a8 : bv 32 := 0x01570733.
Lemma F_adler32_z_x2a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2a8)%Z) (bv 64)) : word) = Some W_adler32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a8 : decode_any W_adler32_z_x2a8 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ac = adler32_z+0x2ac: 00e686b3 *)
Definition W_adler32_z_x2ac : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2ac)%Z) (bv 64)) : word) = Some W_adler32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ac : decode_any W_adler32_z_x2ac = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b0 = adler32_z+0x2b0:          *)
Definition W_adler32_z_x2b0 : bv 32 := 0x01670733.
Lemma F_adler32_z_x2b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2b0)%Z) (bv 64)) : word) = Some W_adler32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b0 : decode_any W_adler32_z_x2b0 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b4 = adler32_z+0x2b4: 00e686b3 *)
Definition W_adler32_z_x2b4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2b4)%Z) (bv 64)) : word) = Some W_adler32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b4 : decode_any W_adler32_z_x2b4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b8 = adler32_z+0x2b8:          *)
Definition W_adler32_z_x2b8 : bv 32 := 0x01970733.
Lemma F_adler32_z_x2b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2b8)%Z) (bv 64)) : word) = Some W_adler32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b8 : decode_any W_adler32_z_x2b8 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2bc = adler32_z+0x2bc: 001d8d9b *)
Definition W_adler32_z_x2bc : bv 32 := 0x001d8d9b.
Lemma F_adler32_z_x2bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2bc)%Z) (bv 64)) : word) = Some W_adler32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2bc : decode_any W_adler32_z_x2bc = Some (OpImm32 27 27 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c0 = adler32_z+0x2c0: 00e686b3 *)
Definition W_adler32_z_x2c0 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2c0)%Z) (bv 64)) : word) = Some W_adler32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c0 : decode_any W_adler32_z_x2c0 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c4 = adler32_z+0x2c4:          *)
Definition W_adler32_z_x2c4 : bv 32 := 0x00170733.
Lemma F_adler32_z_x2c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2c4)%Z) (bv 64)) : word) = Some W_adler32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c4 : decode_any W_adler32_z_x2c4 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c8 = adler32_z+0x2c8: 00e686b3 *)
Definition W_adler32_z_x2c8 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2c8)%Z) (bv 64)) : word) = Some W_adler32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c8 : decode_any W_adler32_z_x2c8 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2cc = adler32_z+0x2cc: 010d0d13 *)
Definition W_adler32_z_x2cc : bv 32 := 0x010d0d13.
Lemma F_adler32_z_x2cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2cc)%Z) (bv 64)) : word) = Some W_adler32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2cc : decode_any W_adler32_z_x2cc = Some (OpImm ALU_ADD 26 26 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d0 = adler32_z+0x2d0: ee0d9ce3 *)
Definition W_adler32_z_x2d0 : bv 32 := 0xee0d9ce3.
Lemma F_adler32_z_x2d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2d0)%Z) (bv 64)) : word) = Some W_adler32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d0 : decode_any W_adler32_z_x2d0 = Some (Branch BC_NE 27 0 7928, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d4 = adler32_z+0x2d4: 03773ab3 *)
Definition W_adler32_z_x2d4 : bv 32 := 0x03773ab3.
Lemma F_adler32_z_x2d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2d4)%Z) (bv 64)) : word) = Some W_adler32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d4 : decode_any W_adler32_z_x2d4 = Some (Mul M_MULHU 21 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d8 = adler32_z+0x2d8: 0376bb33 *)
Definition W_adler32_z_x2d8 : bv 32 := 0x0376bb33.
Lemma F_adler32_z_x2d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2d8)%Z) (bv 64)) : word) = Some W_adler32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d8 : decode_any W_adler32_z_x2d8 = Some (Mul M_MULHU 22 13 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2dc = adler32_z+0x2dc: 41570cb3 *)
Definition W_adler32_z_x2dc : bv 32 := 0x41570cb3.
Lemma F_adler32_z_x2dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2dc)%Z) (bv 64)) : word) = Some W_adler32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2dc : decode_any W_adler32_z_x2dc = Some (Op ALU_SUB 25 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e0 = adler32_z+0x2e0: 001cdc93 *)
Definition W_adler32_z_x2e0 : bv 32 := 0x001cdc93.
Lemma F_adler32_z_x2e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2e0)%Z) (bv 64)) : word) = Some W_adler32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e0 : decode_any W_adler32_z_x2e0 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e4 = adler32_z+0x2e4: 015c8ab3 *)
Definition W_adler32_z_x2e4 : bv 32 := 0x015c8ab3.
Lemma F_adler32_z_x2e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2e4)%Z) (bv 64)) : word) = Some W_adler32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e4 : decode_any W_adler32_z_x2e4 = Some (Op ALU_ADD 21 25 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e8 = adler32_z+0x2e8: 41668cb3 *)
Definition W_adler32_z_x2e8 : bv 32 := 0x41668cb3.
Lemma F_adler32_z_x2e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2e8)%Z) (bv 64)) : word) = Some W_adler32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e8 : decode_any W_adler32_z_x2e8 = Some (Op ALU_SUB 25 13 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ec = adler32_z+0x2ec: 001cdc93 *)
Definition W_adler32_z_x2ec : bv 32 := 0x001cdc93.
Lemma F_adler32_z_x2ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2ec)%Z) (bv 64)) : word) = Some W_adler32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ec : decode_any W_adler32_z_x2ec = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f0 = adler32_z+0x2f0: 016c8b33 *)
Definition W_adler32_z_x2f0 : bv 32 := 0x016c8b33.
Lemma F_adler32_z_x2f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2f0)%Z) (bv 64)) : word) = Some W_adler32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f0 : decode_any W_adler32_z_x2f0 = Some (Op ALU_ADD 22 25 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f4 = adler32_z+0x2f4: 00fada93 *)
Definition W_adler32_z_x2f4 : bv 32 := 0x00fada93.
Lemma F_adler32_z_x2f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2f4)%Z) (bv 64)) : word) = Some W_adler32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f4 : decode_any W_adler32_z_x2f4 = Some (ShiftImm ALU_SRL 21 21 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f8 = adler32_z+0x2f8: 038a8ab3 *)
Definition W_adler32_z_x2f8 : bv 32 := 0x038a8ab3.
Lemma F_adler32_z_x2f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2f8)%Z) (bv 64)) : word) = Some W_adler32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f8 : decode_any W_adler32_z_x2f8 = Some (Mul M_MUL 21 21 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2fc = adler32_z+0x2fc: 41570733 *)
Definition W_adler32_z_x2fc : bv 32 := 0x41570733.
Lemma F_adler32_z_x2fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x2fc)%Z) (bv 64)) : word) = Some W_adler32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2fc : decode_any W_adler32_z_x2fc = Some (Op ALU_SUB 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x300 = adler32_z+0x300: 00465a93 *)
Definition W_adler32_z_x300 : bv 32 := 0x00465a93.
Lemma F_adler32_z_x300 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x300)%Z) (bv 64)) : word) = Some W_adler32_z_x300.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x300 : decode_any W_adler32_z_x300 = Some (ShiftImm ALU_SRL 21 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x304 = adler32_z+0x304: 00fb5b13 *)
Definition W_adler32_z_x304 : bv 32 := 0x00fb5b13.
Lemma F_adler32_z_x304 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x304)%Z) (bv 64)) : word) = Some W_adler32_z_x304.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x304 : decode_any W_adler32_z_x304 = Some (ShiftImm ALU_SRL 22 22 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x308 = adler32_z+0x308: 038b0b33 *)
Definition W_adler32_z_x308 : bv 32 := 0x038b0b33.
Lemma F_adler32_z_x308 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x308)%Z) (bv 64)) : word) = Some W_adler32_z_x308.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x308 : decode_any W_adler32_z_x308 = Some (Mul M_MUL 22 22 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30c = adler32_z+0x30c: 416686b3 *)
Definition W_adler32_z_x30c : bv 32 := 0x416686b3.
Lemma F_adler32_z_x30c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x30c)%Z) (bv 64)) : word) = Some W_adler32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30c : decode_any W_adler32_z_x30c = Some (Op ALU_SUB 13 13 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x310 = adler32_z+0x310: 15a00b13 *)
Definition W_adler32_z_x310 : bv 32 := 0x15a00b13.
Lemma F_adler32_z_x310 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x310)%Z) (bv 64)) : word) = Some W_adler32_z_x310.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x310 : decode_any W_adler32_z_x310 = Some (OpImm ALU_ADD 22 0 346, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x314 = adler32_z+0x314: e95b6ee3 *)
Definition W_adler32_z_x314 : bv 32 := 0xe95b6ee3.
Lemma F_adler32_z_x314 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x314)%Z) (bv 64)) : word) = Some W_adler32_z_x314.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x314 : decode_any W_adler32_z_x314 = Some (Branch BC_LTU 22 21 7836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x318 = adler32_z+0x318: 1c060863 *)
Definition W_adler32_z_x318 : bv 32 := 0x1c060863.
Lemma F_adler32_z_x318 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x318)%Z) (bv 64)) : word) = Some W_adler32_z_x318.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x318 : decode_any W_adler32_z_x318 = Some (Branch BC_EQ 12 0 464, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x31c = adler32_z+0x31c:          *)
Definition W_adler32_z_x31c : bv 32 := 0x01000513.
Lemma F_adler32_z_x31c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x31c)%Z) (bv 64)) : word) = Some W_adler32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x31c : decode_any W_adler32_z_x31c = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x320 = adler32_z+0x320: 16a66063 *)
Definition W_adler32_z_x320 : bv 32 := 0x16a66063.
Lemma F_adler32_z_x320 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x320)%Z) (bv 64)) : word) = Some W_adler32_z_x320.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x320 : decode_any W_adler32_z_x320 = Some (Branch BC_LTU 12 10 352, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x324 = adler32_z+0x324: fff00513 *)
Definition W_adler32_z_x324 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x324 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x324)%Z) (bv 64)) : word) = Some W_adler32_z_x324.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x324 : decode_any W_adler32_z_x324 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x328 = adler32_z+0x328: ffd00793 *)
Definition W_adler32_z_x328 : bv 32 := 0xffd00793.
Lemma F_adler32_z_x328 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x328)%Z) (bv 64)) : word) = Some W_adler32_z_x328.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x328 : decode_any W_adler32_z_x328 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x32c = adler32_z+0x32c: ffc00813 *)
Definition W_adler32_z_x32c : bv 32 := 0xffc00813.
Lemma F_adler32_z_x32c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x32c)%Z) (bv 64)) : word) = Some W_adler32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x32c : decode_any W_adler32_z_x32c = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x330 = adler32_z+0x330: ffb00893 *)
Definition W_adler32_z_x330 : bv 32 := 0xffb00893.
Lemma F_adler32_z_x330 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x330)%Z) (bv 64)) : word) = Some W_adler32_z_x330.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x330 : decode_any W_adler32_z_x330 = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x334 = adler32_z+0x334: ffa00293 *)
Definition W_adler32_z_x334 : bv 32 := 0xffa00293.
Lemma F_adler32_z_x334 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x334)%Z) (bv 64)) : word) = Some W_adler32_z_x334.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x334 : decode_any W_adler32_z_x334 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x338 = adler32_z+0x338: ff900313 *)
Definition W_adler32_z_x338 : bv 32 := 0xff900313.
Lemma F_adler32_z_x338 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x338)%Z) (bv 64)) : word) = Some W_adler32_z_x338.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x338 : decode_any W_adler32_z_x338 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x33c = adler32_z+0x33c: ff800393 *)
Definition W_adler32_z_x33c : bv 32 := 0xff800393.
Lemma F_adler32_z_x33c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x33c)%Z) (bv 64)) : word) = Some W_adler32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x33c : decode_any W_adler32_z_x33c = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x340 = adler32_z+0x340: ff700e13 *)
Definition W_adler32_z_x340 : bv 32 := 0xff700e13.
Lemma F_adler32_z_x340 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x340)%Z) (bv 64)) : word) = Some W_adler32_z_x340.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x340 : decode_any W_adler32_z_x340 = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x344 = adler32_z+0x344: ff600e93 *)
Definition W_adler32_z_x344 : bv 32 := 0xff600e93.
Lemma F_adler32_z_x344 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x344)%Z) (bv 64)) : word) = Some W_adler32_z_x344.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x344 : decode_any W_adler32_z_x344 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x348 = adler32_z+0x348: ff500f13 *)
Definition W_adler32_z_x348 : bv 32 := 0xff500f13.
Lemma F_adler32_z_x348 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x348)%Z) (bv 64)) : word) = Some W_adler32_z_x348.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x348 : decode_any W_adler32_z_x348 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34c = adler32_z+0x34c: ff400f93 *)
Definition W_adler32_z_x34c : bv 32 := 0xff400f93.
Lemma F_adler32_z_x34c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x34c)%Z) (bv 64)) : word) = Some W_adler32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34c : decode_any W_adler32_z_x34c = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x350 = adler32_z+0x350: ff300413 *)
Definition W_adler32_z_x350 : bv 32 := 0xff300413.
Lemma F_adler32_z_x350 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x350)%Z) (bv 64)) : word) = Some W_adler32_z_x350.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x350 : decode_any W_adler32_z_x350 = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x354 = adler32_z+0x354: ff200493 *)
Definition W_adler32_z_x354 : bv 32 := 0xff200493.
Lemma F_adler32_z_x354 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x354)%Z) (bv 64)) : word) = Some W_adler32_z_x354.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x354 : decode_any W_adler32_z_x354 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x358 = adler32_z+0x358: ff100913 *)
Definition W_adler32_z_x358 : bv 32 := 0xff100913.
Lemma F_adler32_z_x358 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x358)%Z) (bv 64)) : word) = Some W_adler32_z_x358.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x358 : decode_any W_adler32_z_x358 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x35c = adler32_z+0x35c: ff000993 *)
Definition W_adler32_z_x35c : bv 32 := 0xff000993.
Lemma F_adler32_z_x35c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x35c)%Z) (bv 64)) : word) = Some W_adler32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x35c : decode_any W_adler32_z_x35c = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x360 = adler32_z+0x360: fef00a13 *)
Definition W_adler32_z_x360 : bv 32 := 0xfef00a13.
Lemma F_adler32_z_x360 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x360)%Z) (bv 64)) : word) = Some W_adler32_z_x360.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x360 : decode_any W_adler32_z_x360 = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x364 = adler32_z+0x364: 00f00a93 *)
Definition W_adler32_z_x364 : bv 32 := 0x00f00a93.
Lemma F_adler32_z_x364 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x364)%Z) (bv 64)) : word) = Some W_adler32_z_x364.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x364 : decode_any W_adler32_z_x364 = Some (OpImm ALU_ADD 21 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x368 = adler32_z+0x368: 1ca58263 *)
Definition W_adler32_z_x368 : bv 32 := 0x1ca58263.
Lemma F_adler32_z_x368 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x368)%Z) (bv 64)) : word) = Some W_adler32_z_x368.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x368 : decode_any W_adler32_z_x368 = Some (Branch BC_EQ 11 10 452, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x36c = adler32_z+0x36c: 1cb7e063 *)
Definition W_adler32_z_x36c : bv 32 := 0x1cb7e063.
Lemma F_adler32_z_x36c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x36c)%Z) (bv 64)) : word) = Some W_adler32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x36c : decode_any W_adler32_z_x36c = Some (Branch BC_LTU 15 11 448, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x370 = adler32_z+0x370: 1ab86e63 *)
Definition W_adler32_z_x370 : bv 32 := 0x1ab86e63.
Lemma F_adler32_z_x370 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x370)%Z) (bv 64)) : word) = Some W_adler32_z_x370.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x370 : decode_any W_adler32_z_x370 = Some (Branch BC_LTU 16 11 444, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x374 = adler32_z+0x374: 1ab8ec63 *)
Definition W_adler32_z_x374 : bv 32 := 0x1ab8ec63.
Lemma F_adler32_z_x374 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x374)%Z) (bv 64)) : word) = Some W_adler32_z_x374.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x374 : decode_any W_adler32_z_x374 = Some (Branch BC_LTU 17 11 440, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x378 = adler32_z+0x378: 1ab2ea63 *)
Definition W_adler32_z_x378 : bv 32 := 0x1ab2ea63.
Lemma F_adler32_z_x378 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x378)%Z) (bv 64)) : word) = Some W_adler32_z_x378.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x378 : decode_any W_adler32_z_x378 = Some (Branch BC_LTU 5 11 436, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x37c = adler32_z+0x37c: 1ab36863 *)
Definition W_adler32_z_x37c : bv 32 := 0x1ab36863.
Lemma F_adler32_z_x37c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x37c)%Z) (bv 64)) : word) = Some W_adler32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x37c : decode_any W_adler32_z_x37c = Some (Branch BC_LTU 6 11 432, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x380 = adler32_z+0x380: 1ab3e663 *)
Definition W_adler32_z_x380 : bv 32 := 0x1ab3e663.
Lemma F_adler32_z_x380 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x380)%Z) (bv 64)) : word) = Some W_adler32_z_x380.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x380 : decode_any W_adler32_z_x380 = Some (Branch BC_LTU 7 11 428, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x384 = adler32_z+0x384: 1abe6463 *)
Definition W_adler32_z_x384 : bv 32 := 0x1abe6463.
Lemma F_adler32_z_x384 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x384)%Z) (bv 64)) : word) = Some W_adler32_z_x384.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x384 : decode_any W_adler32_z_x384 = Some (Branch BC_LTU 28 11 424, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x388 = adler32_z+0x388: 1abee263 *)
Definition W_adler32_z_x388 : bv 32 := 0x1abee263.
Lemma F_adler32_z_x388 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x388)%Z) (bv 64)) : word) = Some W_adler32_z_x388.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x388 : decode_any W_adler32_z_x388 = Some (Branch BC_LTU 29 11 420, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38c = adler32_z+0x38c: 1abf6063 *)
Definition W_adler32_z_x38c : bv 32 := 0x1abf6063.
Lemma F_adler32_z_x38c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x38c)%Z) (bv 64)) : word) = Some W_adler32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38c : decode_any W_adler32_z_x38c = Some (Branch BC_LTU 30 11 416, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x390 = adler32_z+0x390: 18bfee63 *)
Definition W_adler32_z_x390 : bv 32 := 0x18bfee63.
Lemma F_adler32_z_x390 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x390)%Z) (bv 64)) : word) = Some W_adler32_z_x390.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x390 : decode_any W_adler32_z_x390 = Some (Branch BC_LTU 31 11 412, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x394 = adler32_z+0x394: 18b46c63 *)
Definition W_adler32_z_x394 : bv 32 := 0x18b46c63.
Lemma F_adler32_z_x394 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x394)%Z) (bv 64)) : word) = Some W_adler32_z_x394.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x394 : decode_any W_adler32_z_x394 = Some (Branch BC_LTU 8 11 408, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x398 = adler32_z+0x398: 18b4ea63 *)
Definition W_adler32_z_x398 : bv 32 := 0x18b4ea63.
Lemma F_adler32_z_x398 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x398)%Z) (bv 64)) : word) = Some W_adler32_z_x398.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x398 : decode_any W_adler32_z_x398 = Some (Branch BC_LTU 9 11 404, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x39c = adler32_z+0x39c: 18b96863 *)
Definition W_adler32_z_x39c : bv 32 := 0x18b96863.
Lemma F_adler32_z_x39c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x39c)%Z) (bv 64)) : word) = Some W_adler32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x39c : decode_any W_adler32_z_x39c = Some (Branch BC_LTU 18 11 400, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a0 = adler32_z+0x3a0: 18b9e663 *)
Definition W_adler32_z_x3a0 : bv 32 := 0x18b9e663.
Lemma F_adler32_z_x3a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3a0)%Z) (bv 64)) : word) = Some W_adler32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a0 : decode_any W_adler32_z_x3a0 = Some (Branch BC_LTU 19 11 396, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a4 = adler32_z+0x3a4: 18ba6463 *)
Definition W_adler32_z_x3a4 : bv 32 := 0x18ba6463.
Lemma F_adler32_z_x3a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3a4)%Z) (bv 64)) : word) = Some W_adler32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a4 : decode_any W_adler32_z_x3a4 = Some (Branch BC_LTU 20 11 392, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a8 = adler32_z+0x3a8: 0005cb03 *)
Definition W_adler32_z_x3a8 : bv 32 := 0x0005cb03.
Lemma F_adler32_z_x3a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3a8)%Z) (bv 64)) : word) = Some W_adler32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a8 : decode_any W_adler32_z_x3a8 = Some (Load SZ1 false 22 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3ac = adler32_z+0x3ac: 0015cb83 *)
Definition W_adler32_z_x3ac : bv 32 := 0x0015cb83.
Lemma F_adler32_z_x3ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3ac)%Z) (bv 64)) : word) = Some W_adler32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ac : decode_any W_adler32_z_x3ac = Some (Load SZ1 false 23 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b0 = adler32_z+0x3b0: 0025cc03 *)
Definition W_adler32_z_x3b0 : bv 32 := 0x0025cc03.
Lemma F_adler32_z_x3b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3b0)%Z) (bv 64)) : word) = Some W_adler32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b0 : decode_any W_adler32_z_x3b0 = Some (Load SZ1 false 24 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b4 = adler32_z+0x3b4: 0035cc83 *)
Definition W_adler32_z_x3b4 : bv 32 := 0x0035cc83.
Lemma F_adler32_z_x3b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3b4)%Z) (bv 64)) : word) = Some W_adler32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b4 : decode_any W_adler32_z_x3b4 = Some (Load SZ1 false 25 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b8 = adler32_z+0x3b8:          *)
Definition W_adler32_z_x3b8 : bv 32 := 0x01670733.
Lemma F_adler32_z_x3b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3b8)%Z) (bv 64)) : word) = Some W_adler32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b8 : decode_any W_adler32_z_x3b8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3bc = adler32_z+0x3bc: 00d706b3 *)
Definition W_adler32_z_x3bc : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x3bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3bc)%Z) (bv 64)) : word) = Some W_adler32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3bc : decode_any W_adler32_z_x3bc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c0 = adler32_z+0x3c0:          *)
Definition W_adler32_z_x3c0 : bv 32 := 0x01770733.
Lemma F_adler32_z_x3c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3c0)%Z) (bv 64)) : word) = Some W_adler32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c0 : decode_any W_adler32_z_x3c0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c4 = adler32_z+0x3c4: 00e686b3 *)
Definition W_adler32_z_x3c4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3c4)%Z) (bv 64)) : word) = Some W_adler32_z_x3c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c4 : decode_any W_adler32_z_x3c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c8 = adler32_z+0x3c8:          *)
Definition W_adler32_z_x3c8 : bv 32 := 0x01870733.
Lemma F_adler32_z_x3c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3c8)%Z) (bv 64)) : word) = Some W_adler32_z_x3c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c8 : decode_any W_adler32_z_x3c8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3cc = adler32_z+0x3cc: 00e686b3 *)
Definition W_adler32_z_x3cc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3cc)%Z) (bv 64)) : word) = Some W_adler32_z_x3cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3cc : decode_any W_adler32_z_x3cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d0 = adler32_z+0x3d0:          *)
Definition W_adler32_z_x3d0 : bv 32 := 0x01970733.
Lemma F_adler32_z_x3d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3d0)%Z) (bv 64)) : word) = Some W_adler32_z_x3d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d0 : decode_any W_adler32_z_x3d0 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d4 = adler32_z+0x3d4: 0045cb03 *)
Definition W_adler32_z_x3d4 : bv 32 := 0x0045cb03.
Lemma F_adler32_z_x3d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3d4)%Z) (bv 64)) : word) = Some W_adler32_z_x3d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d4 : decode_any W_adler32_z_x3d4 = Some (Load SZ1 false 22 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d8 = adler32_z+0x3d8: 0055cb83 *)
Definition W_adler32_z_x3d8 : bv 32 := 0x0055cb83.
Lemma F_adler32_z_x3d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3d8)%Z) (bv 64)) : word) = Some W_adler32_z_x3d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d8 : decode_any W_adler32_z_x3d8 = Some (Load SZ1 false 23 11 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3dc = adler32_z+0x3dc: 0065cc03 *)
Definition W_adler32_z_x3dc : bv 32 := 0x0065cc03.
Lemma F_adler32_z_x3dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3dc)%Z) (bv 64)) : word) = Some W_adler32_z_x3dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3dc : decode_any W_adler32_z_x3dc = Some (Load SZ1 false 24 11 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e0 = adler32_z+0x3e0: 0075cc83 *)
Definition W_adler32_z_x3e0 : bv 32 := 0x0075cc83.
Lemma F_adler32_z_x3e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3e0)%Z) (bv 64)) : word) = Some W_adler32_z_x3e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e0 : decode_any W_adler32_z_x3e0 = Some (Load SZ1 false 25 11 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e4 = adler32_z+0x3e4: 00e686b3 *)
Definition W_adler32_z_x3e4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3e4)%Z) (bv 64)) : word) = Some W_adler32_z_x3e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e4 : decode_any W_adler32_z_x3e4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e8 = adler32_z+0x3e8:          *)
Definition W_adler32_z_x3e8 : bv 32 := 0x01670733.
Lemma F_adler32_z_x3e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3e8)%Z) (bv 64)) : word) = Some W_adler32_z_x3e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e8 : decode_any W_adler32_z_x3e8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3ec = adler32_z+0x3ec: 00e686b3 *)
Definition W_adler32_z_x3ec : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3ec)%Z) (bv 64)) : word) = Some W_adler32_z_x3ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ec : decode_any W_adler32_z_x3ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f0 = adler32_z+0x3f0:          *)
Definition W_adler32_z_x3f0 : bv 32 := 0x01770733.
Lemma F_adler32_z_x3f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3f0)%Z) (bv 64)) : word) = Some W_adler32_z_x3f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f0 : decode_any W_adler32_z_x3f0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f4 = adler32_z+0x3f4: 00e686b3 *)
Definition W_adler32_z_x3f4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3f4)%Z) (bv 64)) : word) = Some W_adler32_z_x3f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f4 : decode_any W_adler32_z_x3f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f8 = adler32_z+0x3f8:          *)
Definition W_adler32_z_x3f8 : bv 32 := 0x01870733.
Lemma F_adler32_z_x3f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3f8)%Z) (bv 64)) : word) = Some W_adler32_z_x3f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f8 : decode_any W_adler32_z_x3f8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3fc = adler32_z+0x3fc: 00e686b3 *)
Definition W_adler32_z_x3fc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x3fc)%Z) (bv 64)) : word) = Some W_adler32_z_x3fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3fc : decode_any W_adler32_z_x3fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x400 = adler32_z+0x400:          *)
Definition W_adler32_z_x400 : bv 32 := 0x01970733.
Lemma F_adler32_z_x400 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x400)%Z) (bv 64)) : word) = Some W_adler32_z_x400.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x400 : decode_any W_adler32_z_x400 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x404 = adler32_z+0x404: 0085cb03 *)
Definition W_adler32_z_x404 : bv 32 := 0x0085cb03.
Lemma F_adler32_z_x404 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x404)%Z) (bv 64)) : word) = Some W_adler32_z_x404.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x404 : decode_any W_adler32_z_x404 = Some (Load SZ1 false 22 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x408 = adler32_z+0x408: 0095cb83 *)
Definition W_adler32_z_x408 : bv 32 := 0x0095cb83.
Lemma F_adler32_z_x408 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x408)%Z) (bv 64)) : word) = Some W_adler32_z_x408.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x408 : decode_any W_adler32_z_x408 = Some (Load SZ1 false 23 11 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x40c = adler32_z+0x40c: 00a5cc03 *)
Definition W_adler32_z_x40c : bv 32 := 0x00a5cc03.
Lemma F_adler32_z_x40c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x40c)%Z) (bv 64)) : word) = Some W_adler32_z_x40c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40c : decode_any W_adler32_z_x40c = Some (Load SZ1 false 24 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x410 = adler32_z+0x410: 00b5cc83 *)
Definition W_adler32_z_x410 : bv 32 := 0x00b5cc83.
Lemma F_adler32_z_x410 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x410)%Z) (bv 64)) : word) = Some W_adler32_z_x410.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x410 : decode_any W_adler32_z_x410 = Some (Load SZ1 false 25 11 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x414 = adler32_z+0x414: 00e686b3 *)
Definition W_adler32_z_x414 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x414 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x414)%Z) (bv 64)) : word) = Some W_adler32_z_x414.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x414 : decode_any W_adler32_z_x414 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x418 = adler32_z+0x418:          *)
Definition W_adler32_z_x418 : bv 32 := 0x01670733.
Lemma F_adler32_z_x418 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x418)%Z) (bv 64)) : word) = Some W_adler32_z_x418.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x418 : decode_any W_adler32_z_x418 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x41c = adler32_z+0x41c: 00e686b3 *)
Definition W_adler32_z_x41c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x41c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x41c)%Z) (bv 64)) : word) = Some W_adler32_z_x41c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x41c : decode_any W_adler32_z_x41c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x420 = adler32_z+0x420:          *)
Definition W_adler32_z_x420 : bv 32 := 0x01770733.
Lemma F_adler32_z_x420 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x420)%Z) (bv 64)) : word) = Some W_adler32_z_x420.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x420 : decode_any W_adler32_z_x420 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x424 = adler32_z+0x424: 00e686b3 *)
Definition W_adler32_z_x424 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x424 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x424)%Z) (bv 64)) : word) = Some W_adler32_z_x424.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x424 : decode_any W_adler32_z_x424 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x428 = adler32_z+0x428:          *)
Definition W_adler32_z_x428 : bv 32 := 0x01870733.
Lemma F_adler32_z_x428 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x428)%Z) (bv 64)) : word) = Some W_adler32_z_x428.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x428 : decode_any W_adler32_z_x428 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x42c = adler32_z+0x42c: 00e686b3 *)
Definition W_adler32_z_x42c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x42c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x42c)%Z) (bv 64)) : word) = Some W_adler32_z_x42c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x42c : decode_any W_adler32_z_x42c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x430 = adler32_z+0x430:          *)
Definition W_adler32_z_x430 : bv 32 := 0x01970733.
Lemma F_adler32_z_x430 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x430)%Z) (bv 64)) : word) = Some W_adler32_z_x430.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x430 : decode_any W_adler32_z_x430 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x434 = adler32_z+0x434: 00c5cb03 *)
Definition W_adler32_z_x434 : bv 32 := 0x00c5cb03.
Lemma F_adler32_z_x434 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x434)%Z) (bv 64)) : word) = Some W_adler32_z_x434.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x434 : decode_any W_adler32_z_x434 = Some (Load SZ1 false 22 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x438 = adler32_z+0x438: 00d5cb83 *)
Definition W_adler32_z_x438 : bv 32 := 0x00d5cb83.
Lemma F_adler32_z_x438 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x438)%Z) (bv 64)) : word) = Some W_adler32_z_x438.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x438 : decode_any W_adler32_z_x438 = Some (Load SZ1 false 23 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x43c = adler32_z+0x43c: 00e5cc03 *)
Definition W_adler32_z_x43c : bv 32 := 0x00e5cc03.
Lemma F_adler32_z_x43c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x43c)%Z) (bv 64)) : word) = Some W_adler32_z_x43c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x43c : decode_any W_adler32_z_x43c = Some (Load SZ1 false 24 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x440 = adler32_z+0x440: 00f5cc83 *)
Definition W_adler32_z_x440 : bv 32 := 0x00f5cc83.
Lemma F_adler32_z_x440 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x440)%Z) (bv 64)) : word) = Some W_adler32_z_x440.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x440 : decode_any W_adler32_z_x440 = Some (Load SZ1 false 25 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x444 = adler32_z+0x444: 00e686b3 *)
Definition W_adler32_z_x444 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x444 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x444)%Z) (bv 64)) : word) = Some W_adler32_z_x444.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x444 : decode_any W_adler32_z_x444 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x448 = adler32_z+0x448:          *)
Definition W_adler32_z_x448 : bv 32 := 0x01670733.
Lemma F_adler32_z_x448 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x448)%Z) (bv 64)) : word) = Some W_adler32_z_x448.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x448 : decode_any W_adler32_z_x448 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x44c = adler32_z+0x44c: 00e686b3 *)
Definition W_adler32_z_x44c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x44c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x44c)%Z) (bv 64)) : word) = Some W_adler32_z_x44c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44c : decode_any W_adler32_z_x44c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x450 = adler32_z+0x450:          *)
Definition W_adler32_z_x450 : bv 32 := 0x01770733.
Lemma F_adler32_z_x450 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x450)%Z) (bv 64)) : word) = Some W_adler32_z_x450.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x450 : decode_any W_adler32_z_x450 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x454 = adler32_z+0x454: 00e686b3 *)
Definition W_adler32_z_x454 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x454 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x454)%Z) (bv 64)) : word) = Some W_adler32_z_x454.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x454 : decode_any W_adler32_z_x454 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x458 = adler32_z+0x458:          *)
Definition W_adler32_z_x458 : bv 32 := 0x01870733.
Lemma F_adler32_z_x458 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x458)%Z) (bv 64)) : word) = Some W_adler32_z_x458.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x458 : decode_any W_adler32_z_x458 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x45c = adler32_z+0x45c: ff060613 *)
Definition W_adler32_z_x45c : bv 32 := 0xff060613.
Lemma F_adler32_z_x45c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x45c)%Z) (bv 64)) : word) = Some W_adler32_z_x45c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x45c : decode_any W_adler32_z_x45c = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x460 = adler32_z+0x460: 01058b13 *)
Definition W_adler32_z_x460 : bv 32 := 0x01058b13.
Lemma F_adler32_z_x460 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x460)%Z) (bv 64)) : word) = Some W_adler32_z_x460.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x460 : decode_any W_adler32_z_x460 = Some (OpImm ALU_ADD 22 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x464 = adler32_z+0x464: 00e686b3 *)
Definition W_adler32_z_x464 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x464 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x464)%Z) (bv 64)) : word) = Some W_adler32_z_x464.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x464 : decode_any W_adler32_z_x464 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x468 = adler32_z+0x468:          *)
Definition W_adler32_z_x468 : bv 32 := 0x01970733.
Lemma F_adler32_z_x468 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x468)%Z) (bv 64)) : word) = Some W_adler32_z_x468.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x468 : decode_any W_adler32_z_x468 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x46c = adler32_z+0x46c: 00e686b3 *)
Definition W_adler32_z_x46c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x46c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x46c)%Z) (bv 64)) : word) = Some W_adler32_z_x46c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x46c : decode_any W_adler32_z_x46c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x470 = adler32_z+0x470: 000b0593 *)
Definition W_adler32_z_x470 : bv 32 := 0x000b0593.
Lemma F_adler32_z_x470 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x470)%Z) (bv 64)) : word) = Some W_adler32_z_x470.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x470 : decode_any W_adler32_z_x470 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x474 = adler32_z+0x474: eecaeae3 *)
Definition W_adler32_z_x474 : bv 32 := 0xeecaeae3.
Lemma F_adler32_z_x474 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x474)%Z) (bv 64)) : word) = Some W_adler32_z_x474.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x474 : decode_any W_adler32_z_x474 = Some (Branch BC_LTU 21 12 7924, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x478 = adler32_z+0x478: 000b0593 *)
Definition W_adler32_z_x478 : bv 32 := 0x000b0593.
Lemma F_adler32_z_x478 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x478)%Z) (bv 64)) : word) = Some W_adler32_z_x478.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x478 : decode_any W_adler32_z_x478 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x47c = adler32_z+0x47c:          *)
Definition W_adler32_z_x47c : bv 32 := 0x02060263.
Lemma F_adler32_z_x47c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x47c)%Z) (bv 64)) : word) = Some W_adler32_z_x47c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x47c : decode_any W_adler32_z_x47c = Some (Branch BC_EQ 12 0 36, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x480 = adler32_z+0x480: fff00513 *)
Definition W_adler32_z_x480 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x480 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x480)%Z) (bv 64)) : word) = Some W_adler32_z_x480.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x480 : decode_any W_adler32_z_x480 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x484 = adler32_z+0x484: 0aa58463 *)
Definition W_adler32_z_x484 : bv 32 := 0x0aa58463.
Lemma F_adler32_z_x484 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x484)%Z) (bv 64)) : word) = Some W_adler32_z_x484.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x484 : decode_any W_adler32_z_x484 = Some (Branch BC_EQ 11 10 168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x488 = adler32_z+0x488: 0005c783 *)
Definition W_adler32_z_x488 : bv 32 := 0x0005c783.
Lemma F_adler32_z_x488 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x488)%Z) (bv 64)) : word) = Some W_adler32_z_x488.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x488 : decode_any W_adler32_z_x488 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x48c = adler32_z+0x48c:          *)
Definition W_adler32_z_x48c : bv 32 := 0x00158593.
Lemma F_adler32_z_x48c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x48c)%Z) (bv 64)) : word) = Some W_adler32_z_x48c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48c : decode_any W_adler32_z_x48c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x490 = adler32_z+0x490: fff60613 *)
Definition W_adler32_z_x490 : bv 32 := 0xfff60613.
Lemma F_adler32_z_x490 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x490)%Z) (bv 64)) : word) = Some W_adler32_z_x490.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x490 : decode_any W_adler32_z_x490 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x494 = adler32_z+0x494: 00f70733 *)
Definition W_adler32_z_x494 : bv 32 := 0x00f70733.
Lemma F_adler32_z_x494 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x494)%Z) (bv 64)) : word) = Some W_adler32_z_x494.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x494 : decode_any W_adler32_z_x494 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x498 = adler32_z+0x498: 00d706b3 *)
Definition W_adler32_z_x498 : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x498 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x498)%Z) (bv 64)) : word) = Some W_adler32_z_x498.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x498 : decode_any W_adler32_z_x498 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x49c = adler32_z+0x49c: fe0614e3 *)
Definition W_adler32_z_x49c : bv 32 := 0xfe0614e3.
Lemma F_adler32_z_x49c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x49c)%Z) (bv 64)) : word) = Some W_adler32_z_x49c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x49c : decode_any W_adler32_z_x49c = Some (Branch BC_NE 12 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a0 = adler32_z+0x4a0: ffff5517 *)
Definition W_adler32_z_x4a0 : bv 32 := 0xffff5517.
Lemma F_adler32_z_x4a0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4a0)%Z) (bv 64)) : word) = Some W_adler32_z_x4a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a0 : decode_any W_adler32_z_x4a0 = Some (Auipc 10 1048565, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a4 = adler32_z+0x4a4: cc053503 *)
Definition W_adler32_z_x4a4 : bv 32 := 0x50853503.
Lemma F_adler32_z_x4a4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4a4)%Z) (bv 64)) : word) = Some W_adler32_z_x4a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a4 : decode_any W_adler32_z_x4a4 = Some (Load SZ8 true 10 10 1288, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a8 = adler32_z+0x4a8: 02a735b3 *)
Definition W_adler32_z_x4a8 : bv 32 := 0x02a735b3.
Lemma F_adler32_z_x4a8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4a8)%Z) (bv 64)) : word) = Some W_adler32_z_x4a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a8 : decode_any W_adler32_z_x4a8 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4ac = adler32_z+0x4ac: 02a6b533 *)
Definition W_adler32_z_x4ac : bv 32 := 0x02a6b533.
Lemma F_adler32_z_x4ac : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4ac)%Z) (bv 64)) : word) = Some W_adler32_z_x4ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ac : decode_any W_adler32_z_x4ac = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b0 = adler32_z+0x4b0: 40b70633 *)
Definition W_adler32_z_x4b0 : bv 32 := 0x40b70633.
Lemma F_adler32_z_x4b0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4b0)%Z) (bv 64)) : word) = Some W_adler32_z_x4b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b0 : decode_any W_adler32_z_x4b0 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b4 = adler32_z+0x4b4:          *)
Definition W_adler32_z_x4b4 : bv 32 := 0x00165613.
Lemma F_adler32_z_x4b4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4b4)%Z) (bv 64)) : word) = Some W_adler32_z_x4b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b4 : decode_any W_adler32_z_x4b4 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b8 = adler32_z+0x4b8: 00b605b3 *)
Definition W_adler32_z_x4b8 : bv 32 := 0x00b605b3.
Lemma F_adler32_z_x4b8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4b8)%Z) (bv 64)) : word) = Some W_adler32_z_x4b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b8 : decode_any W_adler32_z_x4b8 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4bc = adler32_z+0x4bc: 40a68633 *)
Definition W_adler32_z_x4bc : bv 32 := 0x40a68633.
Lemma F_adler32_z_x4bc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4bc)%Z) (bv 64)) : word) = Some W_adler32_z_x4bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4bc : decode_any W_adler32_z_x4bc = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c0 = adler32_z+0x4c0:          *)
Definition W_adler32_z_x4c0 : bv 32 := 0x00165613.
Lemma F_adler32_z_x4c0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4c0)%Z) (bv 64)) : word) = Some W_adler32_z_x4c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c0 : decode_any W_adler32_z_x4c0 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c4 = adler32_z+0x4c4: 00a60533 *)
Definition W_adler32_z_x4c4 : bv 32 := 0x00a60533.
Lemma F_adler32_z_x4c4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4c4)%Z) (bv 64)) : word) = Some W_adler32_z_x4c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c4 : decode_any W_adler32_z_x4c4 = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c8 = adler32_z+0x4c8: 00010637 *)
Definition W_adler32_z_x4c8 : bv 32 := 0x00010637.
Lemma F_adler32_z_x4c8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4c8)%Z) (bv 64)) : word) = Some W_adler32_z_x4c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c8 : decode_any W_adler32_z_x4c8 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4cc = adler32_z+0x4cc: ff16061b *)
Definition W_adler32_z_x4cc : bv 32 := 0xff16061b.
Lemma F_adler32_z_x4cc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4cc)%Z) (bv 64)) : word) = Some W_adler32_z_x4cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4cc : decode_any W_adler32_z_x4cc = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d0 = adler32_z+0x4d0: 00f5d593 *)
Definition W_adler32_z_x4d0 : bv 32 := 0x00f5d593.
Lemma F_adler32_z_x4d0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4d0)%Z) (bv 64)) : word) = Some W_adler32_z_x4d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d0 : decode_any W_adler32_z_x4d0 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d4 = adler32_z+0x4d4: 00f55513 *)
Definition W_adler32_z_x4d4 : bv 32 := 0x00f55513.
Lemma F_adler32_z_x4d4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4d4)%Z) (bv 64)) : word) = Some W_adler32_z_x4d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d4 : decode_any W_adler32_z_x4d4 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d8 = adler32_z+0x4d8: 02c585b3 *)
Definition W_adler32_z_x4d8 : bv 32 := 0x02c585b3.
Lemma F_adler32_z_x4d8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4d8)%Z) (bv 64)) : word) = Some W_adler32_z_x4d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d8 : decode_any W_adler32_z_x4d8 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4dc = adler32_z+0x4dc: 02c50533 *)
Definition W_adler32_z_x4dc : bv 32 := 0x02c50533.
Lemma F_adler32_z_x4dc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4dc)%Z) (bv 64)) : word) = Some W_adler32_z_x4dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4dc : decode_any W_adler32_z_x4dc = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e0 = adler32_z+0x4e0: 40b70733 *)
Definition W_adler32_z_x4e0 : bv 32 := 0x40b70733.
Lemma F_adler32_z_x4e0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4e0)%Z) (bv 64)) : word) = Some W_adler32_z_x4e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e0 : decode_any W_adler32_z_x4e0 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e4 = adler32_z+0x4e4: 40a686b3 *)
Definition W_adler32_z_x4e4 : bv 32 := 0x40a686b3.
Lemma F_adler32_z_x4e4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4e4)%Z) (bv 64)) : word) = Some W_adler32_z_x4e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e4 : decode_any W_adler32_z_x4e4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e8 = adler32_z+0x4e8:          *)
Definition W_adler32_z_x4e8 : bv 32 := 0x01069513.
Lemma F_adler32_z_x4e8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4e8)%Z) (bv 64)) : word) = Some W_adler32_z_x4e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e8 : decode_any W_adler32_z_x4e8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4ec = adler32_z+0x4ec: 00e56533 *)
Definition W_adler32_z_x4ec : bv 32 := 0x00e56533.
Lemma F_adler32_z_x4ec : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4ec)%Z) (bv 64)) : word) = Some W_adler32_z_x4ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ec : decode_any W_adler32_z_x4ec = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f0 = adler32_z+0x4f0:          *)
Definition W_adler32_z_x4f0 : bv 32 := 0x07813083.
Lemma F_adler32_z_x4f0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4f0)%Z) (bv 64)) : word) = Some W_adler32_z_x4f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f0 : decode_any W_adler32_z_x4f0 = Some (Load SZ8 true 1 2 120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f4 = adler32_z+0x4f4:          *)
Definition W_adler32_z_x4f4 : bv 32 := 0x07013403.
Lemma F_adler32_z_x4f4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4f4)%Z) (bv 64)) : word) = Some W_adler32_z_x4f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f4 : decode_any W_adler32_z_x4f4 = Some (Load SZ8 true 8 2 112, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f8 = adler32_z+0x4f8:          *)
Definition W_adler32_z_x4f8 : bv 32 := 0x06813483.
Lemma F_adler32_z_x4f8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4f8)%Z) (bv 64)) : word) = Some W_adler32_z_x4f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f8 : decode_any W_adler32_z_x4f8 = Some (Load SZ8 true 9 2 104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4fc = adler32_z+0x4fc:          *)
Definition W_adler32_z_x4fc : bv 32 := 0x06013903.
Lemma F_adler32_z_x4fc : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x4fc)%Z) (bv 64)) : word) = Some W_adler32_z_x4fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4fc : decode_any W_adler32_z_x4fc = Some (Load SZ8 true 18 2 96, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x500 = adler32_z+0x500:          *)
Definition W_adler32_z_x500 : bv 32 := 0x05813983.
Lemma F_adler32_z_x500 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x500)%Z) (bv 64)) : word) = Some W_adler32_z_x500.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x500 : decode_any W_adler32_z_x500 = Some (Load SZ8 true 19 2 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x504 = adler32_z+0x504: 05013a03 *)
Definition W_adler32_z_x504 : bv 32 := 0x05013a03.
Lemma F_adler32_z_x504 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x504)%Z) (bv 64)) : word) = Some W_adler32_z_x504.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x504 : decode_any W_adler32_z_x504 = Some (Load SZ8 true 20 2 80, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x508 = adler32_z+0x508: 04813a83 *)
Definition W_adler32_z_x508 : bv 32 := 0x04813a83.
Lemma F_adler32_z_x508 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x508)%Z) (bv 64)) : word) = Some W_adler32_z_x508.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x508 : decode_any W_adler32_z_x508 = Some (Load SZ8 true 21 2 72, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x50c = adler32_z+0x50c: 04013b03 *)
Definition W_adler32_z_x50c : bv 32 := 0x04013b03.
Lemma F_adler32_z_x50c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x50c)%Z) (bv 64)) : word) = Some W_adler32_z_x50c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50c : decode_any W_adler32_z_x50c = Some (Load SZ8 true 22 2 64, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x510 = adler32_z+0x510: 03813b83 *)
Definition W_adler32_z_x510 : bv 32 := 0x03813b83.
Lemma F_adler32_z_x510 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x510)%Z) (bv 64)) : word) = Some W_adler32_z_x510.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x510 : decode_any W_adler32_z_x510 = Some (Load SZ8 true 23 2 56, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x514 = adler32_z+0x514: 03013c03 *)
Definition W_adler32_z_x514 : bv 32 := 0x03013c03.
Lemma F_adler32_z_x514 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x514)%Z) (bv 64)) : word) = Some W_adler32_z_x514.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x514 : decode_any W_adler32_z_x514 = Some (Load SZ8 true 24 2 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x518 = adler32_z+0x518: 02813c83 *)
Definition W_adler32_z_x518 : bv 32 := 0x02813c83.
Lemma F_adler32_z_x518 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x518)%Z) (bv 64)) : word) = Some W_adler32_z_x518.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x518 : decode_any W_adler32_z_x518 = Some (Load SZ8 true 25 2 40, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x51c = adler32_z+0x51c: 02013d03 *)
Definition W_adler32_z_x51c : bv 32 := 0x02013d03.
Lemma F_adler32_z_x51c : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x51c)%Z) (bv 64)) : word) = Some W_adler32_z_x51c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x51c : decode_any W_adler32_z_x51c = Some (Load SZ8 true 26 2 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x520 = adler32_z+0x520: 01813d83 *)
Definition W_adler32_z_x520 : bv 32 := 0x01813d83.
Lemma F_adler32_z_x520 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x520)%Z) (bv 64)) : word) = Some W_adler32_z_x520.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x520 : decode_any W_adler32_z_x520 = Some (Load SZ8 true 27 2 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x524 = adler32_z+0x524: 08010113 *)
Definition W_adler32_z_x524 : bv 32 := 0x08010113.
Lemma F_adler32_z_x524 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x524)%Z) (bv 64)) : word) = Some W_adler32_z_x524.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x524 : decode_any W_adler32_z_x524 = Some (OpImm ALU_ADD 2 2 128, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x528 = adler32_z+0x528: 00008067 *)
Definition W_adler32_z_x528 : bv 32 := 0x00008067.
Lemma F_adler32_z_x528 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32_z + 0x528)%Z) (bv 64)) : word) = Some W_adler32_z_x528.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x528 : decode_any W_adler32_z_x528 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x0 = adler32+0x0:          *)
Definition W_adler32_x0 : bv 32 := 0x02061613.
Lemma F_adler32_x0 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32 + 0x0)%Z) (bv 64)) : word) = Some W_adler32_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_x0 : decode_any W_adler32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x4 = adler32+0x4:          *)
Definition W_adler32_x4 : bv 32 := 0x02065613.
Lemma F_adler32_x4 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32 + 0x4)%Z) (bv 64)) : word) = Some W_adler32_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_x4 : decode_any W_adler32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x8 = adler32+0x8: ac9ff06f *)
Definition W_adler32_x8 : bv 32 := 0xac9ff06f.
Lemma F_adler32_x8 : fetch_word Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments ((symaddr_as ((SymR2U.s_adler32 + 0x8)%Z) (bv 64)) : word) = Some W_adler32_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_x8 : decode_any W_adler32_x8 = Some (Jal 0 2095816, 4%Z).
Proof. vm_refl. Qed.

