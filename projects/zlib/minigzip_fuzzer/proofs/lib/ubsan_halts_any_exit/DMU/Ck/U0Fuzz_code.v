(* AUTO-GENERATED decode cache:           gen (md5 0852c87f), pc-risk -- DO NOT EDIT BY HAND; regenerate.
(* wordcache_fix: moved to the new link (             ): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (zl14-ubsan): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (0004-ubsan): fact pcs by the MAP, words re-read from the new ELF *)
   Spec:   <local path> (md5 ed64530a): 817 instructions in 4 functions
   Table:  <local path> (md5 3bfa2d72; build zlib-minigzip_fuzzer-repro-ubsan, 0003 r2 (        r2s symbol twin / r2b stripped))
   Image:  <local path> (md5 acf87637)
   Segs:   Tgt_minigzip_fuzzer_ubsan.M.loaded_segments
   Names:  <fn>_x<off> = the instruction at the table's f_<fn> + 0x<off> (never a raw address), so a walk
   citing a fact survives any build where fn's code is unchanged (           fdiff SAME / MOVED).
   Every word is the memimage's (RiscvSemantics.fetch_word); every decode is Rocq's own decode_any,
   re-checked by vm_compute when this file compiles.
   Style du (the kit's U0Fuzz_code.v forms): W_<n> : bv 32 the word; F_<n> : fetch_word SEGS (0xA : word) =
   Some W_<n> (pc as the NUMERAL literal StepTac.norm_pc produces); D_<n> : decode_any W_<n> = Some (..);
   E_<n> : is_ecall W_<n> = true (ecall words only). Use: stepi F_<n> D_<n>.
*)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* f_adler32_z + 0x0 = 0x1c63c: f8010113 *)
Definition W_adler32_z_x0 : bv 32 := 0xf8010113.
Lemma F_adler32_z_x0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr Symbols.Ubsan.s_adler32_z) : word) = Some W_adler32_z_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x0 : decode_any W_adler32_z_x0 = Some (OpImm ALU_ADD 2 2 3968, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4 = 0x1c640: 06113c23 *)
Definition W_adler32_z_x4 : bv 32 := 0x06113c23.
Lemma F_adler32_z_x4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4)%Z) : word) = Some W_adler32_z_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4 : decode_any W_adler32_z_x4 = Some (Store SZ8 2 1 120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8 = 0x1c644: 06813823 *)
Definition W_adler32_z_x8 : bv 32 := 0x06813823.
Lemma F_adler32_z_x8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x8)%Z) : word) = Some W_adler32_z_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8 : decode_any W_adler32_z_x8 = Some (Store SZ8 2 8 112, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc = 0x1c648: 06913423 *)
Definition W_adler32_z_xc : bv 32 := 0x06913423.
Lemma F_adler32_z_xc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xc)%Z) : word) = Some W_adler32_z_xc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc : decode_any W_adler32_z_xc = Some (Store SZ8 2 9 104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10 = 0x1c64c: 07213023 *)
Definition W_adler32_z_x10 : bv 32 := 0x07213023.
Lemma F_adler32_z_x10 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x10)%Z) : word) = Some W_adler32_z_x10.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10 : decode_any W_adler32_z_x10 = Some (Store SZ8 2 18 96, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14 = 0x1c650: 05313c23 *)
Definition W_adler32_z_x14 : bv 32 := 0x05313c23.
Lemma F_adler32_z_x14 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x14)%Z) : word) = Some W_adler32_z_x14.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14 : decode_any W_adler32_z_x14 = Some (Store SZ8 2 19 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18 = 0x1c654: 05413823 *)
Definition W_adler32_z_x18 : bv 32 := 0x05413823.
Lemma F_adler32_z_x18 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x18)%Z) : word) = Some W_adler32_z_x18.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18 : decode_any W_adler32_z_x18 = Some (Store SZ8 2 20 80, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c = 0x1c658: 05513423 *)
Definition W_adler32_z_x1c : bv 32 := 0x05513423.
Lemma F_adler32_z_x1c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1c)%Z) : word) = Some W_adler32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c : decode_any W_adler32_z_x1c = Some (Store SZ8 2 21 72, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20 = 0x1c65c: 05613023 *)
Definition W_adler32_z_x20 : bv 32 := 0x05613023.
Lemma F_adler32_z_x20 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x20)%Z) : word) = Some W_adler32_z_x20.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20 : decode_any W_adler32_z_x20 = Some (Store SZ8 2 22 64, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24 = 0x1c660: 03713c23 *)
Definition W_adler32_z_x24 : bv 32 := 0x03713c23.
Lemma F_adler32_z_x24 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x24)%Z) : word) = Some W_adler32_z_x24.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24 : decode_any W_adler32_z_x24 = Some (Store SZ8 2 23 56, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28 = 0x1c664: 03813823 *)
Definition W_adler32_z_x28 : bv 32 := 0x03813823.
Lemma F_adler32_z_x28 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x28)%Z) : word) = Some W_adler32_z_x28.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28 : decode_any W_adler32_z_x28 = Some (Store SZ8 2 24 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c = 0x1c668: 03913423 *)
Definition W_adler32_z_x2c : bv 32 := 0x03913423.
Lemma F_adler32_z_x2c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2c)%Z) : word) = Some W_adler32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c : decode_any W_adler32_z_x2c = Some (Store SZ8 2 25 40, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30 = 0x1c66c: 03a13023 *)
Definition W_adler32_z_x30 : bv 32 := 0x03a13023.
Lemma F_adler32_z_x30 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x30)%Z) : word) = Some W_adler32_z_x30.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30 : decode_any W_adler32_z_x30 = Some (Store SZ8 2 26 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34 = 0x1c670: 01b13c23 *)
Definition W_adler32_z_x34 : bv 32 := 0x01b13c23.
Lemma F_adler32_z_x34 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x34)%Z) : word) = Some W_adler32_z_x34.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34 : decode_any W_adler32_z_x34 = Some (Store SZ8 2 27 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38 = 0x1c674: 0105569b *)
Definition W_adler32_z_x38 : bv 32 := 0x0105569b.
Lemma F_adler32_z_x38 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x38)%Z) : word) = Some W_adler32_z_x38.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38 : decode_any W_adler32_z_x38 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c = 0x1c678: 03051713 *)
Definition W_adler32_z_x3c : bv 32 := 0x03051713.
Lemma F_adler32_z_x3c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3c)%Z) : word) = Some W_adler32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c : decode_any W_adler32_z_x3c = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x40 = 0x1c67c: 00100513 *)
Definition W_adler32_z_x40 : bv 32 := 0x00100513.
Lemma F_adler32_z_x40 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x40)%Z) : word) = Some W_adler32_z_x40.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40 : decode_any W_adler32_z_x40 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x44 = 0x1c680: 03075713 *)
Definition W_adler32_z_x44 : bv 32 := 0x03075713.
Lemma F_adler32_z_x44 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x44)%Z) : word) = Some W_adler32_z_x44.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44 : decode_any W_adler32_z_x44 = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x48 = 0x1c684: 04a61c63 *)
Definition W_adler32_z_x48 : bv 32 := 0x04a61c63.
Lemma F_adler32_z_x48 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x48)%Z) : word) = Some W_adler32_z_x48.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48 : decode_any W_adler32_z_x48 = Some (Branch BC_NE 12 10 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c = 0x1c688: 4e058063 *)
Definition W_adler32_z_x4c : bv 32 := 0x4e058063.
Lemma F_adler32_z_x4c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4c)%Z) : word) = Some W_adler32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c : decode_any W_adler32_z_x4c = Some (Branch BC_EQ 11 0 1248, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x50 = 0x1c68c: 0005c503 *)
Definition W_adler32_z_x50 : bv 32 := 0x0005c503.
Lemma F_adler32_z_x50 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x50)%Z) : word) = Some W_adler32_z_x50.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50 : decode_any W_adler32_z_x50 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x54 = 0x1c690: 000105b7 *)
Definition W_adler32_z_x54 : bv 32 := 0x000105b7.
Lemma F_adler32_z_x54 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x54)%Z) : word) = Some W_adler32_z_x54.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x54 : decode_any W_adler32_z_x54 = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x58 = 0x1c694: ffff0637 *)
Definition W_adler32_z_x58 : bv 32 := 0xffff0637.
Lemma F_adler32_z_x58 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x58)%Z) : word) = Some W_adler32_z_x58.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x58 : decode_any W_adler32_z_x58 = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x5c = 0x1c698: ff05859b *)
Definition W_adler32_z_x5c : bv 32 := 0xff05859b.
Lemma F_adler32_z_x5c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x5c)%Z) : word) = Some W_adler32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x5c : decode_any W_adler32_z_x5c = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x60 = 0x1c69c: 00f6061b *)
Definition W_adler32_z_x60 : bv 32 := 0x00f6061b.
Lemma F_adler32_z_x60 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x60)%Z) : word) = Some W_adler32_z_x60.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x60 : decode_any W_adler32_z_x60 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x64 = 0x1c6a0: 00a70533 *)
Definition W_adler32_z_x64 : bv 32 := 0x00a70533.
Lemma F_adler32_z_x64 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x64)%Z) : word) = Some W_adler32_z_x64.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x64 : decode_any W_adler32_z_x64 = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x68 = 0x1c6a4: 00a5b733 *)
Definition W_adler32_z_x68 : bv 32 := 0x00a5b733.
Lemma F_adler32_z_x68 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x68)%Z) : word) = Some W_adler32_z_x68.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x68 : decode_any W_adler32_z_x68 = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x6c = 0x1c6a8: 40e00733 *)
Definition W_adler32_z_x6c : bv 32 := 0x40e00733.
Lemma F_adler32_z_x6c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x6c)%Z) : word) = Some W_adler32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x6c : decode_any W_adler32_z_x6c = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x70 = 0x1c6ac: 00c77633 *)
Definition W_adler32_z_x70 : bv 32 := 0x00c77633.
Lemma F_adler32_z_x70 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x70)%Z) : word) = Some W_adler32_z_x70.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x70 : decode_any W_adler32_z_x70 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x74 = 0x1c6b0: f000f737 *)
Definition W_adler32_z_x74 : bv 32 := 0xf000f737.
Lemma F_adler32_z_x74 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x74)%Z) : word) = Some W_adler32_z_x74.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x74 : decode_any W_adler32_z_x74 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x78 = 0x1c6b4: 00c50533 *)
Definition W_adler32_z_x78 : bv 32 := 0x00c50533.
Lemma F_adler32_z_x78 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x78)%Z) : word) = Some W_adler32_z_x78.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x78 : decode_any W_adler32_z_x78 = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x7c = 0x1c6b8: 00d506b3 *)
Definition W_adler32_z_x7c : bv 32 := 0x00d506b3.
Lemma F_adler32_z_x7c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x7c)%Z) : word) = Some W_adler32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x7c : decode_any W_adler32_z_x7c = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x80 = 0x1c6bc: 00d5b5b3 *)
Definition W_adler32_z_x80 : bv 32 := 0x00d5b5b3.
Lemma F_adler32_z_x80 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x80)%Z) : word) = Some W_adler32_z_x80.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x80 : decode_any W_adler32_z_x80 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x84 = 0x1c6c0: 01069693 *)
Definition W_adler32_z_x84 : bv 32 := 0x01069693.
Lemma F_adler32_z_x84 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x84)%Z) : word) = Some W_adler32_z_x84.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x84 : decode_any W_adler32_z_x84 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x88 = 0x1c6c4: 40b005b3 *)
Definition W_adler32_z_x88 : bv 32 := 0x40b005b3.
Lemma F_adler32_z_x88 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x88)%Z) : word) = Some W_adler32_z_x88.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x88 : decode_any W_adler32_z_x88 = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8c = 0x1c6c8: 00471713 *)
Definition W_adler32_z_x8c : bv 32 := 0x00471713.
Lemma F_adler32_z_x8c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x8c)%Z) : word) = Some W_adler32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8c : decode_any W_adler32_z_x8c = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x90 = 0x1c6cc: 00e5f5b3 *)
Definition W_adler32_z_x90 : bv 32 := 0x00e5f5b3.
Lemma F_adler32_z_x90 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x90)%Z) : word) = Some W_adler32_z_x90.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x90 : decode_any W_adler32_z_x90 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x94 = 0x1c6d0: 00b685b3 *)
Definition W_adler32_z_x94 : bv 32 := 0x00b685b3.
Lemma F_adler32_z_x94 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x94)%Z) : word) = Some W_adler32_z_x94.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x94 : decode_any W_adler32_z_x94 = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x98 = 0x1c6d4: 00a5e533 *)
Definition W_adler32_z_x98 : bv 32 := 0x00a5e533.
Lemma F_adler32_z_x98 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x98)%Z) : word) = Some W_adler32_z_x98.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x98 : decode_any W_adler32_z_x98 = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x9c = 0x1c6d8: 4540006f *)
Definition W_adler32_z_x9c : bv 32 := 0x4540006f.
Lemma F_adler32_z_x9c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x9c)%Z) : word) = Some W_adler32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x9c : decode_any W_adler32_z_x9c = Some (Jal 0 1108, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa0 = 0x1c6dc: 44058863 *)
Definition W_adler32_z_xa0 : bv 32 := 0x44058863.
Lemma F_adler32_z_xa0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xa0)%Z) : word) = Some W_adler32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa0 : decode_any W_adler32_z_xa0 = Some (Branch BC_EQ 11 0 1104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa4 = 0x1c6e0: 01000513 *)
Definition W_adler32_z_xa4 : bv 32 := 0x01000513.
Lemma F_adler32_z_xa4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xa4)%Z) : word) = Some W_adler32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa4 : decode_any W_adler32_z_xa4 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa8 = 0x1c6e4: 08a67a63 *)
Definition W_adler32_z_xa8 : bv 32 := 0x08a67a63.
Lemma F_adler32_z_xa8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xa8)%Z) : word) = Some W_adler32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa8 : decode_any W_adler32_z_xa8 = Some (Branch BC_GEU 12 10 148, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xac = 0x1c6e8: 02060e63 *)
Definition W_adler32_z_xac : bv 32 := 0x02060e63.
Lemma F_adler32_z_xac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xac)%Z) : word) = Some W_adler32_z_xac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xac : decode_any W_adler32_z_xac = Some (Branch BC_EQ 12 0 60, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb0 = 0x1c6ec: fff5c513 *)
Definition W_adler32_z_xb0 : bv 32 := 0xfff5c513.
Lemma F_adler32_z_xb0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xb0)%Z) : word) = Some W_adler32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb0 : decode_any W_adler32_z_xb0 = Some (OpImm ALU_XOR 10 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb4 = 0x1c6f0: fff60613 *)
Definition W_adler32_z_xb4 : bv 32 := 0xfff60613.
Lemma F_adler32_z_xb4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xb4)%Z) : word) = Some W_adler32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb4 : decode_any W_adler32_z_xb4 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb8 = 0x1c6f4: 00c56463 *)
Definition W_adler32_z_xb8 : bv 32 := 0x00c56463.
Lemma F_adler32_z_xb8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xb8)%Z) : word) = Some W_adler32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb8 : decode_any W_adler32_z_xb8 = Some (Branch BC_LTU 10 12 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xbc = 0x1c6f8: 00060513 *)
Definition W_adler32_z_xbc : bv 32 := 0x00060513.
Lemma F_adler32_z_xbc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xbc)%Z) : word) = Some W_adler32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xbc : decode_any W_adler32_z_xbc = Some (OpImm ALU_ADD 10 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc0 = 0x1c6fc: 00b50533 *)
Definition W_adler32_z_xc0 : bv 32 := 0x00b50533.
Lemma F_adler32_z_xc0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xc0)%Z) : word) = Some W_adler32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc0 : decode_any W_adler32_z_xc0 = Some (Op ALU_ADD 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc4 = 0x1c700: 00150513 *)
Definition W_adler32_z_xc4 : bv 32 := 0x00150513.
Lemma F_adler32_z_xc4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xc4)%Z) : word) = Some W_adler32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc4 : decode_any W_adler32_z_xc4 = Some (OpImm ALU_ADD 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc8 = 0x1c704: fff00613 *)
Definition W_adler32_z_xc8 : bv 32 := 0xfff00613.
Lemma F_adler32_z_xc8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xc8)%Z) : word) = Some W_adler32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc8 : decode_any W_adler32_z_xc8 = Some (OpImm ALU_ADD 12 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xcc = 0x1c708: 46c58063 *)
Definition W_adler32_z_xcc : bv 32 := 0x46c58063.
Lemma F_adler32_z_xcc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xcc)%Z) : word) = Some W_adler32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xcc : decode_any W_adler32_z_xcc = Some (Branch BC_EQ 11 12 1120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd0 = 0x1c70c: 0005c783 *)
Definition W_adler32_z_xd0 : bv 32 := 0x0005c783.
Lemma F_adler32_z_xd0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xd0)%Z) : word) = Some W_adler32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd0 : decode_any W_adler32_z_xd0 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd4 = 0x1c710: 00158813 *)
Definition W_adler32_z_xd4 : bv 32 := 0x00158813.
Lemma F_adler32_z_xd4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xd4)%Z) : word) = Some W_adler32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd4 : decode_any W_adler32_z_xd4 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd8 = 0x1c714: 00f70733 *)
Definition W_adler32_z_xd8 : bv 32 := 0x00f70733.
Lemma F_adler32_z_xd8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xd8)%Z) : word) = Some W_adler32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd8 : decode_any W_adler32_z_xd8 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xdc = 0x1c718: 00d706b3 *)
Definition W_adler32_z_xdc : bv 32 := 0x00d706b3.
Lemma F_adler32_z_xdc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xdc)%Z) : word) = Some W_adler32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xdc : decode_any W_adler32_z_xdc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe0 = 0x1c71c: 00080593 *)
Definition W_adler32_z_xe0 : bv 32 := 0x00080593.
Lemma F_adler32_z_xe0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xe0)%Z) : word) = Some W_adler32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe0 : decode_any W_adler32_z_xe0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe4 = 0x1c720: fea814e3 *)
Definition W_adler32_z_xe4 : bv 32 := 0xfea814e3.
Lemma F_adler32_z_xe4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xe4)%Z) : word) = Some W_adler32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe4 : decode_any W_adler32_z_xe4 = Some (Branch BC_NE 16 10 8168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe8 = 0x1c724: 00010537 *)
Definition W_adler32_z_xe8 : bv 32 := 0x00010537.
Lemma F_adler32_z_xe8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xe8)%Z) : word) = Some W_adler32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe8 : decode_any W_adler32_z_xe8 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xec = 0x1c728: ffff05b7 *)
Definition W_adler32_z_xec : bv 32 := 0xffff05b7.
Lemma F_adler32_z_xec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xec)%Z) : word) = Some W_adler32_z_xec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xec : decode_any W_adler32_z_xec = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf0 = 0x1c72c: ffff4617 *)
Definition W_adler32_z_xf0 : bv 32 := 0xffff4617.
Lemma F_adler32_z_xf0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xf0)%Z) : word) = Some W_adler32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf0 : decode_any W_adler32_z_xf0 = Some (Auipc 12 1048564, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf4 = 0x1c730: ff05079b *)
Definition W_adler32_z_xf4 : bv 32 := 0xff05079b.
Lemma F_adler32_z_xf4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xf4)%Z) : word) = Some W_adler32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf4 : decode_any W_adler32_z_xf4 = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf8 = 0x1c734: 00f5859b *)
Definition W_adler32_z_xf8 : bv 32 := 0x00f5859b.
Lemma F_adler32_z_xf8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xf8)%Z) : word) = Some W_adler32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf8 : decode_any W_adler32_z_xf8 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xfc = 0x1c738: 24c63603 *)
Definition W_adler32_z_xfc : bv 32 := 0x24c63603.
Lemma F_adler32_z_xfc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0xfc)%Z) : word) = Some W_adler32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xfc : decode_any W_adler32_z_xfc = Some (Load SZ8 true 12 12 588, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x100 = 0x1c73c: 00e7b7b3 *)
Definition W_adler32_z_x100 : bv 32 := 0x00e7b7b3.
Lemma F_adler32_z_x100 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x100)%Z) : word) = Some W_adler32_z_x100.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x100 : decode_any W_adler32_z_x100 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x104 = 0x1c740: 40f007b3 *)
Definition W_adler32_z_x104 : bv 32 := 0x40f007b3.
Lemma F_adler32_z_x104 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x104)%Z) : word) = Some W_adler32_z_x104.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x104 : decode_any W_adler32_z_x104 = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x108 = 0x1c744: 00b7f5b3 *)
Definition W_adler32_z_x108 : bv 32 := 0x00b7f5b3.
Lemma F_adler32_z_x108 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x108)%Z) : word) = Some W_adler32_z_x108.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x108 : decode_any W_adler32_z_x108 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10c = 0x1c748: 00b705b3 *)
Definition W_adler32_z_x10c : bv 32 := 0x00b705b3.
Lemma F_adler32_z_x10c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x10c)%Z) : word) = Some W_adler32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10c : decode_any W_adler32_z_x10c = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x110 = 0x1c74c: 02c6b633 *)
Definition W_adler32_z_x110 : bv 32 := 0x02c6b633.
Lemma F_adler32_z_x110 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x110)%Z) : word) = Some W_adler32_z_x110.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x110 : decode_any W_adler32_z_x110 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x114 = 0x1c750: 40c68733 *)
Definition W_adler32_z_x114 : bv 32 := 0x40c68733.
Lemma F_adler32_z_x114 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x114)%Z) : word) = Some W_adler32_z_x114.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x114 : decode_any W_adler32_z_x114 = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x118 = 0x1c754: 00175713 *)
Definition W_adler32_z_x118 : bv 32 := 0x00175713.
Lemma F_adler32_z_x118 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x118)%Z) : word) = Some W_adler32_z_x118.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x118 : decode_any W_adler32_z_x118 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x11c = 0x1c758: 00c70633 *)
Definition W_adler32_z_x11c : bv 32 := 0x00c70633.
Lemma F_adler32_z_x11c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x11c)%Z) : word) = Some W_adler32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x11c : decode_any W_adler32_z_x11c = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x120 = 0x1c75c: 00f65613 *)
Definition W_adler32_z_x120 : bv 32 := 0x00f65613.
Lemma F_adler32_z_x120 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x120)%Z) : word) = Some W_adler32_z_x120.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x120 : decode_any W_adler32_z_x120 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x124 = 0x1c760: ff15051b *)
Definition W_adler32_z_x124 : bv 32 := 0xff15051b.
Lemma F_adler32_z_x124 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x124)%Z) : word) = Some W_adler32_z_x124.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x124 : decode_any W_adler32_z_x124 = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x128 = 0x1c764: 02a60533 *)
Definition W_adler32_z_x128 : bv 32 := 0x02a60533.
Lemma F_adler32_z_x128 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x128)%Z) : word) = Some W_adler32_z_x128.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x128 : decode_any W_adler32_z_x128 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x12c = 0x1c768: 40a686b3 *)
Definition W_adler32_z_x12c : bv 32 := 0x40a686b3.
Lemma F_adler32_z_x12c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x12c)%Z) : word) = Some W_adler32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x12c : decode_any W_adler32_z_x12c = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x130 = 0x1c76c: 01069513 *)
Definition W_adler32_z_x130 : bv 32 := 0x01069513.
Lemma F_adler32_z_x130 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x130)%Z) : word) = Some W_adler32_z_x130.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x130 : decode_any W_adler32_z_x130 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x134 = 0x1c770: 00b56533 *)
Definition W_adler32_z_x134 : bv 32 := 0x00b56533.
Lemma F_adler32_z_x134 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x134)%Z) : word) = Some W_adler32_z_x134.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x134 : decode_any W_adler32_z_x134 = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x138 = 0x1c774: 3b80006f *)
Definition W_adler32_z_x138 : bv 32 := 0x3b80006f.
Lemma F_adler32_z_x138 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x138)%Z) : word) = Some W_adler32_z_x138.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x138 : decode_any W_adler32_z_x138 = Some (Jal 0 952, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x13c = 0x1c778: 00465513 *)
Definition W_adler32_z_x13c : bv 32 := 0x00465513.
Lemma F_adler32_z_x13c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x13c)%Z) : word) = Some W_adler32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x13c : decode_any W_adler32_z_x13c = Some (ShiftImm ALU_SRL 10 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x140 = 0x1c77c: 15b00793 *)
Definition W_adler32_z_x140 : bv 32 := 0x15b00793.
Lemma F_adler32_z_x140 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x140)%Z) : word) = Some W_adler32_z_x140.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x140 : decode_any W_adler32_z_x140 = Some (OpImm ALU_ADD 15 0 347, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x144 = 0x1c780: 1ef56063 *)
Definition W_adler32_z_x144 : bv 32 := 0x1ef56063.
Lemma F_adler32_z_x144 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x144)%Z) : word) = Some W_adler32_z_x144.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x144 : decode_any W_adler32_z_x144 = Some (Branch BC_LTU 10 15 480, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x148 = 0x1c784: fffffab7 *)
Definition W_adler32_z_x148 : bv 32 := 0xfffffab7.
Lemma F_adler32_z_x148 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x148)%Z) : word) = Some W_adler32_z_x148.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x148 : decode_any W_adler32_z_x148 = Some (Lui 21 1048575, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14c = 0x1c788: 00001b37 *)
Definition W_adler32_z_x14c : bv 32 := 0x00001b37.
Lemma F_adler32_z_x14c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x14c)%Z) : word) = Some W_adler32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14c : decode_any W_adler32_z_x14c = Some (Lui 22 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x150 = 0x1c78c: fff00513 *)
Definition W_adler32_z_x150 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x150 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x150)%Z) : word) = Some W_adler32_z_x150.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x150 : decode_any W_adler32_z_x150 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x154 = 0x1c790: ffd00793 *)
Definition W_adler32_z_x154 : bv 32 := 0xffd00793.
Lemma F_adler32_z_x154 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x154)%Z) : word) = Some W_adler32_z_x154.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x154 : decode_any W_adler32_z_x154 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x158 = 0x1c794: ffc00813 *)
Definition W_adler32_z_x158 : bv 32 := 0xffc00813.
Lemma F_adler32_z_x158 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x158)%Z) : word) = Some W_adler32_z_x158.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x158 : decode_any W_adler32_z_x158 = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x15c = 0x1c798: ffb00893 *)
Definition W_adler32_z_x15c : bv 32 := 0xffb00893.
Lemma F_adler32_z_x15c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x15c)%Z) : word) = Some W_adler32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x15c : decode_any W_adler32_z_x15c = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x160 = 0x1c79c: ffa00293 *)
Definition W_adler32_z_x160 : bv 32 := 0xffa00293.
Lemma F_adler32_z_x160 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x160)%Z) : word) = Some W_adler32_z_x160.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x160 : decode_any W_adler32_z_x160 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x164 = 0x1c7a0: ff900313 *)
Definition W_adler32_z_x164 : bv 32 := 0xff900313.
Lemma F_adler32_z_x164 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x164)%Z) : word) = Some W_adler32_z_x164.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x164 : decode_any W_adler32_z_x164 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x168 = 0x1c7a4: ff800393 *)
Definition W_adler32_z_x168 : bv 32 := 0xff800393.
Lemma F_adler32_z_x168 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x168)%Z) : word) = Some W_adler32_z_x168.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x168 : decode_any W_adler32_z_x168 = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x16c = 0x1c7a8: ff700e13 *)
Definition W_adler32_z_x16c : bv 32 := 0xff700e13.
Lemma F_adler32_z_x16c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x16c)%Z) : word) = Some W_adler32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x16c : decode_any W_adler32_z_x16c = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x170 = 0x1c7ac: ff600e93 *)
Definition W_adler32_z_x170 : bv 32 := 0xff600e93.
Lemma F_adler32_z_x170 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x170)%Z) : word) = Some W_adler32_z_x170.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x170 : decode_any W_adler32_z_x170 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x174 = 0x1c7b0: ff500f13 *)
Definition W_adler32_z_x174 : bv 32 := 0xff500f13.
Lemma F_adler32_z_x174 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x174)%Z) : word) = Some W_adler32_z_x174.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x174 : decode_any W_adler32_z_x174 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x178 = 0x1c7b4: ff400f93 *)
Definition W_adler32_z_x178 : bv 32 := 0xff400f93.
Lemma F_adler32_z_x178 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x178)%Z) : word) = Some W_adler32_z_x178.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x178 : decode_any W_adler32_z_x178 = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x17c = 0x1c7b8: ff300413 *)
Definition W_adler32_z_x17c : bv 32 := 0xff300413.
Lemma F_adler32_z_x17c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x17c)%Z) : word) = Some W_adler32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x17c : decode_any W_adler32_z_x17c = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x180 = 0x1c7bc: ff200493 *)
Definition W_adler32_z_x180 : bv 32 := 0xff200493.
Lemma F_adler32_z_x180 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x180)%Z) : word) = Some W_adler32_z_x180.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x180 : decode_any W_adler32_z_x180 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x184 = 0x1c7c0: ff100913 *)
Definition W_adler32_z_x184 : bv 32 := 0xff100913.
Lemma F_adler32_z_x184 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x184)%Z) : word) = Some W_adler32_z_x184.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x184 : decode_any W_adler32_z_x184 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x188 = 0x1c7c4: ff000993 *)
Definition W_adler32_z_x188 : bv 32 := 0xff000993.
Lemma F_adler32_z_x188 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x188)%Z) : word) = Some W_adler32_z_x188.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x188 : decode_any W_adler32_z_x188 = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18c = 0x1c7c8: fef00a13 *)
Definition W_adler32_z_x18c : bv 32 := 0xfef00a13.
Lemma F_adler32_z_x18c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x18c)%Z) : word) = Some W_adler32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18c : decode_any W_adler32_z_x18c = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x190 = 0x1c7cc: ffff4b97 *)
Definition W_adler32_z_x190 : bv 32 := 0xffff4b97.
Lemma F_adler32_z_x190 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x190)%Z) : word) = Some W_adler32_z_x190.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x190 : decode_any W_adler32_z_x190 = Some (Auipc 23 1048564, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x194 = 0x1c7d0: a50a8a9b *)
Definition W_adler32_z_x194 : bv 32 := 0xa50a8a9b.
Lemma F_adler32_z_x194 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x194)%Z) : word) = Some W_adler32_z_x194.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x194 : decode_any W_adler32_z_x194 = Some (OpImm32 21 21 2640, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x198 = 0x1c7d4: 01513823 *)
Definition W_adler32_z_x198 : bv 32 := 0x01513823.
Lemma F_adler32_z_x198 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x198)%Z) : word) = Some W_adler32_z_x198.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x198 : decode_any W_adler32_z_x198 = Some (Store SZ8 2 21 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x19c = 0x1c7d8: 5b0b0a9b *)
Definition W_adler32_z_x19c : bv 32 := 0x5b0b0a9b.
Lemma F_adler32_z_x19c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x19c)%Z) : word) = Some W_adler32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x19c : decode_any W_adler32_z_x19c = Some (OpImm32 21 22 1456, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a0 = 0x1c7dc: 01513423 *)
Definition W_adler32_z_x1a0 : bv 32 := 0x01513423.
Lemma F_adler32_z_x1a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1a0)%Z) : word) = Some W_adler32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a0 : decode_any W_adler32_z_x1a0 = Some (Store SZ8 2 21 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a4 = 0x1c7e0: 1acbbb83 *)
Definition W_adler32_z_x1a4 : bv 32 := 0x1acbbb83.
Lemma F_adler32_z_x1a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1a4)%Z) : word) = Some W_adler32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a4 : decode_any W_adler32_z_x1a4 = Some (Load SZ8 true 23 23 428, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a8 = 0x1c7e4: 00010c37 *)
Definition W_adler32_z_x1a8 : bv 32 := 0x00010c37.
Lemma F_adler32_z_x1a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1a8)%Z) : word) = Some W_adler32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a8 : decode_any W_adler32_z_x1a8 = Some (Lui 24 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ac = 0x1c7e8: ff1c0c1b *)
Definition W_adler32_z_x1ac : bv 32 := 0xff1c0c1b.
Lemma F_adler32_z_x1ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1ac)%Z) : word) = Some W_adler32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ac : decode_any W_adler32_z_x1ac = Some (OpImm32 24 24 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b0 = 0x1c7ec: 00058d13 *)
Definition W_adler32_z_x1b0 : bv 32 := 0x00058d13.
Lemma F_adler32_z_x1b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1b0)%Z) : word) = Some W_adler32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b0 : decode_any W_adler32_z_x1b0 = Some (OpImm ALU_ADD 26 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b4 = 0x1c7f0: 01013583 *)
Definition W_adler32_z_x1b4 : bv 32 := 0x01013583.
Lemma F_adler32_z_x1b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1b4)%Z) : word) = Some W_adler32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b4 : decode_any W_adler32_z_x1b4 = Some (Load SZ8 true 11 2 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b8 = 0x1c7f4: 00b60633 *)
Definition W_adler32_z_x1b8 : bv 32 := 0x00b60633.
Lemma F_adler32_z_x1b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1b8)%Z) : word) = Some W_adler32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b8 : decode_any W_adler32_z_x1b8 = Some (Op ALU_ADD 12 12 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1bc = 0x1c7f8: 00813583 *)
Definition W_adler32_z_x1bc : bv 32 := 0x00813583.
Lemma F_adler32_z_x1bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1bc)%Z) : word) = Some W_adler32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1bc : decode_any W_adler32_z_x1bc = Some (Load SZ8 true 11 2 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c0 = 0x1c7fc: 00bd05b3 *)
Definition W_adler32_z_x1c0 : bv 32 := 0x00bd05b3.
Lemma F_adler32_z_x1c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1c0)%Z) : word) = Some W_adler32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c0 : decode_any W_adler32_z_x1c0 = Some (Op ALU_ADD 11 26 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c4 = 0x1c800: ea500d93 *)
Definition W_adler32_z_x1c4 : bv 32 := 0xea500d93.
Lemma F_adler32_z_x1c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1c4)%Z) : word) = Some W_adler32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c4 : decode_any W_adler32_z_x1c4 = Some (OpImm ALU_ADD 27 0 3749, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c8 = 0x1c804: 36ad0263 *)
Definition W_adler32_z_x1c8 : bv 32 := 0x36ad0263.
Lemma F_adler32_z_x1c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1c8)%Z) : word) = Some W_adler32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c8 : decode_any W_adler32_z_x1c8 = Some (Branch BC_EQ 26 10 868, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1cc = 0x1c808: 37a7e063 *)
Definition W_adler32_z_x1cc : bv 32 := 0x37a7e063.
Lemma F_adler32_z_x1cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1cc)%Z) : word) = Some W_adler32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1cc : decode_any W_adler32_z_x1cc = Some (Branch BC_LTU 15 26 864, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d0 = 0x1c80c: 35a86e63 *)
Definition W_adler32_z_x1d0 : bv 32 := 0x35a86e63.
Lemma F_adler32_z_x1d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1d0)%Z) : word) = Some W_adler32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d0 : decode_any W_adler32_z_x1d0 = Some (Branch BC_LTU 16 26 860, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d4 = 0x1c810: 35a8ec63 *)
Definition W_adler32_z_x1d4 : bv 32 := 0x35a8ec63.
Lemma F_adler32_z_x1d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1d4)%Z) : word) = Some W_adler32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d4 : decode_any W_adler32_z_x1d4 = Some (Branch BC_LTU 17 26 856, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d8 = 0x1c814: 35a2ea63 *)
Definition W_adler32_z_x1d8 : bv 32 := 0x35a2ea63.
Lemma F_adler32_z_x1d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1d8)%Z) : word) = Some W_adler32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d8 : decode_any W_adler32_z_x1d8 = Some (Branch BC_LTU 5 26 852, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1dc = 0x1c818: 35a36863 *)
Definition W_adler32_z_x1dc : bv 32 := 0x35a36863.
Lemma F_adler32_z_x1dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1dc)%Z) : word) = Some W_adler32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1dc : decode_any W_adler32_z_x1dc = Some (Branch BC_LTU 6 26 848, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e0 = 0x1c81c: 35a3e663 *)
Definition W_adler32_z_x1e0 : bv 32 := 0x35a3e663.
Lemma F_adler32_z_x1e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1e0)%Z) : word) = Some W_adler32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e0 : decode_any W_adler32_z_x1e0 = Some (Branch BC_LTU 7 26 844, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e4 = 0x1c820: 35ae6463 *)
Definition W_adler32_z_x1e4 : bv 32 := 0x35ae6463.
Lemma F_adler32_z_x1e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1e4)%Z) : word) = Some W_adler32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e4 : decode_any W_adler32_z_x1e4 = Some (Branch BC_LTU 28 26 840, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e8 = 0x1c824: 35aee263 *)
Definition W_adler32_z_x1e8 : bv 32 := 0x35aee263.
Lemma F_adler32_z_x1e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1e8)%Z) : word) = Some W_adler32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e8 : decode_any W_adler32_z_x1e8 = Some (Branch BC_LTU 29 26 836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ec = 0x1c828: 35af6063 *)
Definition W_adler32_z_x1ec : bv 32 := 0x35af6063.
Lemma F_adler32_z_x1ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1ec)%Z) : word) = Some W_adler32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ec : decode_any W_adler32_z_x1ec = Some (Branch BC_LTU 30 26 832, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f0 = 0x1c82c: 33afee63 *)
Definition W_adler32_z_x1f0 : bv 32 := 0x33afee63.
Lemma F_adler32_z_x1f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1f0)%Z) : word) = Some W_adler32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f0 : decode_any W_adler32_z_x1f0 = Some (Branch BC_LTU 31 26 828, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f4 = 0x1c830: 33a46c63 *)
Definition W_adler32_z_x1f4 : bv 32 := 0x33a46c63.
Lemma F_adler32_z_x1f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1f4)%Z) : word) = Some W_adler32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f4 : decode_any W_adler32_z_x1f4 = Some (Branch BC_LTU 8 26 824, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f8 = 0x1c834: 33a4ea63 *)
Definition W_adler32_z_x1f8 : bv 32 := 0x33a4ea63.
Lemma F_adler32_z_x1f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1f8)%Z) : word) = Some W_adler32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f8 : decode_any W_adler32_z_x1f8 = Some (Branch BC_LTU 9 26 820, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1fc = 0x1c838: 33a96863 *)
Definition W_adler32_z_x1fc : bv 32 := 0x33a96863.
Lemma F_adler32_z_x1fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x1fc)%Z) : word) = Some W_adler32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1fc : decode_any W_adler32_z_x1fc = Some (Branch BC_LTU 18 26 816, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x200 = 0x1c83c: 33a9e663 *)
Definition W_adler32_z_x200 : bv 32 := 0x33a9e663.
Lemma F_adler32_z_x200 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x200)%Z) : word) = Some W_adler32_z_x200.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x200 : decode_any W_adler32_z_x200 = Some (Branch BC_LTU 19 26 812, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x204 = 0x1c840: 33aa6463 *)
Definition W_adler32_z_x204 : bv 32 := 0x33aa6463.
Lemma F_adler32_z_x204 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x204)%Z) : word) = Some W_adler32_z_x204.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x204 : decode_any W_adler32_z_x204 = Some (Branch BC_LTU 20 26 808, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x208 = 0x1c844: 000d4083 *)
Definition W_adler32_z_x208 : bv 32 := 0x000d4083.
Lemma F_adler32_z_x208 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x208)%Z) : word) = Some W_adler32_z_x208.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x208 : decode_any W_adler32_z_x208 = Some (Load SZ1 false 1 26 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20c = 0x1c848: 001d4c83 *)
Definition W_adler32_z_x20c : bv 32 := 0x001d4c83.
Lemma F_adler32_z_x20c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x20c)%Z) : word) = Some W_adler32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20c : decode_any W_adler32_z_x20c = Some (Load SZ1 false 25 26 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x210 = 0x1c84c: 002d4a83 *)
Definition W_adler32_z_x210 : bv 32 := 0x002d4a83.
Lemma F_adler32_z_x210 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x210)%Z) : word) = Some W_adler32_z_x210.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x210 : decode_any W_adler32_z_x210 = Some (Load SZ1 false 21 26 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x214 = 0x1c850: 003d4b03 *)
Definition W_adler32_z_x214 : bv 32 := 0x003d4b03.
Lemma F_adler32_z_x214 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x214)%Z) : word) = Some W_adler32_z_x214.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x214 : decode_any W_adler32_z_x214 = Some (Load SZ1 false 22 26 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x218 = 0x1c854: 00170733 *)
Definition W_adler32_z_x218 : bv 32 := 0x00170733.
Lemma F_adler32_z_x218 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x218)%Z) : word) = Some W_adler32_z_x218.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x218 : decode_any W_adler32_z_x218 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x21c = 0x1c858: 00d706b3 *)
Definition W_adler32_z_x21c : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x21c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x21c)%Z) : word) = Some W_adler32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x21c : decode_any W_adler32_z_x21c = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x220 = 0x1c85c: 01970733 *)
Definition W_adler32_z_x220 : bv 32 := 0x01970733.
Lemma F_adler32_z_x220 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x220)%Z) : word) = Some W_adler32_z_x220.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x220 : decode_any W_adler32_z_x220 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x224 = 0x1c860: 00e686b3 *)
Definition W_adler32_z_x224 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x224 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x224)%Z) : word) = Some W_adler32_z_x224.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x224 : decode_any W_adler32_z_x224 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x228 = 0x1c864: 01570733 *)
Definition W_adler32_z_x228 : bv 32 := 0x01570733.
Lemma F_adler32_z_x228 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x228)%Z) : word) = Some W_adler32_z_x228.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x228 : decode_any W_adler32_z_x228 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x22c = 0x1c868: 00e686b3 *)
Definition W_adler32_z_x22c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x22c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x22c)%Z) : word) = Some W_adler32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x22c : decode_any W_adler32_z_x22c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x230 = 0x1c86c: 01670733 *)
Definition W_adler32_z_x230 : bv 32 := 0x01670733.
Lemma F_adler32_z_x230 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x230)%Z) : word) = Some W_adler32_z_x230.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x230 : decode_any W_adler32_z_x230 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x234 = 0x1c870: 004d4a83 *)
Definition W_adler32_z_x234 : bv 32 := 0x004d4a83.
Lemma F_adler32_z_x234 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x234)%Z) : word) = Some W_adler32_z_x234.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x234 : decode_any W_adler32_z_x234 = Some (Load SZ1 false 21 26 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x238 = 0x1c874: 005d4b03 *)
Definition W_adler32_z_x238 : bv 32 := 0x005d4b03.
Lemma F_adler32_z_x238 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x238)%Z) : word) = Some W_adler32_z_x238.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x238 : decode_any W_adler32_z_x238 = Some (Load SZ1 false 22 26 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x23c = 0x1c878: 006d4c83 *)
Definition W_adler32_z_x23c : bv 32 := 0x006d4c83.
Lemma F_adler32_z_x23c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x23c)%Z) : word) = Some W_adler32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x23c : decode_any W_adler32_z_x23c = Some (Load SZ1 false 25 26 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x240 = 0x1c87c: 007d4083 *)
Definition W_adler32_z_x240 : bv 32 := 0x007d4083.
Lemma F_adler32_z_x240 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x240)%Z) : word) = Some W_adler32_z_x240.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x240 : decode_any W_adler32_z_x240 = Some (Load SZ1 false 1 26 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x244 = 0x1c880: 00e686b3 *)
Definition W_adler32_z_x244 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x244 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x244)%Z) : word) = Some W_adler32_z_x244.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x244 : decode_any W_adler32_z_x244 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x248 = 0x1c884: 01570733 *)
Definition W_adler32_z_x248 : bv 32 := 0x01570733.
Lemma F_adler32_z_x248 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x248)%Z) : word) = Some W_adler32_z_x248.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x248 : decode_any W_adler32_z_x248 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24c = 0x1c888: 00e686b3 *)
Definition W_adler32_z_x24c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x24c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x24c)%Z) : word) = Some W_adler32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24c : decode_any W_adler32_z_x24c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x250 = 0x1c88c: 01670733 *)
Definition W_adler32_z_x250 : bv 32 := 0x01670733.
Lemma F_adler32_z_x250 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x250)%Z) : word) = Some W_adler32_z_x250.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x250 : decode_any W_adler32_z_x250 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x254 = 0x1c890: 00e686b3 *)
Definition W_adler32_z_x254 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x254 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x254)%Z) : word) = Some W_adler32_z_x254.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x254 : decode_any W_adler32_z_x254 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x258 = 0x1c894: 01970733 *)
Definition W_adler32_z_x258 : bv 32 := 0x01970733.
Lemma F_adler32_z_x258 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x258)%Z) : word) = Some W_adler32_z_x258.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x258 : decode_any W_adler32_z_x258 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x25c = 0x1c898: 00e686b3 *)
Definition W_adler32_z_x25c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x25c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x25c)%Z) : word) = Some W_adler32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x25c : decode_any W_adler32_z_x25c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x260 = 0x1c89c: 00170733 *)
Definition W_adler32_z_x260 : bv 32 := 0x00170733.
Lemma F_adler32_z_x260 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x260)%Z) : word) = Some W_adler32_z_x260.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x260 : decode_any W_adler32_z_x260 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x264 = 0x1c8a0: 008d4a83 *)
Definition W_adler32_z_x264 : bv 32 := 0x008d4a83.
Lemma F_adler32_z_x264 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x264)%Z) : word) = Some W_adler32_z_x264.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x264 : decode_any W_adler32_z_x264 = Some (Load SZ1 false 21 26 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x268 = 0x1c8a4: 009d4b03 *)
Definition W_adler32_z_x268 : bv 32 := 0x009d4b03.
Lemma F_adler32_z_x268 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x268)%Z) : word) = Some W_adler32_z_x268.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x268 : decode_any W_adler32_z_x268 = Some (Load SZ1 false 22 26 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x26c = 0x1c8a8: 00ad4c83 *)
Definition W_adler32_z_x26c : bv 32 := 0x00ad4c83.
Lemma F_adler32_z_x26c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x26c)%Z) : word) = Some W_adler32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x26c : decode_any W_adler32_z_x26c = Some (Load SZ1 false 25 26 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x270 = 0x1c8ac: 00bd4083 *)
Definition W_adler32_z_x270 : bv 32 := 0x00bd4083.
Lemma F_adler32_z_x270 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x270)%Z) : word) = Some W_adler32_z_x270.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x270 : decode_any W_adler32_z_x270 = Some (Load SZ1 false 1 26 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x274 = 0x1c8b0: 00e686b3 *)
Definition W_adler32_z_x274 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x274 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x274)%Z) : word) = Some W_adler32_z_x274.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x274 : decode_any W_adler32_z_x274 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x278 = 0x1c8b4: 01570733 *)
Definition W_adler32_z_x278 : bv 32 := 0x01570733.
Lemma F_adler32_z_x278 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x278)%Z) : word) = Some W_adler32_z_x278.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x278 : decode_any W_adler32_z_x278 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x27c = 0x1c8b8: 00e686b3 *)
Definition W_adler32_z_x27c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x27c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x27c)%Z) : word) = Some W_adler32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x27c : decode_any W_adler32_z_x27c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x280 = 0x1c8bc: 01670733 *)
Definition W_adler32_z_x280 : bv 32 := 0x01670733.
Lemma F_adler32_z_x280 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x280)%Z) : word) = Some W_adler32_z_x280.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x280 : decode_any W_adler32_z_x280 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x284 = 0x1c8c0: 00e686b3 *)
Definition W_adler32_z_x284 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x284 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x284)%Z) : word) = Some W_adler32_z_x284.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x284 : decode_any W_adler32_z_x284 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x288 = 0x1c8c4: 01970733 *)
Definition W_adler32_z_x288 : bv 32 := 0x01970733.
Lemma F_adler32_z_x288 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x288)%Z) : word) = Some W_adler32_z_x288.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x288 : decode_any W_adler32_z_x288 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28c = 0x1c8c8: 00e686b3 *)
Definition W_adler32_z_x28c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x28c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x28c)%Z) : word) = Some W_adler32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28c : decode_any W_adler32_z_x28c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x290 = 0x1c8cc: 00170733 *)
Definition W_adler32_z_x290 : bv 32 := 0x00170733.
Lemma F_adler32_z_x290 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x290)%Z) : word) = Some W_adler32_z_x290.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x290 : decode_any W_adler32_z_x290 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x294 = 0x1c8d0: 00cd4a83 *)
Definition W_adler32_z_x294 : bv 32 := 0x00cd4a83.
Lemma F_adler32_z_x294 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x294)%Z) : word) = Some W_adler32_z_x294.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x294 : decode_any W_adler32_z_x294 = Some (Load SZ1 false 21 26 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x298 = 0x1c8d4: 00dd4b03 *)
Definition W_adler32_z_x298 : bv 32 := 0x00dd4b03.
Lemma F_adler32_z_x298 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x298)%Z) : word) = Some W_adler32_z_x298.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x298 : decode_any W_adler32_z_x298 = Some (Load SZ1 false 22 26 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x29c = 0x1c8d8: 00ed4c83 *)
Definition W_adler32_z_x29c : bv 32 := 0x00ed4c83.
Lemma F_adler32_z_x29c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x29c)%Z) : word) = Some W_adler32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x29c : decode_any W_adler32_z_x29c = Some (Load SZ1 false 25 26 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a0 = 0x1c8dc: 00fd4083 *)
Definition W_adler32_z_x2a0 : bv 32 := 0x00fd4083.
Lemma F_adler32_z_x2a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2a0)%Z) : word) = Some W_adler32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a0 : decode_any W_adler32_z_x2a0 = Some (Load SZ1 false 1 26 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a4 = 0x1c8e0: 00e686b3 *)
Definition W_adler32_z_x2a4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2a4)%Z) : word) = Some W_adler32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a4 : decode_any W_adler32_z_x2a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a8 = 0x1c8e4: 01570733 *)
Definition W_adler32_z_x2a8 : bv 32 := 0x01570733.
Lemma F_adler32_z_x2a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2a8)%Z) : word) = Some W_adler32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a8 : decode_any W_adler32_z_x2a8 = Some (Op ALU_ADD 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ac = 0x1c8e8: 00e686b3 *)
Definition W_adler32_z_x2ac : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2ac)%Z) : word) = Some W_adler32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ac : decode_any W_adler32_z_x2ac = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b0 = 0x1c8ec: 01670733 *)
Definition W_adler32_z_x2b0 : bv 32 := 0x01670733.
Lemma F_adler32_z_x2b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2b0)%Z) : word) = Some W_adler32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b0 : decode_any W_adler32_z_x2b0 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b4 = 0x1c8f0: 00e686b3 *)
Definition W_adler32_z_x2b4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2b4)%Z) : word) = Some W_adler32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b4 : decode_any W_adler32_z_x2b4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b8 = 0x1c8f4: 01970733 *)
Definition W_adler32_z_x2b8 : bv 32 := 0x01970733.
Lemma F_adler32_z_x2b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2b8)%Z) : word) = Some W_adler32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b8 : decode_any W_adler32_z_x2b8 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2bc = 0x1c8f8: 001d8d9b *)
Definition W_adler32_z_x2bc : bv 32 := 0x001d8d9b.
Lemma F_adler32_z_x2bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2bc)%Z) : word) = Some W_adler32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2bc : decode_any W_adler32_z_x2bc = Some (OpImm32 27 27 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c0 = 0x1c8fc: 00e686b3 *)
Definition W_adler32_z_x2c0 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2c0)%Z) : word) = Some W_adler32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c0 : decode_any W_adler32_z_x2c0 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c4 = 0x1c900: 00170733 *)
Definition W_adler32_z_x2c4 : bv 32 := 0x00170733.
Lemma F_adler32_z_x2c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2c4)%Z) : word) = Some W_adler32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c4 : decode_any W_adler32_z_x2c4 = Some (Op ALU_ADD 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c8 = 0x1c904: 00e686b3 *)
Definition W_adler32_z_x2c8 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2c8)%Z) : word) = Some W_adler32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c8 : decode_any W_adler32_z_x2c8 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2cc = 0x1c908: 010d0d13 *)
Definition W_adler32_z_x2cc : bv 32 := 0x010d0d13.
Lemma F_adler32_z_x2cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2cc)%Z) : word) = Some W_adler32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2cc : decode_any W_adler32_z_x2cc = Some (OpImm ALU_ADD 26 26 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d0 = 0x1c90c: ee0d9ce3 *)
Definition W_adler32_z_x2d0 : bv 32 := 0xee0d9ce3.
Lemma F_adler32_z_x2d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2d0)%Z) : word) = Some W_adler32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d0 : decode_any W_adler32_z_x2d0 = Some (Branch BC_NE 27 0 7928, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d4 = 0x1c910: 03773ab3 *)
Definition W_adler32_z_x2d4 : bv 32 := 0x03773ab3.
Lemma F_adler32_z_x2d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2d4)%Z) : word) = Some W_adler32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d4 : decode_any W_adler32_z_x2d4 = Some (Mul M_MULHU 21 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d8 = 0x1c914: 0376bb33 *)
Definition W_adler32_z_x2d8 : bv 32 := 0x0376bb33.
Lemma F_adler32_z_x2d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2d8)%Z) : word) = Some W_adler32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d8 : decode_any W_adler32_z_x2d8 = Some (Mul M_MULHU 22 13 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2dc = 0x1c918: 41570cb3 *)
Definition W_adler32_z_x2dc : bv 32 := 0x41570cb3.
Lemma F_adler32_z_x2dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2dc)%Z) : word) = Some W_adler32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2dc : decode_any W_adler32_z_x2dc = Some (Op ALU_SUB 25 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e0 = 0x1c91c: 001cdc93 *)
Definition W_adler32_z_x2e0 : bv 32 := 0x001cdc93.
Lemma F_adler32_z_x2e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2e0)%Z) : word) = Some W_adler32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e0 : decode_any W_adler32_z_x2e0 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e4 = 0x1c920: 015c8ab3 *)
Definition W_adler32_z_x2e4 : bv 32 := 0x015c8ab3.
Lemma F_adler32_z_x2e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2e4)%Z) : word) = Some W_adler32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e4 : decode_any W_adler32_z_x2e4 = Some (Op ALU_ADD 21 25 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e8 = 0x1c924: 41668cb3 *)
Definition W_adler32_z_x2e8 : bv 32 := 0x41668cb3.
Lemma F_adler32_z_x2e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2e8)%Z) : word) = Some W_adler32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e8 : decode_any W_adler32_z_x2e8 = Some (Op ALU_SUB 25 13 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ec = 0x1c928: 001cdc93 *)
Definition W_adler32_z_x2ec : bv 32 := 0x001cdc93.
Lemma F_adler32_z_x2ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2ec)%Z) : word) = Some W_adler32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ec : decode_any W_adler32_z_x2ec = Some (ShiftImm ALU_SRL 25 25 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f0 = 0x1c92c: 016c8b33 *)
Definition W_adler32_z_x2f0 : bv 32 := 0x016c8b33.
Lemma F_adler32_z_x2f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2f0)%Z) : word) = Some W_adler32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f0 : decode_any W_adler32_z_x2f0 = Some (Op ALU_ADD 22 25 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f4 = 0x1c930: 00fada93 *)
Definition W_adler32_z_x2f4 : bv 32 := 0x00fada93.
Lemma F_adler32_z_x2f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2f4)%Z) : word) = Some W_adler32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f4 : decode_any W_adler32_z_x2f4 = Some (ShiftImm ALU_SRL 21 21 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f8 = 0x1c934: 038a8ab3 *)
Definition W_adler32_z_x2f8 : bv 32 := 0x038a8ab3.
Lemma F_adler32_z_x2f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2f8)%Z) : word) = Some W_adler32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f8 : decode_any W_adler32_z_x2f8 = Some (Mul M_MUL 21 21 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2fc = 0x1c938: 41570733 *)
Definition W_adler32_z_x2fc : bv 32 := 0x41570733.
Lemma F_adler32_z_x2fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x2fc)%Z) : word) = Some W_adler32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2fc : decode_any W_adler32_z_x2fc = Some (Op ALU_SUB 14 14 21, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x300 = 0x1c93c: 00465a93 *)
Definition W_adler32_z_x300 : bv 32 := 0x00465a93.
Lemma F_adler32_z_x300 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x300)%Z) : word) = Some W_adler32_z_x300.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x300 : decode_any W_adler32_z_x300 = Some (ShiftImm ALU_SRL 21 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x304 = 0x1c940: 00fb5b13 *)
Definition W_adler32_z_x304 : bv 32 := 0x00fb5b13.
Lemma F_adler32_z_x304 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x304)%Z) : word) = Some W_adler32_z_x304.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x304 : decode_any W_adler32_z_x304 = Some (ShiftImm ALU_SRL 22 22 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x308 = 0x1c944: 038b0b33 *)
Definition W_adler32_z_x308 : bv 32 := 0x038b0b33.
Lemma F_adler32_z_x308 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x308)%Z) : word) = Some W_adler32_z_x308.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x308 : decode_any W_adler32_z_x308 = Some (Mul M_MUL 22 22 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30c = 0x1c948: 416686b3 *)
Definition W_adler32_z_x30c : bv 32 := 0x416686b3.
Lemma F_adler32_z_x30c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x30c)%Z) : word) = Some W_adler32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30c : decode_any W_adler32_z_x30c = Some (Op ALU_SUB 13 13 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x310 = 0x1c94c: 15a00b13 *)
Definition W_adler32_z_x310 : bv 32 := 0x15a00b13.
Lemma F_adler32_z_x310 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x310)%Z) : word) = Some W_adler32_z_x310.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x310 : decode_any W_adler32_z_x310 = Some (OpImm ALU_ADD 22 0 346, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x314 = 0x1c950: e95b6ee3 *)
Definition W_adler32_z_x314 : bv 32 := 0xe95b6ee3.
Lemma F_adler32_z_x314 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x314)%Z) : word) = Some W_adler32_z_x314.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x314 : decode_any W_adler32_z_x314 = Some (Branch BC_LTU 22 21 7836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x318 = 0x1c954: 1c060863 *)
Definition W_adler32_z_x318 : bv 32 := 0x1c060863.
Lemma F_adler32_z_x318 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x318)%Z) : word) = Some W_adler32_z_x318.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x318 : decode_any W_adler32_z_x318 = Some (Branch BC_EQ 12 0 464, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x31c = 0x1c958: 01000513 *)
Definition W_adler32_z_x31c : bv 32 := 0x01000513.
Lemma F_adler32_z_x31c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x31c)%Z) : word) = Some W_adler32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x31c : decode_any W_adler32_z_x31c = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x320 = 0x1c95c: 16a66063 *)
Definition W_adler32_z_x320 : bv 32 := 0x16a66063.
Lemma F_adler32_z_x320 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x320)%Z) : word) = Some W_adler32_z_x320.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x320 : decode_any W_adler32_z_x320 = Some (Branch BC_LTU 12 10 352, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x324 = 0x1c960: fff00513 *)
Definition W_adler32_z_x324 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x324 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x324)%Z) : word) = Some W_adler32_z_x324.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x324 : decode_any W_adler32_z_x324 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x328 = 0x1c964: ffd00793 *)
Definition W_adler32_z_x328 : bv 32 := 0xffd00793.
Lemma F_adler32_z_x328 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x328)%Z) : word) = Some W_adler32_z_x328.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x328 : decode_any W_adler32_z_x328 = Some (OpImm ALU_ADD 15 0 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x32c = 0x1c968: ffc00813 *)
Definition W_adler32_z_x32c : bv 32 := 0xffc00813.
Lemma F_adler32_z_x32c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x32c)%Z) : word) = Some W_adler32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x32c : decode_any W_adler32_z_x32c = Some (OpImm ALU_ADD 16 0 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x330 = 0x1c96c: ffb00893 *)
Definition W_adler32_z_x330 : bv 32 := 0xffb00893.
Lemma F_adler32_z_x330 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x330)%Z) : word) = Some W_adler32_z_x330.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x330 : decode_any W_adler32_z_x330 = Some (OpImm ALU_ADD 17 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x334 = 0x1c970: ffa00293 *)
Definition W_adler32_z_x334 : bv 32 := 0xffa00293.
Lemma F_adler32_z_x334 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x334)%Z) : word) = Some W_adler32_z_x334.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x334 : decode_any W_adler32_z_x334 = Some (OpImm ALU_ADD 5 0 4090, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x338 = 0x1c974: ff900313 *)
Definition W_adler32_z_x338 : bv 32 := 0xff900313.
Lemma F_adler32_z_x338 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x338)%Z) : word) = Some W_adler32_z_x338.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x338 : decode_any W_adler32_z_x338 = Some (OpImm ALU_ADD 6 0 4089, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x33c = 0x1c978: ff800393 *)
Definition W_adler32_z_x33c : bv 32 := 0xff800393.
Lemma F_adler32_z_x33c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x33c)%Z) : word) = Some W_adler32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x33c : decode_any W_adler32_z_x33c = Some (OpImm ALU_ADD 7 0 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x340 = 0x1c97c: ff700e13 *)
Definition W_adler32_z_x340 : bv 32 := 0xff700e13.
Lemma F_adler32_z_x340 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x340)%Z) : word) = Some W_adler32_z_x340.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x340 : decode_any W_adler32_z_x340 = Some (OpImm ALU_ADD 28 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x344 = 0x1c980: ff600e93 *)
Definition W_adler32_z_x344 : bv 32 := 0xff600e93.
Lemma F_adler32_z_x344 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x344)%Z) : word) = Some W_adler32_z_x344.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x344 : decode_any W_adler32_z_x344 = Some (OpImm ALU_ADD 29 0 4086, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x348 = 0x1c984: ff500f13 *)
Definition W_adler32_z_x348 : bv 32 := 0xff500f13.
Lemma F_adler32_z_x348 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x348)%Z) : word) = Some W_adler32_z_x348.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x348 : decode_any W_adler32_z_x348 = Some (OpImm ALU_ADD 30 0 4085, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34c = 0x1c988: ff400f93 *)
Definition W_adler32_z_x34c : bv 32 := 0xff400f93.
Lemma F_adler32_z_x34c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x34c)%Z) : word) = Some W_adler32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34c : decode_any W_adler32_z_x34c = Some (OpImm ALU_ADD 31 0 4084, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x350 = 0x1c98c: ff300413 *)
Definition W_adler32_z_x350 : bv 32 := 0xff300413.
Lemma F_adler32_z_x350 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x350)%Z) : word) = Some W_adler32_z_x350.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x350 : decode_any W_adler32_z_x350 = Some (OpImm ALU_ADD 8 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x354 = 0x1c990: ff200493 *)
Definition W_adler32_z_x354 : bv 32 := 0xff200493.
Lemma F_adler32_z_x354 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x354)%Z) : word) = Some W_adler32_z_x354.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x354 : decode_any W_adler32_z_x354 = Some (OpImm ALU_ADD 9 0 4082, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x358 = 0x1c994: ff100913 *)
Definition W_adler32_z_x358 : bv 32 := 0xff100913.
Lemma F_adler32_z_x358 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x358)%Z) : word) = Some W_adler32_z_x358.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x358 : decode_any W_adler32_z_x358 = Some (OpImm ALU_ADD 18 0 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x35c = 0x1c998: ff000993 *)
Definition W_adler32_z_x35c : bv 32 := 0xff000993.
Lemma F_adler32_z_x35c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x35c)%Z) : word) = Some W_adler32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x35c : decode_any W_adler32_z_x35c = Some (OpImm ALU_ADD 19 0 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x360 = 0x1c99c: fef00a13 *)
Definition W_adler32_z_x360 : bv 32 := 0xfef00a13.
Lemma F_adler32_z_x360 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x360)%Z) : word) = Some W_adler32_z_x360.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x360 : decode_any W_adler32_z_x360 = Some (OpImm ALU_ADD 20 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x364 = 0x1c9a0: 00f00a93 *)
Definition W_adler32_z_x364 : bv 32 := 0x00f00a93.
Lemma F_adler32_z_x364 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x364)%Z) : word) = Some W_adler32_z_x364.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x364 : decode_any W_adler32_z_x364 = Some (OpImm ALU_ADD 21 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x368 = 0x1c9a4: 1ca58263 *)
Definition W_adler32_z_x368 : bv 32 := 0x1ca58263.
Lemma F_adler32_z_x368 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x368)%Z) : word) = Some W_adler32_z_x368.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x368 : decode_any W_adler32_z_x368 = Some (Branch BC_EQ 11 10 452, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x36c = 0x1c9a8: 1cb7e063 *)
Definition W_adler32_z_x36c : bv 32 := 0x1cb7e063.
Lemma F_adler32_z_x36c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x36c)%Z) : word) = Some W_adler32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x36c : decode_any W_adler32_z_x36c = Some (Branch BC_LTU 15 11 448, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x370 = 0x1c9ac: 1ab86e63 *)
Definition W_adler32_z_x370 : bv 32 := 0x1ab86e63.
Lemma F_adler32_z_x370 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x370)%Z) : word) = Some W_adler32_z_x370.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x370 : decode_any W_adler32_z_x370 = Some (Branch BC_LTU 16 11 444, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x374 = 0x1c9b0: 1ab8ec63 *)
Definition W_adler32_z_x374 : bv 32 := 0x1ab8ec63.
Lemma F_adler32_z_x374 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x374)%Z) : word) = Some W_adler32_z_x374.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x374 : decode_any W_adler32_z_x374 = Some (Branch BC_LTU 17 11 440, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x378 = 0x1c9b4: 1ab2ea63 *)
Definition W_adler32_z_x378 : bv 32 := 0x1ab2ea63.
Lemma F_adler32_z_x378 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x378)%Z) : word) = Some W_adler32_z_x378.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x378 : decode_any W_adler32_z_x378 = Some (Branch BC_LTU 5 11 436, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x37c = 0x1c9b8: 1ab36863 *)
Definition W_adler32_z_x37c : bv 32 := 0x1ab36863.
Lemma F_adler32_z_x37c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x37c)%Z) : word) = Some W_adler32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x37c : decode_any W_adler32_z_x37c = Some (Branch BC_LTU 6 11 432, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x380 = 0x1c9bc: 1ab3e663 *)
Definition W_adler32_z_x380 : bv 32 := 0x1ab3e663.
Lemma F_adler32_z_x380 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x380)%Z) : word) = Some W_adler32_z_x380.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x380 : decode_any W_adler32_z_x380 = Some (Branch BC_LTU 7 11 428, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x384 = 0x1c9c0: 1abe6463 *)
Definition W_adler32_z_x384 : bv 32 := 0x1abe6463.
Lemma F_adler32_z_x384 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x384)%Z) : word) = Some W_adler32_z_x384.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x384 : decode_any W_adler32_z_x384 = Some (Branch BC_LTU 28 11 424, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x388 = 0x1c9c4: 1abee263 *)
Definition W_adler32_z_x388 : bv 32 := 0x1abee263.
Lemma F_adler32_z_x388 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x388)%Z) : word) = Some W_adler32_z_x388.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x388 : decode_any W_adler32_z_x388 = Some (Branch BC_LTU 29 11 420, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38c = 0x1c9c8: 1abf6063 *)
Definition W_adler32_z_x38c : bv 32 := 0x1abf6063.
Lemma F_adler32_z_x38c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x38c)%Z) : word) = Some W_adler32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38c : decode_any W_adler32_z_x38c = Some (Branch BC_LTU 30 11 416, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x390 = 0x1c9cc: 18bfee63 *)
Definition W_adler32_z_x390 : bv 32 := 0x18bfee63.
Lemma F_adler32_z_x390 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x390)%Z) : word) = Some W_adler32_z_x390.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x390 : decode_any W_adler32_z_x390 = Some (Branch BC_LTU 31 11 412, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x394 = 0x1c9d0: 18b46c63 *)
Definition W_adler32_z_x394 : bv 32 := 0x18b46c63.
Lemma F_adler32_z_x394 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x394)%Z) : word) = Some W_adler32_z_x394.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x394 : decode_any W_adler32_z_x394 = Some (Branch BC_LTU 8 11 408, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x398 = 0x1c9d4: 18b4ea63 *)
Definition W_adler32_z_x398 : bv 32 := 0x18b4ea63.
Lemma F_adler32_z_x398 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x398)%Z) : word) = Some W_adler32_z_x398.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x398 : decode_any W_adler32_z_x398 = Some (Branch BC_LTU 9 11 404, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x39c = 0x1c9d8: 18b96863 *)
Definition W_adler32_z_x39c : bv 32 := 0x18b96863.
Lemma F_adler32_z_x39c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x39c)%Z) : word) = Some W_adler32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x39c : decode_any W_adler32_z_x39c = Some (Branch BC_LTU 18 11 400, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a0 = 0x1c9dc: 18b9e663 *)
Definition W_adler32_z_x3a0 : bv 32 := 0x18b9e663.
Lemma F_adler32_z_x3a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3a0)%Z) : word) = Some W_adler32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a0 : decode_any W_adler32_z_x3a0 = Some (Branch BC_LTU 19 11 396, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a4 = 0x1c9e0: 18ba6463 *)
Definition W_adler32_z_x3a4 : bv 32 := 0x18ba6463.
Lemma F_adler32_z_x3a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3a4)%Z) : word) = Some W_adler32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a4 : decode_any W_adler32_z_x3a4 = Some (Branch BC_LTU 20 11 392, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a8 = 0x1c9e4: 0005cb03 *)
Definition W_adler32_z_x3a8 : bv 32 := 0x0005cb03.
Lemma F_adler32_z_x3a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3a8)%Z) : word) = Some W_adler32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a8 : decode_any W_adler32_z_x3a8 = Some (Load SZ1 false 22 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3ac = 0x1c9e8: 0015cb83 *)
Definition W_adler32_z_x3ac : bv 32 := 0x0015cb83.
Lemma F_adler32_z_x3ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3ac)%Z) : word) = Some W_adler32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ac : decode_any W_adler32_z_x3ac = Some (Load SZ1 false 23 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b0 = 0x1c9ec: 0025cc03 *)
Definition W_adler32_z_x3b0 : bv 32 := 0x0025cc03.
Lemma F_adler32_z_x3b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3b0)%Z) : word) = Some W_adler32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b0 : decode_any W_adler32_z_x3b0 = Some (Load SZ1 false 24 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b4 = 0x1c9f0: 0035cc83 *)
Definition W_adler32_z_x3b4 : bv 32 := 0x0035cc83.
Lemma F_adler32_z_x3b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3b4)%Z) : word) = Some W_adler32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b4 : decode_any W_adler32_z_x3b4 = Some (Load SZ1 false 25 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b8 = 0x1c9f4: 01670733 *)
Definition W_adler32_z_x3b8 : bv 32 := 0x01670733.
Lemma F_adler32_z_x3b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3b8)%Z) : word) = Some W_adler32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b8 : decode_any W_adler32_z_x3b8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3bc = 0x1c9f8: 00d706b3 *)
Definition W_adler32_z_x3bc : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x3bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3bc)%Z) : word) = Some W_adler32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3bc : decode_any W_adler32_z_x3bc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c0 = 0x1c9fc: 01770733 *)
Definition W_adler32_z_x3c0 : bv 32 := 0x01770733.
Lemma F_adler32_z_x3c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3c0)%Z) : word) = Some W_adler32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c0 : decode_any W_adler32_z_x3c0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c4 = 0x1ca00: 00e686b3 *)
Definition W_adler32_z_x3c4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3c4)%Z) : word) = Some W_adler32_z_x3c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c4 : decode_any W_adler32_z_x3c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c8 = 0x1ca04: 01870733 *)
Definition W_adler32_z_x3c8 : bv 32 := 0x01870733.
Lemma F_adler32_z_x3c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3c8)%Z) : word) = Some W_adler32_z_x3c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c8 : decode_any W_adler32_z_x3c8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3cc = 0x1ca08: 00e686b3 *)
Definition W_adler32_z_x3cc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3cc)%Z) : word) = Some W_adler32_z_x3cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3cc : decode_any W_adler32_z_x3cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d0 = 0x1ca0c: 01970733 *)
Definition W_adler32_z_x3d0 : bv 32 := 0x01970733.
Lemma F_adler32_z_x3d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3d0)%Z) : word) = Some W_adler32_z_x3d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d0 : decode_any W_adler32_z_x3d0 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d4 = 0x1ca10: 0045cb03 *)
Definition W_adler32_z_x3d4 : bv 32 := 0x0045cb03.
Lemma F_adler32_z_x3d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3d4)%Z) : word) = Some W_adler32_z_x3d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d4 : decode_any W_adler32_z_x3d4 = Some (Load SZ1 false 22 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3d8 = 0x1ca14: 0055cb83 *)
Definition W_adler32_z_x3d8 : bv 32 := 0x0055cb83.
Lemma F_adler32_z_x3d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3d8)%Z) : word) = Some W_adler32_z_x3d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3d8 : decode_any W_adler32_z_x3d8 = Some (Load SZ1 false 23 11 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3dc = 0x1ca18: 0065cc03 *)
Definition W_adler32_z_x3dc : bv 32 := 0x0065cc03.
Lemma F_adler32_z_x3dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3dc)%Z) : word) = Some W_adler32_z_x3dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3dc : decode_any W_adler32_z_x3dc = Some (Load SZ1 false 24 11 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e0 = 0x1ca1c: 0075cc83 *)
Definition W_adler32_z_x3e0 : bv 32 := 0x0075cc83.
Lemma F_adler32_z_x3e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3e0)%Z) : word) = Some W_adler32_z_x3e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e0 : decode_any W_adler32_z_x3e0 = Some (Load SZ1 false 25 11 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e4 = 0x1ca20: 00e686b3 *)
Definition W_adler32_z_x3e4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3e4)%Z) : word) = Some W_adler32_z_x3e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e4 : decode_any W_adler32_z_x3e4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3e8 = 0x1ca24: 01670733 *)
Definition W_adler32_z_x3e8 : bv 32 := 0x01670733.
Lemma F_adler32_z_x3e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3e8)%Z) : word) = Some W_adler32_z_x3e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3e8 : decode_any W_adler32_z_x3e8 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3ec = 0x1ca28: 00e686b3 *)
Definition W_adler32_z_x3ec : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3ec)%Z) : word) = Some W_adler32_z_x3ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ec : decode_any W_adler32_z_x3ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f0 = 0x1ca2c: 01770733 *)
Definition W_adler32_z_x3f0 : bv 32 := 0x01770733.
Lemma F_adler32_z_x3f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3f0)%Z) : word) = Some W_adler32_z_x3f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f0 : decode_any W_adler32_z_x3f0 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f4 = 0x1ca30: 00e686b3 *)
Definition W_adler32_z_x3f4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3f4)%Z) : word) = Some W_adler32_z_x3f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f4 : decode_any W_adler32_z_x3f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3f8 = 0x1ca34: 01870733 *)
Definition W_adler32_z_x3f8 : bv 32 := 0x01870733.
Lemma F_adler32_z_x3f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3f8)%Z) : word) = Some W_adler32_z_x3f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3f8 : decode_any W_adler32_z_x3f8 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3fc = 0x1ca38: 00e686b3 *)
Definition W_adler32_z_x3fc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x3fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x3fc)%Z) : word) = Some W_adler32_z_x3fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3fc : decode_any W_adler32_z_x3fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x400 = 0x1ca3c: 01970733 *)
Definition W_adler32_z_x400 : bv 32 := 0x01970733.
Lemma F_adler32_z_x400 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x400)%Z) : word) = Some W_adler32_z_x400.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x400 : decode_any W_adler32_z_x400 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x404 = 0x1ca40: 0085cb03 *)
Definition W_adler32_z_x404 : bv 32 := 0x0085cb03.
Lemma F_adler32_z_x404 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x404)%Z) : word) = Some W_adler32_z_x404.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x404 : decode_any W_adler32_z_x404 = Some (Load SZ1 false 22 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x408 = 0x1ca44: 0095cb83 *)
Definition W_adler32_z_x408 : bv 32 := 0x0095cb83.
Lemma F_adler32_z_x408 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x408)%Z) : word) = Some W_adler32_z_x408.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x408 : decode_any W_adler32_z_x408 = Some (Load SZ1 false 23 11 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x40c = 0x1ca48: 00a5cc03 *)
Definition W_adler32_z_x40c : bv 32 := 0x00a5cc03.
Lemma F_adler32_z_x40c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x40c)%Z) : word) = Some W_adler32_z_x40c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40c : decode_any W_adler32_z_x40c = Some (Load SZ1 false 24 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x410 = 0x1ca4c: 00b5cc83 *)
Definition W_adler32_z_x410 : bv 32 := 0x00b5cc83.
Lemma F_adler32_z_x410 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x410)%Z) : word) = Some W_adler32_z_x410.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x410 : decode_any W_adler32_z_x410 = Some (Load SZ1 false 25 11 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x414 = 0x1ca50: 00e686b3 *)
Definition W_adler32_z_x414 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x414 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x414)%Z) : word) = Some W_adler32_z_x414.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x414 : decode_any W_adler32_z_x414 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x418 = 0x1ca54: 01670733 *)
Definition W_adler32_z_x418 : bv 32 := 0x01670733.
Lemma F_adler32_z_x418 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x418)%Z) : word) = Some W_adler32_z_x418.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x418 : decode_any W_adler32_z_x418 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x41c = 0x1ca58: 00e686b3 *)
Definition W_adler32_z_x41c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x41c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x41c)%Z) : word) = Some W_adler32_z_x41c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x41c : decode_any W_adler32_z_x41c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x420 = 0x1ca5c: 01770733 *)
Definition W_adler32_z_x420 : bv 32 := 0x01770733.
Lemma F_adler32_z_x420 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x420)%Z) : word) = Some W_adler32_z_x420.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x420 : decode_any W_adler32_z_x420 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x424 = 0x1ca60: 00e686b3 *)
Definition W_adler32_z_x424 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x424 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x424)%Z) : word) = Some W_adler32_z_x424.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x424 : decode_any W_adler32_z_x424 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x428 = 0x1ca64: 01870733 *)
Definition W_adler32_z_x428 : bv 32 := 0x01870733.
Lemma F_adler32_z_x428 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x428)%Z) : word) = Some W_adler32_z_x428.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x428 : decode_any W_adler32_z_x428 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x42c = 0x1ca68: 00e686b3 *)
Definition W_adler32_z_x42c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x42c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x42c)%Z) : word) = Some W_adler32_z_x42c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x42c : decode_any W_adler32_z_x42c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x430 = 0x1ca6c: 01970733 *)
Definition W_adler32_z_x430 : bv 32 := 0x01970733.
Lemma F_adler32_z_x430 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x430)%Z) : word) = Some W_adler32_z_x430.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x430 : decode_any W_adler32_z_x430 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x434 = 0x1ca70: 00c5cb03 *)
Definition W_adler32_z_x434 : bv 32 := 0x00c5cb03.
Lemma F_adler32_z_x434 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x434)%Z) : word) = Some W_adler32_z_x434.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x434 : decode_any W_adler32_z_x434 = Some (Load SZ1 false 22 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x438 = 0x1ca74: 00d5cb83 *)
Definition W_adler32_z_x438 : bv 32 := 0x00d5cb83.
Lemma F_adler32_z_x438 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x438)%Z) : word) = Some W_adler32_z_x438.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x438 : decode_any W_adler32_z_x438 = Some (Load SZ1 false 23 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x43c = 0x1ca78: 00e5cc03 *)
Definition W_adler32_z_x43c : bv 32 := 0x00e5cc03.
Lemma F_adler32_z_x43c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x43c)%Z) : word) = Some W_adler32_z_x43c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x43c : decode_any W_adler32_z_x43c = Some (Load SZ1 false 24 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x440 = 0x1ca7c: 00f5cc83 *)
Definition W_adler32_z_x440 : bv 32 := 0x00f5cc83.
Lemma F_adler32_z_x440 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x440)%Z) : word) = Some W_adler32_z_x440.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x440 : decode_any W_adler32_z_x440 = Some (Load SZ1 false 25 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x444 = 0x1ca80: 00e686b3 *)
Definition W_adler32_z_x444 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x444 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x444)%Z) : word) = Some W_adler32_z_x444.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x444 : decode_any W_adler32_z_x444 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x448 = 0x1ca84: 01670733 *)
Definition W_adler32_z_x448 : bv 32 := 0x01670733.
Lemma F_adler32_z_x448 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x448)%Z) : word) = Some W_adler32_z_x448.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x448 : decode_any W_adler32_z_x448 = Some (Op ALU_ADD 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x44c = 0x1ca88: 00e686b3 *)
Definition W_adler32_z_x44c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x44c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x44c)%Z) : word) = Some W_adler32_z_x44c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44c : decode_any W_adler32_z_x44c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x450 = 0x1ca8c: 01770733 *)
Definition W_adler32_z_x450 : bv 32 := 0x01770733.
Lemma F_adler32_z_x450 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x450)%Z) : word) = Some W_adler32_z_x450.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x450 : decode_any W_adler32_z_x450 = Some (Op ALU_ADD 14 14 23, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x454 = 0x1ca90: 00e686b3 *)
Definition W_adler32_z_x454 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x454 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x454)%Z) : word) = Some W_adler32_z_x454.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x454 : decode_any W_adler32_z_x454 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x458 = 0x1ca94: 01870733 *)
Definition W_adler32_z_x458 : bv 32 := 0x01870733.
Lemma F_adler32_z_x458 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x458)%Z) : word) = Some W_adler32_z_x458.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x458 : decode_any W_adler32_z_x458 = Some (Op ALU_ADD 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x45c = 0x1ca98: ff060613 *)
Definition W_adler32_z_x45c : bv 32 := 0xff060613.
Lemma F_adler32_z_x45c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x45c)%Z) : word) = Some W_adler32_z_x45c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x45c : decode_any W_adler32_z_x45c = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x460 = 0x1ca9c: 01058b13 *)
Definition W_adler32_z_x460 : bv 32 := 0x01058b13.
Lemma F_adler32_z_x460 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x460)%Z) : word) = Some W_adler32_z_x460.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x460 : decode_any W_adler32_z_x460 = Some (OpImm ALU_ADD 22 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x464 = 0x1caa0: 00e686b3 *)
Definition W_adler32_z_x464 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x464 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x464)%Z) : word) = Some W_adler32_z_x464.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x464 : decode_any W_adler32_z_x464 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x468 = 0x1caa4: 01970733 *)
Definition W_adler32_z_x468 : bv 32 := 0x01970733.
Lemma F_adler32_z_x468 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x468)%Z) : word) = Some W_adler32_z_x468.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x468 : decode_any W_adler32_z_x468 = Some (Op ALU_ADD 14 14 25, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x46c = 0x1caa8: 00e686b3 *)
Definition W_adler32_z_x46c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x46c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x46c)%Z) : word) = Some W_adler32_z_x46c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x46c : decode_any W_adler32_z_x46c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x470 = 0x1caac: 000b0593 *)
Definition W_adler32_z_x470 : bv 32 := 0x000b0593.
Lemma F_adler32_z_x470 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x470)%Z) : word) = Some W_adler32_z_x470.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x470 : decode_any W_adler32_z_x470 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x474 = 0x1cab0: eecaeae3 *)
Definition W_adler32_z_x474 : bv 32 := 0xeecaeae3.
Lemma F_adler32_z_x474 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x474)%Z) : word) = Some W_adler32_z_x474.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x474 : decode_any W_adler32_z_x474 = Some (Branch BC_LTU 21 12 7924, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x478 = 0x1cab4: 000b0593 *)
Definition W_adler32_z_x478 : bv 32 := 0x000b0593.
Lemma F_adler32_z_x478 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x478)%Z) : word) = Some W_adler32_z_x478.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x478 : decode_any W_adler32_z_x478 = Some (OpImm ALU_ADD 11 22 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x47c = 0x1cab8: 02060263 *)
Definition W_adler32_z_x47c : bv 32 := 0x02060263.
Lemma F_adler32_z_x47c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x47c)%Z) : word) = Some W_adler32_z_x47c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x47c : decode_any W_adler32_z_x47c = Some (Branch BC_EQ 12 0 36, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x480 = 0x1cabc: fff00513 *)
Definition W_adler32_z_x480 : bv 32 := 0xfff00513.
Lemma F_adler32_z_x480 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x480)%Z) : word) = Some W_adler32_z_x480.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x480 : decode_any W_adler32_z_x480 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x484 = 0x1cac0: 0aa58463 *)
Definition W_adler32_z_x484 : bv 32 := 0x0aa58463.
Lemma F_adler32_z_x484 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x484)%Z) : word) = Some W_adler32_z_x484.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x484 : decode_any W_adler32_z_x484 = Some (Branch BC_EQ 11 10 168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x488 = 0x1cac4: 0005c783 *)
Definition W_adler32_z_x488 : bv 32 := 0x0005c783.
Lemma F_adler32_z_x488 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x488)%Z) : word) = Some W_adler32_z_x488.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x488 : decode_any W_adler32_z_x488 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x48c = 0x1cac8: 00158593 *)
Definition W_adler32_z_x48c : bv 32 := 0x00158593.
Lemma F_adler32_z_x48c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x48c)%Z) : word) = Some W_adler32_z_x48c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48c : decode_any W_adler32_z_x48c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x490 = 0x1cacc: fff60613 *)
Definition W_adler32_z_x490 : bv 32 := 0xfff60613.
Lemma F_adler32_z_x490 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x490)%Z) : word) = Some W_adler32_z_x490.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x490 : decode_any W_adler32_z_x490 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x494 = 0x1cad0: 00f70733 *)
Definition W_adler32_z_x494 : bv 32 := 0x00f70733.
Lemma F_adler32_z_x494 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x494)%Z) : word) = Some W_adler32_z_x494.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x494 : decode_any W_adler32_z_x494 = Some (Op ALU_ADD 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x498 = 0x1cad4: 00d706b3 *)
Definition W_adler32_z_x498 : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x498 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x498)%Z) : word) = Some W_adler32_z_x498.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x498 : decode_any W_adler32_z_x498 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x49c = 0x1cad8: fe0614e3 *)
Definition W_adler32_z_x49c : bv 32 := 0xfe0614e3.
Lemma F_adler32_z_x49c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x49c)%Z) : word) = Some W_adler32_z_x49c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x49c : decode_any W_adler32_z_x49c = Some (Branch BC_NE 12 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a0 = 0x1cadc: ffff4517 *)
Definition W_adler32_z_x4a0 : bv 32 := 0xffff4517.
Lemma F_adler32_z_x4a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4a0)%Z) : word) = Some W_adler32_z_x4a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a0 : decode_any W_adler32_z_x4a0 = Some (Auipc 10 1048564, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a4 = 0x1cae0: e9c53503 *)
Definition W_adler32_z_x4a4 : bv 32 := 0xe9c53503.
Lemma F_adler32_z_x4a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4a4)%Z) : word) = Some W_adler32_z_x4a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a4 : decode_any W_adler32_z_x4a4 = Some (Load SZ8 true 10 10 3740, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4a8 = 0x1cae4: 02a735b3 *)
Definition W_adler32_z_x4a8 : bv 32 := 0x02a735b3.
Lemma F_adler32_z_x4a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4a8)%Z) : word) = Some W_adler32_z_x4a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4a8 : decode_any W_adler32_z_x4a8 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4ac = 0x1cae8: 02a6b533 *)
Definition W_adler32_z_x4ac : bv 32 := 0x02a6b533.
Lemma F_adler32_z_x4ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4ac)%Z) : word) = Some W_adler32_z_x4ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ac : decode_any W_adler32_z_x4ac = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b0 = 0x1caec: 40b70633 *)
Definition W_adler32_z_x4b0 : bv 32 := 0x40b70633.
Lemma F_adler32_z_x4b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4b0)%Z) : word) = Some W_adler32_z_x4b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b0 : decode_any W_adler32_z_x4b0 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b4 = 0x1caf0: 00165613 *)
Definition W_adler32_z_x4b4 : bv 32 := 0x00165613.
Lemma F_adler32_z_x4b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4b4)%Z) : word) = Some W_adler32_z_x4b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b4 : decode_any W_adler32_z_x4b4 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4b8 = 0x1caf4: 00b605b3 *)
Definition W_adler32_z_x4b8 : bv 32 := 0x00b605b3.
Lemma F_adler32_z_x4b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4b8)%Z) : word) = Some W_adler32_z_x4b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4b8 : decode_any W_adler32_z_x4b8 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4bc = 0x1caf8: 40a68633 *)
Definition W_adler32_z_x4bc : bv 32 := 0x40a68633.
Lemma F_adler32_z_x4bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4bc)%Z) : word) = Some W_adler32_z_x4bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4bc : decode_any W_adler32_z_x4bc = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c0 = 0x1cafc: 00165613 *)
Definition W_adler32_z_x4c0 : bv 32 := 0x00165613.
Lemma F_adler32_z_x4c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4c0)%Z) : word) = Some W_adler32_z_x4c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c0 : decode_any W_adler32_z_x4c0 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c4 = 0x1cb00: 00a60533 *)
Definition W_adler32_z_x4c4 : bv 32 := 0x00a60533.
Lemma F_adler32_z_x4c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4c4)%Z) : word) = Some W_adler32_z_x4c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c4 : decode_any W_adler32_z_x4c4 = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c8 = 0x1cb04: 00010637 *)
Definition W_adler32_z_x4c8 : bv 32 := 0x00010637.
Lemma F_adler32_z_x4c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4c8)%Z) : word) = Some W_adler32_z_x4c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c8 : decode_any W_adler32_z_x4c8 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4cc = 0x1cb08: ff16061b *)
Definition W_adler32_z_x4cc : bv 32 := 0xff16061b.
Lemma F_adler32_z_x4cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4cc)%Z) : word) = Some W_adler32_z_x4cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4cc : decode_any W_adler32_z_x4cc = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d0 = 0x1cb0c: 00f5d593 *)
Definition W_adler32_z_x4d0 : bv 32 := 0x00f5d593.
Lemma F_adler32_z_x4d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4d0)%Z) : word) = Some W_adler32_z_x4d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d0 : decode_any W_adler32_z_x4d0 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d4 = 0x1cb10: 00f55513 *)
Definition W_adler32_z_x4d4 : bv 32 := 0x00f55513.
Lemma F_adler32_z_x4d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4d4)%Z) : word) = Some W_adler32_z_x4d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d4 : decode_any W_adler32_z_x4d4 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4d8 = 0x1cb14: 02c585b3 *)
Definition W_adler32_z_x4d8 : bv 32 := 0x02c585b3.
Lemma F_adler32_z_x4d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4d8)%Z) : word) = Some W_adler32_z_x4d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4d8 : decode_any W_adler32_z_x4d8 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4dc = 0x1cb18: 02c50533 *)
Definition W_adler32_z_x4dc : bv 32 := 0x02c50533.
Lemma F_adler32_z_x4dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4dc)%Z) : word) = Some W_adler32_z_x4dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4dc : decode_any W_adler32_z_x4dc = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e0 = 0x1cb1c: 40b70733 *)
Definition W_adler32_z_x4e0 : bv 32 := 0x40b70733.
Lemma F_adler32_z_x4e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4e0)%Z) : word) = Some W_adler32_z_x4e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e0 : decode_any W_adler32_z_x4e0 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e4 = 0x1cb20: 40a686b3 *)
Definition W_adler32_z_x4e4 : bv 32 := 0x40a686b3.
Lemma F_adler32_z_x4e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4e4)%Z) : word) = Some W_adler32_z_x4e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e4 : decode_any W_adler32_z_x4e4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4e8 = 0x1cb24: 01069513 *)
Definition W_adler32_z_x4e8 : bv 32 := 0x01069513.
Lemma F_adler32_z_x4e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4e8)%Z) : word) = Some W_adler32_z_x4e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4e8 : decode_any W_adler32_z_x4e8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4ec = 0x1cb28: 00e56533 *)
Definition W_adler32_z_x4ec : bv 32 := 0x00e56533.
Lemma F_adler32_z_x4ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4ec)%Z) : word) = Some W_adler32_z_x4ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4ec : decode_any W_adler32_z_x4ec = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f0 = 0x1cb2c: 07813083 *)
Definition W_adler32_z_x4f0 : bv 32 := 0x07813083.
Lemma F_adler32_z_x4f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4f0)%Z) : word) = Some W_adler32_z_x4f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f0 : decode_any W_adler32_z_x4f0 = Some (Load SZ8 true 1 2 120, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f4 = 0x1cb30: 07013403 *)
Definition W_adler32_z_x4f4 : bv 32 := 0x07013403.
Lemma F_adler32_z_x4f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4f4)%Z) : word) = Some W_adler32_z_x4f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f4 : decode_any W_adler32_z_x4f4 = Some (Load SZ8 true 8 2 112, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4f8 = 0x1cb34: 06813483 *)
Definition W_adler32_z_x4f8 : bv 32 := 0x06813483.
Lemma F_adler32_z_x4f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4f8)%Z) : word) = Some W_adler32_z_x4f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4f8 : decode_any W_adler32_z_x4f8 = Some (Load SZ8 true 9 2 104, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4fc = 0x1cb38: 06013903 *)
Definition W_adler32_z_x4fc : bv 32 := 0x06013903.
Lemma F_adler32_z_x4fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x4fc)%Z) : word) = Some W_adler32_z_x4fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4fc : decode_any W_adler32_z_x4fc = Some (Load SZ8 true 18 2 96, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x500 = 0x1cb3c: 05813983 *)
Definition W_adler32_z_x500 : bv 32 := 0x05813983.
Lemma F_adler32_z_x500 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x500)%Z) : word) = Some W_adler32_z_x500.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x500 : decode_any W_adler32_z_x500 = Some (Load SZ8 true 19 2 88, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x504 = 0x1cb40: 05013a03 *)
Definition W_adler32_z_x504 : bv 32 := 0x05013a03.
Lemma F_adler32_z_x504 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x504)%Z) : word) = Some W_adler32_z_x504.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x504 : decode_any W_adler32_z_x504 = Some (Load SZ8 true 20 2 80, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x508 = 0x1cb44: 04813a83 *)
Definition W_adler32_z_x508 : bv 32 := 0x04813a83.
Lemma F_adler32_z_x508 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x508)%Z) : word) = Some W_adler32_z_x508.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x508 : decode_any W_adler32_z_x508 = Some (Load SZ8 true 21 2 72, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x50c = 0x1cb48: 04013b03 *)
Definition W_adler32_z_x50c : bv 32 := 0x04013b03.
Lemma F_adler32_z_x50c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x50c)%Z) : word) = Some W_adler32_z_x50c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50c : decode_any W_adler32_z_x50c = Some (Load SZ8 true 22 2 64, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x510 = 0x1cb4c: 03813b83 *)
Definition W_adler32_z_x510 : bv 32 := 0x03813b83.
Lemma F_adler32_z_x510 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x510)%Z) : word) = Some W_adler32_z_x510.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x510 : decode_any W_adler32_z_x510 = Some (Load SZ8 true 23 2 56, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x514 = 0x1cb50: 03013c03 *)
Definition W_adler32_z_x514 : bv 32 := 0x03013c03.
Lemma F_adler32_z_x514 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x514)%Z) : word) = Some W_adler32_z_x514.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x514 : decode_any W_adler32_z_x514 = Some (Load SZ8 true 24 2 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x518 = 0x1cb54: 02813c83 *)
Definition W_adler32_z_x518 : bv 32 := 0x02813c83.
Lemma F_adler32_z_x518 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x518)%Z) : word) = Some W_adler32_z_x518.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x518 : decode_any W_adler32_z_x518 = Some (Load SZ8 true 25 2 40, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x51c = 0x1cb58: 02013d03 *)
Definition W_adler32_z_x51c : bv 32 := 0x02013d03.
Lemma F_adler32_z_x51c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x51c)%Z) : word) = Some W_adler32_z_x51c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x51c : decode_any W_adler32_z_x51c = Some (Load SZ8 true 26 2 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x520 = 0x1cb5c: 01813d83 *)
Definition W_adler32_z_x520 : bv 32 := 0x01813d83.
Lemma F_adler32_z_x520 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x520)%Z) : word) = Some W_adler32_z_x520.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x520 : decode_any W_adler32_z_x520 = Some (Load SZ8 true 27 2 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x524 = 0x1cb60: 08010113 *)
Definition W_adler32_z_x524 : bv 32 := 0x08010113.
Lemma F_adler32_z_x524 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x524)%Z) : word) = Some W_adler32_z_x524.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x524 : decode_any W_adler32_z_x524 = Some (OpImm ALU_ADD 2 2 128, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x528 = 0x1cb64: 00008067 *)
Definition W_adler32_z_x528 : bv 32 := 0x00008067.
Lemma F_adler32_z_x528 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x528)%Z) : word) = Some W_adler32_z_x528.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x528 : decode_any W_adler32_z_x528 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x52c = 0x1cb68: c0001073 *)
Definition W_adler32_z_x52c : bv 32 := 0xc0001073.
Lemma F_adler32_z_x52c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32_z + 0x52c)%Z) : word) = Some W_adler32_z_x52c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x52c : decode_any W_adler32_z_x52c = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x0 = 0x1cb6c: 02061613 *)
Definition W_adler32_x0 : bv 32 := 0x02061613.
Lemma F_adler32_x0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr Symbols.Ubsan.s_adler32) : word) = Some W_adler32_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_x0 : decode_any W_adler32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x4 = 0x1cb70: 02065613 *)
Definition W_adler32_x4 : bv 32 := 0x02065613.
Lemma F_adler32_x4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32 + 0x4)%Z) : word) = Some W_adler32_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_x4 : decode_any W_adler32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x8 = 0x1cb74: ac9ff06f *)
Definition W_adler32_x8 : bv 32 := 0xac9ff06f.
Lemma F_adler32_x8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_adler32 + 0x8)%Z) : word) = Some W_adler32_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_x8 : decode_any W_adler32_x8 = Some (Jal 0 2095816, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x0 = 0x1cb78: f9010113 *)
Definition W_crc32_z_x0 : bv 32 := 0xf9010113.
Lemma F_crc32_z_x0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr Symbols.Ubsan.s_crc32_z) : word) = Some W_crc32_z_x0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x0 : decode_any W_crc32_z_x0 = Some (OpImm ALU_ADD 2 2 3984, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4 = 0x1cb7c: 06113423 *)
Definition W_crc32_z_x4 : bv 32 := 0x06113423.
Lemma F_crc32_z_x4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4)%Z) : word) = Some W_crc32_z_x4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4 : decode_any W_crc32_z_x4 = Some (Store SZ8 2 1 104, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x8 = 0x1cb80: 06813023 *)
Definition W_crc32_z_x8 : bv 32 := 0x06813023.
Lemma F_crc32_z_x8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x8)%Z) : word) = Some W_crc32_z_x8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x8 : decode_any W_crc32_z_x8 = Some (Store SZ8 2 8 96, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xc = 0x1cb84: 04913c23 *)
Definition W_crc32_z_xc : bv 32 := 0x04913c23.
Lemma F_crc32_z_xc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xc)%Z) : word) = Some W_crc32_z_xc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc : decode_any W_crc32_z_xc = Some (Store SZ8 2 9 88, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x10 = 0x1cb88: 05213823 *)
Definition W_crc32_z_x10 : bv 32 := 0x05213823.
Lemma F_crc32_z_x10 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x10)%Z) : word) = Some W_crc32_z_x10.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x10 : decode_any W_crc32_z_x10 = Some (Store SZ8 2 18 80, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x14 = 0x1cb8c: 05313423 *)
Definition W_crc32_z_x14 : bv 32 := 0x05313423.
Lemma F_crc32_z_x14 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x14)%Z) : word) = Some W_crc32_z_x14.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x14 : decode_any W_crc32_z_x14 = Some (Store SZ8 2 19 72, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x18 = 0x1cb90: 05413023 *)
Definition W_crc32_z_x18 : bv 32 := 0x05413023.
Lemma F_crc32_z_x18 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x18)%Z) : word) = Some W_crc32_z_x18.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x18 : decode_any W_crc32_z_x18 = Some (Store SZ8 2 20 64, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1c = 0x1cb94: 03513c23 *)
Definition W_crc32_z_x1c : bv 32 := 0x03513c23.
Lemma F_crc32_z_x1c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1c)%Z) : word) = Some W_crc32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c : decode_any W_crc32_z_x1c = Some (Store SZ8 2 21 56, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x20 = 0x1cb98: 03613823 *)
Definition W_crc32_z_x20 : bv 32 := 0x03613823.
Lemma F_crc32_z_x20 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x20)%Z) : word) = Some W_crc32_z_x20.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x20 : decode_any W_crc32_z_x20 = Some (Store SZ8 2 22 48, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x24 = 0x1cb9c: 03713423 *)
Definition W_crc32_z_x24 : bv 32 := 0x03713423.
Lemma F_crc32_z_x24 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x24)%Z) : word) = Some W_crc32_z_x24.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x24 : decode_any W_crc32_z_x24 = Some (Store SZ8 2 23 40, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x28 = 0x1cba0: 03813023 *)
Definition W_crc32_z_x28 : bv 32 := 0x03813023.
Lemma F_crc32_z_x28 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x28)%Z) : word) = Some W_crc32_z_x28.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x28 : decode_any W_crc32_z_x28 = Some (Store SZ8 2 24 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2c = 0x1cba4: 01913c23 *)
Definition W_crc32_z_x2c : bv 32 := 0x01913c23.
Lemma F_crc32_z_x2c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2c)%Z) : word) = Some W_crc32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c : decode_any W_crc32_z_x2c = Some (Store SZ8 2 25 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x30 = 0x1cba8: 01a13823 *)
Definition W_crc32_z_x30 : bv 32 := 0x01a13823.
Lemma F_crc32_z_x30 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x30)%Z) : word) = Some W_crc32_z_x30.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x30 : decode_any W_crc32_z_x30 = Some (Store SZ8 2 26 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x34 = 0x1cbac: 01b13423 *)
Definition W_crc32_z_x34 : bv 32 := 0x01b13423.
Lemma F_crc32_z_x34 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x34)%Z) : word) = Some W_crc32_z_x34.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x34 : decode_any W_crc32_z_x34 = Some (Store SZ8 2 27 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x38 = 0x1cbb0: 08058263 *)
Definition W_crc32_z_x38 : bv 32 := 0x08058263.
Lemma F_crc32_z_x38 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x38)%Z) : word) = Some W_crc32_z_x38.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x38 : decode_any W_crc32_z_x38 = Some (Branch BC_EQ 11 0 132, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3c = 0x1cbb4: fff54513 *)
Definition W_crc32_z_x3c : bv 32 := 0xfff54513.
Lemma F_crc32_z_x3c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3c)%Z) : word) = Some W_crc32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c : decode_any W_crc32_z_x3c = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x40 = 0x1cbb8: 01700693 *)
Definition W_crc32_z_x40 : bv 32 := 0x01700693.
Lemma F_crc32_z_x40 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x40)%Z) : word) = Some W_crc32_z_x40.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x40 : decode_any W_crc32_z_x40 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x44 = 0x1cbbc: ffff4797 *)
Definition W_crc32_z_x44 : bv 32 := 0xffff4797.
Lemma F_crc32_z_x44 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x44)%Z) : word) = Some W_crc32_z_x44.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x44 : decode_any W_crc32_z_x44 = Some (Auipc 15 1048564, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x48 = 0x1cbc0: 02051513 *)
Definition W_crc32_z_x48 : bv 32 := 0x02051513.
Lemma F_crc32_z_x48 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x48)%Z) : word) = Some W_crc32_z_x48.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x48 : decode_any W_crc32_z_x48 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4c = 0x1cbc4: 02055713 *)
Definition W_crc32_z_x4c : bv 32 := 0x02055713.
Lemma F_crc32_z_x4c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4c)%Z) : word) = Some W_crc32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c : decode_any W_crc32_z_x4c = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x50 = 0x1cbc8: e1c78513 *)
Definition W_crc32_z_x50 : bv 32 := 0xe1c78513.
Lemma F_crc32_z_x50 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x50)%Z) : word) = Some W_crc32_z_x50.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x50 : decode_any W_crc32_z_x50 = Some (OpImm ALU_ADD 10 15 3612, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x54 = 0x1cbcc: 52d66663 *)
Definition W_crc32_z_x54 : bv 32 := 0x52d66663.
Lemma F_crc32_z_x54 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x54)%Z) : word) = Some W_crc32_z_x54.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x54 : decode_any W_crc32_z_x54 = Some (Branch BC_LTU 12 13 1324, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x58 = 0x1cbd0: 0035f693 *)
Definition W_crc32_z_x58 : bv 32 := 0x0035f693.
Lemma F_crc32_z_x58 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x58)%Z) : word) = Some W_crc32_z_x58.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x58 : decode_any W_crc32_z_x58 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5c = 0x1cbd4: 06068463 *)
Definition W_crc32_z_x5c : bv 32 := 0x06068463.
Lemma F_crc32_z_x5c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5c)%Z) : word) = Some W_crc32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c : decode_any W_crc32_z_x5c = Some (Branch BC_EQ 13 0 104, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x60 = 0x1cbd8: fff00693 *)
Definition W_crc32_z_x60 : bv 32 := 0xfff00693.
Lemma F_crc32_z_x60 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x60)%Z) : word) = Some W_crc32_z_x60.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x60 : decode_any W_crc32_z_x60 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x64 = 0x1cbdc: 00100793 *)
Definition W_crc32_z_x64 : bv 32 := 0x00100793.
Lemma F_crc32_z_x64 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x64)%Z) : word) = Some W_crc32_z_x64.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x64 : decode_any W_crc32_z_x64 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x68 = 0x1cbe0: 00058293 *)
Definition W_crc32_z_x68 : bv 32 := 0x00058293.
Lemma F_crc32_z_x68 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x68)%Z) : word) = Some W_crc32_z_x68.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x68 : decode_any W_crc32_z_x68 = Some (OpImm ALU_ADD 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6c = 0x1cbe4: 00058893 *)
Definition W_crc32_z_x6c : bv 32 := 0x00058893.
Lemma F_crc32_z_x6c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6c)%Z) : word) = Some W_crc32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c : decode_any W_crc32_z_x6c = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x70 = 0x1cbe8: 00060813 *)
Definition W_crc32_z_x70 : bv 32 := 0x00060813.
Lemma F_crc32_z_x70 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x70)%Z) : word) = Some W_crc32_z_x70.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x70 : decode_any W_crc32_z_x70 = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x74 = 0x1cbec: 70d88263 *)
Definition W_crc32_z_x74 : bv 32 := 0x70d88263.
Lemma F_crc32_z_x74 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x74)%Z) : word) = Some W_crc32_z_x74.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x74 : decode_any W_crc32_z_x74 = Some (Branch BC_EQ 17 13 1796, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x78 = 0x1cbf0: 0008c583 *)
Definition W_crc32_z_x78 : bv 32 := 0x0008c583.
Lemma F_crc32_z_x78 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x78)%Z) : word) = Some W_crc32_z_x78.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x78 : decode_any W_crc32_z_x78 = Some (Load SZ1 false 11 17 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x7c = 0x1cbf4: 00e5c5b3 *)
Definition W_crc32_z_x7c : bv 32 := 0x00e5c5b3.
Lemma F_crc32_z_x7c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x7c)%Z) : word) = Some W_crc32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x7c : decode_any W_crc32_z_x7c = Some (Op ALU_XOR 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x80 = 0x1cbf8: 0ff5f593 *)
Definition W_crc32_z_x80 : bv 32 := 0x0ff5f593.
Lemma F_crc32_z_x80 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x80)%Z) : word) = Some W_crc32_z_x80.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x80 : decode_any W_crc32_z_x80 = Some (OpImm ALU_AND 11 11 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x84 = 0x1cbfc: 00259593 *)
Definition W_crc32_z_x84 : bv 32 := 0x00259593.
Lemma F_crc32_z_x84 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x84)%Z) : word) = Some W_crc32_z_x84.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x84 : decode_any W_crc32_z_x84 = Some (ShiftImm ALU_SLL 11 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x88 = 0x1cc00: 00b505b3 *)
Definition W_crc32_z_x88 : bv 32 := 0x00b505b3.
Lemma F_crc32_z_x88 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x88)%Z) : word) = Some W_crc32_z_x88.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x88 : decode_any W_crc32_z_x88 = Some (Op ALU_ADD 11 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x8c = 0x1cc04: 0005e303 *)
Definition W_crc32_z_x8c : bv 32 := 0x0005e303.
Lemma F_crc32_z_x8c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x8c)%Z) : word) = Some W_crc32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x8c : decode_any W_crc32_z_x8c = Some (Load SZ4 false 6 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x90 = 0x1cc08: 00188593 *)
Definition W_crc32_z_x90 : bv 32 := 0x00188593.
Lemma F_crc32_z_x90 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x90)%Z) : word) = Some W_crc32_z_x90.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x90 : decode_any W_crc32_z_x90 = Some (OpImm ALU_ADD 11 17 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x94 = 0x1cc0c: 00875713 *)
Definition W_crc32_z_x94 : bv 32 := 0x00875713.
Lemma F_crc32_z_x94 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x94)%Z) : word) = Some W_crc32_z_x94.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x94 : decode_any W_crc32_z_x94 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x98 = 0x1cc10: fff80613 *)
Definition W_crc32_z_x98 : bv 32 := 0xfff80613.
Lemma F_crc32_z_x98 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x98)%Z) : word) = Some W_crc32_z_x98.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x98 : decode_any W_crc32_z_x98 = Some (OpImm ALU_ADD 12 16 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x9c = 0x1cc14: 00674733 *)
Definition W_crc32_z_x9c : bv 32 := 0x00674733.
Lemma F_crc32_z_x9c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x9c)%Z) : word) = Some W_crc32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x9c : decode_any W_crc32_z_x9c = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xa0 = 0x1cc18: 00128293 *)
Definition W_crc32_z_xa0 : bv 32 := 0x00128293.
Lemma F_crc32_z_xa0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xa0)%Z) : word) = Some W_crc32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa0 : decode_any W_crc32_z_xa0 = Some (OpImm ALU_ADD 5 5 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xa4 = 0x1cc1c: 02f80263 *)
Definition W_crc32_z_xa4 : bv 32 := 0x02f80263.
Lemma F_crc32_z_xa4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xa4)%Z) : word) = Some W_crc32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa4 : decode_any W_crc32_z_xa4 = Some (Branch BC_EQ 16 15 36, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xa8 = 0x1cc20: 0032f313 *)
Definition W_crc32_z_xa8 : bv 32 := 0x0032f313.
Lemma F_crc32_z_xa8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xa8)%Z) : word) = Some W_crc32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xa8 : decode_any W_crc32_z_xa8 = Some (OpImm ALU_AND 6 5 3, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xac = 0x1cc24: 00058893 *)
Definition W_crc32_z_xac : bv 32 := 0x00058893.
Lemma F_crc32_z_xac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xac)%Z) : word) = Some W_crc32_z_xac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xac : decode_any W_crc32_z_xac = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xb0 = 0x1cc28: 00060813 *)
Definition W_crc32_z_xb0 : bv 32 := 0x00060813.
Lemma F_crc32_z_xb0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xb0)%Z) : word) = Some W_crc32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb0 : decode_any W_crc32_z_xb0 = Some (OpImm ALU_ADD 16 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xb4 = 0x1cc2c: fc0310e3 *)
Definition W_crc32_z_xb4 : bv 32 := 0xfc0310e3.
Lemma F_crc32_z_xb4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xb4)%Z) : word) = Some W_crc32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb4 : decode_any W_crc32_z_xb4 = Some (Branch BC_NE 6 0 8128, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xb8 = 0x1cc30: 0100006f *)
Definition W_crc32_z_xb8 : bv 32 := 0x0100006f.
Lemma F_crc32_z_xb8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xb8)%Z) : word) = Some W_crc32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xb8 : decode_any W_crc32_z_xb8 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xbc = 0x1cc34: 00000513 *)
Definition W_crc32_z_xbc : bv 32 := 0x00000513.
Lemma F_crc32_z_xbc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xbc)%Z) : word) = Some W_crc32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xbc : decode_any W_crc32_z_xbc = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xc0 = 0x1cc38: 67c0006f *)
Definition W_crc32_z_xc0 : bv 32 := 0x67c0006f.
Lemma F_crc32_z_xc0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xc0)%Z) : word) = Some W_crc32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc0 : decode_any W_crc32_z_xc0 = Some (Jal 0 1660, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xc4 = 0x1cc3c: 00058293 *)
Definition W_crc32_z_xc4 : bv 32 := 0x00058293.
Lemma F_crc32_z_xc4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xc4)%Z) : word) = Some W_crc32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc4 : decode_any W_crc32_z_xc4 = Some (OpImm ALU_ADD 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xc8 = 0x1cc40: ccccd6b7 *)
Definition W_crc32_z_xc8 : bv 32 := 0xccccd6b7.
Lemma F_crc32_z_xc8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xc8)%Z) : word) = Some W_crc32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xc8 : decode_any W_crc32_z_xc8 = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xcc = 0x1cc44: ccd6869b *)
Definition W_crc32_z_xcc : bv 32 := 0xccd6869b.
Lemma F_crc32_z_xcc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xcc)%Z) : word) = Some W_crc32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xcc : decode_any W_crc32_z_xcc = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xd0 = 0x1cc48: 02069793 *)
Definition W_crc32_z_xd0 : bv 32 := 0x02069793.
Lemma F_crc32_z_xd0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xd0)%Z) : word) = Some W_crc32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd0 : decode_any W_crc32_z_xd0 = Some (ShiftImm ALU_SLL 15 13 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xd4 = 0x1cc4c: 00f686b3 *)
Definition W_crc32_z_xd4 : bv 32 := 0x00f686b3.
Lemma F_crc32_z_xd4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xd4)%Z) : word) = Some W_crc32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd4 : decode_any W_crc32_z_xd4 = Some (Op ALU_ADD 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xd8 = 0x1cc50: 02d636b3 *)
Definition W_crc32_z_xd8 : bv 32 := 0x02d636b3.
Lemma F_crc32_z_xd8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xd8)%Z) : word) = Some W_crc32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xd8 : decode_any W_crc32_z_xd8 = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xdc = 0x1cc54: 0046d693 *)
Definition W_crc32_z_xdc : bv 32 := 0x0046d693.
Lemma F_crc32_z_xdc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xdc)%Z) : word) = Some W_crc32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xdc : decode_any W_crc32_z_xdc = Some (ShiftImm ALU_SRL 13 13 4, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xe0 = 0x1cc58: fff68393 *)
Definition W_crc32_z_xe0 : bv 32 := 0xfff68393.
Lemma F_crc32_z_xe0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xe0)%Z) : word) = Some W_crc32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe0 : decode_any W_crc32_z_xe0 = Some (OpImm ALU_ADD 7 13 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xe4 = 0x1cc5c: 00d13023 *)
Definition W_crc32_z_xe4 : bv 32 := 0x00d13023.
Lemma F_crc32_z_xe4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xe4)%Z) : word) = Some W_crc32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe4 : decode_any W_crc32_z_xe4 = Some (Store SZ8 2 13 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xe8 = 0x1cc60: 22038663 *)
Definition W_crc32_z_xe8 : bv 32 := 0x22038663.
Lemma F_crc32_z_xe8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xe8)%Z) : word) = Some W_crc32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xe8 : decode_any W_crc32_z_xe8 = Some (Branch BC_EQ 7 0 556, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xec = 0x1cc64: 00000793 *)
Definition W_crc32_z_xec : bv 32 := 0x00000793.
Lemma F_crc32_z_xec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xec)%Z) : word) = Some W_crc32_z_xec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xec : decode_any W_crc32_z_xec = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xf0 = 0x1cc68: 00000813 *)
Definition W_crc32_z_xf0 : bv 32 := 0x00000813.
Lemma F_crc32_z_xf0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xf0)%Z) : word) = Some W_crc32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf0 : decode_any W_crc32_z_xf0 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xf4 = 0x1cc6c: 00000893 *)
Definition W_crc32_z_xf4 : bv 32 := 0x00000893.
Lemma F_crc32_z_xf4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xf4)%Z) : word) = Some W_crc32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf4 : decode_any W_crc32_z_xf4 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xf8 = 0x1cc70: 00000313 *)
Definition W_crc32_z_xf8 : bv 32 := 0x00000313.
Lemma F_crc32_z_xf8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xf8)%Z) : word) = Some W_crc32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xf8 : decode_any W_crc32_z_xf8 = Some (OpImm ALU_ADD 6 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0xfc = 0x1cc74: 0032fe13 *)
Definition W_crc32_z_xfc : bv 32 := 0x0032fe13.
Lemma F_crc32_z_xfc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0xfc)%Z) : word) = Some W_crc32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_xfc : decode_any W_crc32_z_xfc = Some (OpImm ALU_AND 28 5 3, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x100 = 0x1cc78: 01400293 *)
Definition W_crc32_z_x100 : bv 32 := 0x01400293.
Lemma F_crc32_z_x100 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x100)%Z) : word) = Some W_crc32_z_x100.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x100 : decode_any W_crc32_z_x100 = Some (OpImm ALU_ADD 5 0 20, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x104 = 0x1cc7c: ff300f93 *)
Definition W_crc32_z_x104 : bv 32 := 0xff300f93.
Lemma F_crc32_z_x104 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x104)%Z) : word) = Some W_crc32_z_x104.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x104 : decode_any W_crc32_z_x104 = Some (OpImm ALU_ADD 31 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x108 = 0x1cc80: fef00413 *)
Definition W_crc32_z_x108 : bv 32 := 0xfef00413.
Lemma F_crc32_z_x108 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x108)%Z) : word) = Some W_crc32_z_x108.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x108 : decode_any W_crc32_z_x108 = Some (OpImm ALU_ADD 8 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x10c = 0x1cc84: feb00493 *)
Definition W_crc32_z_x10c : bv 32 := 0xfeb00493.
Lemma F_crc32_z_x10c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x10c)%Z) : word) = Some W_crc32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x10c : decode_any W_crc32_z_x10c = Some (OpImm ALU_ADD 9 0 4075, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x110 = 0x1cc88: ffff4917 *)
Definition W_crc32_z_x110 : bv 32 := 0xffff4917.
Lemma F_crc32_z_x110 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x110)%Z) : word) = Some W_crc32_z_x110.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x110 : decode_any W_crc32_z_x110 = Some (Auipc 18 1048564, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x114 = 0x1cc8c: 025682b3 *)
Definition W_crc32_z_x114 : bv 32 := 0x025682b3.
Lemma F_crc32_z_x114 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x114)%Z) : word) = Some W_crc32_z_x114.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x114 : decode_any W_crc32_z_x114 = Some (Mul M_MUL 5 13 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x118 = 0x1cc90: 15090913 *)
Definition W_crc32_z_x118 : bv 32 := 0x15090913.
Lemma F_crc32_z_x118 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x118)%Z) : word) = Some W_crc32_z_x118.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x118 : decode_any W_crc32_z_x118 = Some (OpImm ALU_ADD 18 18 336, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x11c = 0x1cc94: 005582b3 *)
Definition W_crc32_z_x11c : bv 32 := 0x005582b3.
Lemma F_crc32_z_x11c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x11c)%Z) : word) = Some W_crc32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x11c : decode_any W_crc32_z_x11c = Some (Op ALU_ADD 5 11 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x120 = 0x1cc98: 40090993 *)
Definition W_crc32_z_x120 : bv 32 := 0x40090993.
Lemma F_crc32_z_x120 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x120)%Z) : word) = Some W_crc32_z_x120.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x120 : decode_any W_crc32_z_x120 = Some (OpImm ALU_ADD 19 18 1024, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x124 = 0x1cc9c: 7ff90a93 *)
Definition W_crc32_z_x124 : bv 32 := 0x7ff90a93.
Lemma F_crc32_z_x124 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x124)%Z) : word) = Some W_crc32_z_x124.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x124 : decode_any W_crc32_z_x124 = Some (OpImm ALU_ADD 21 18 2047, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x128 = 0x1cca0: fec28293 *)
Definition W_crc32_z_x128 : bv 32 := 0xfec28293.
Lemma F_crc32_z_x128 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x128)%Z) : word) = Some W_crc32_z_x128.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x128 : decode_any W_crc32_z_x128 = Some (OpImm ALU_ADD 5 5 4076, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x12c = 0x1cca4: 001a8a13 *)
Definition W_crc32_z_x12c : bv 32 := 0x001a8a13.
Lemma F_crc32_z_x12c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x12c)%Z) : word) = Some W_crc32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x12c : decode_any W_crc32_z_x12c = Some (OpImm ALU_ADD 20 21 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x130 = 0x1cca8: 401a8a93 *)
Definition W_crc32_z_x130 : bv 32 := 0x401a8a93.
Lemma F_crc32_z_x130 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x130)%Z) : word) = Some W_crc32_z_x130.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x130 : decode_any W_crc32_z_x130 = Some (OpImm ALU_ADD 21 21 1025, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x134 = 0x1ccac: 640e1263 *)
Definition W_crc32_z_x134 : bv 32 := 0x640e1263.
Lemma F_crc32_z_x134 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x134)%Z) : word) = Some W_crc32_z_x134.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x134 : decode_any W_crc32_z_x134 = Some (Branch BC_NE 28 0 1604, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x138 = 0x1ccb0: ffb00693 *)
Definition W_crc32_z_x138 : bv 32 := 0xffb00693.
Lemma F_crc32_z_x138 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x138)%Z) : word) = Some W_crc32_z_x138.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x138 : decode_any W_crc32_z_x138 = Some (OpImm ALU_ADD 13 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x13c = 0x1ccb4: 62b6ee63 *)
Definition W_crc32_z_x13c : bv 32 := 0x62b6ee63.
Lemma F_crc32_z_x13c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x13c)%Z) : word) = Some W_crc32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x13c : decode_any W_crc32_z_x13c = Some (Branch BC_LTU 13 11 1596, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x140 = 0x1ccb8: ff700693 *)
Definition W_crc32_z_x140 : bv 32 := 0xff700693.
Lemma F_crc32_z_x140 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x140)%Z) : word) = Some W_crc32_z_x140.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x140 : decode_any W_crc32_z_x140 = Some (OpImm ALU_ADD 13 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x144 = 0x1ccbc: 62b6ea63 *)
Definition W_crc32_z_x144 : bv 32 := 0x62b6ea63.
Lemma F_crc32_z_x144 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x144)%Z) : word) = Some W_crc32_z_x144.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x144 : decode_any W_crc32_z_x144 = Some (Branch BC_LTU 13 11 1588, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x148 = 0x1ccc0: 62bfe863 *)
Definition W_crc32_z_x148 : bv 32 := 0x62bfe863.
Lemma F_crc32_z_x148 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x148)%Z) : word) = Some W_crc32_z_x148.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x148 : decode_any W_crc32_z_x148 = Some (Branch BC_LTU 31 11 1584, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x14c = 0x1ccc4: 62b46663 *)
Definition W_crc32_z_x14c : bv 32 := 0x62b46663.
Lemma F_crc32_z_x14c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x14c)%Z) : word) = Some W_crc32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x14c : decode_any W_crc32_z_x14c = Some (Branch BC_LTU 8 11 1580, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x150 = 0x1ccc8: 62b4e463 *)
Definition W_crc32_z_x150 : bv 32 := 0x62b4e463.
Lemma F_crc32_z_x150 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x150)%Z) : word) = Some W_crc32_z_x150.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x150 : decode_any W_crc32_z_x150 = Some (Branch BC_LTU 9 11 1576, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x154 = 0x1cccc: 0005ab03 *)
Definition W_crc32_z_x154 : bv 32 := 0x0005ab03.
Lemma F_crc32_z_x154 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x154)%Z) : word) = Some W_crc32_z_x154.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x154 : decode_any W_crc32_z_x154 = Some (Load SZ4 true 22 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x158 = 0x1ccd0: 0045ab83 *)
Definition W_crc32_z_x158 : bv 32 := 0x0045ab83.
Lemma F_crc32_z_x158 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x158)%Z) : word) = Some W_crc32_z_x158.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x158 : decode_any W_crc32_z_x158 = Some (Load SZ4 true 23 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x15c = 0x1ccd4: 0085ac03 *)
Definition W_crc32_z_x15c : bv 32 := 0x0085ac03.
Lemma F_crc32_z_x15c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x15c)%Z) : word) = Some W_crc32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x15c : decode_any W_crc32_z_x15c = Some (Load SZ4 true 24 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x160 = 0x1ccd8: 00c5ac83 *)
Definition W_crc32_z_x160 : bv 32 := 0x00c5ac83.
Lemma F_crc32_z_x160 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x160)%Z) : word) = Some W_crc32_z_x160.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x160 : decode_any W_crc32_z_x160 = Some (Load SZ4 true 25 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x164 = 0x1ccdc: 0105ad03 *)
Definition W_crc32_z_x164 : bv 32 := 0x0105ad03.
Lemma F_crc32_z_x164 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x164)%Z) : word) = Some W_crc32_z_x164.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x164 : decode_any W_crc32_z_x164 = Some (Load SZ4 true 26 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x168 = 0x1cce0: fff38393 *)
Definition W_crc32_z_x168 : bv 32 := 0xfff38393.
Lemma F_crc32_z_x168 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x168)%Z) : word) = Some W_crc32_z_x168.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x168 : decode_any W_crc32_z_x168 = Some (OpImm ALU_ADD 7 7 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x16c = 0x1cce4: 00eb4733 *)
Definition W_crc32_z_x16c : bv 32 := 0x00eb4733.
Lemma F_crc32_z_x16c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x16c)%Z) : word) = Some W_crc32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x16c : decode_any W_crc32_z_x16c = Some (Op ALU_XOR 14 22 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x170 = 0x1cce8: 006bc333 *)
Definition W_crc32_z_x170 : bv 32 := 0x006bc333.
Lemma F_crc32_z_x170 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x170)%Z) : word) = Some W_crc32_z_x170.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x170 : decode_any W_crc32_z_x170 = Some (Op ALU_XOR 6 23 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x174 = 0x1ccec: 011c48b3 *)
Definition W_crc32_z_x174 : bv 32 := 0x011c48b3.
Lemma F_crc32_z_x174 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x174)%Z) : word) = Some W_crc32_z_x174.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x174 : decode_any W_crc32_z_x174 = Some (Op ALU_XOR 17 24 17, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x178 = 0x1ccf0: 010cc833 *)
Definition W_crc32_z_x178 : bv 32 := 0x010cc833.
Lemma F_crc32_z_x178 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x178)%Z) : word) = Some W_crc32_z_x178.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x178 : decode_any W_crc32_z_x178 = Some (Op ALU_XOR 16 25 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x17c = 0x1ccf4: 00fd47b3 *)
Definition W_crc32_z_x17c : bv 32 := 0x00fd47b3.
Lemma F_crc32_z_x17c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x17c)%Z) : word) = Some W_crc32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x17c : decode_any W_crc32_z_x17c = Some (Op ALU_XOR 15 26 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x180 = 0x1ccf8: 0ff77b13 *)
Definition W_crc32_z_x180 : bv 32 := 0x0ff77b13.
Lemma F_crc32_z_x180 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x180)%Z) : word) = Some W_crc32_z_x180.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x180 : decode_any W_crc32_z_x180 = Some (OpImm ALU_AND 22 14 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x184 = 0x1ccfc: 0ff37b93 *)
Definition W_crc32_z_x184 : bv 32 := 0x0ff37b93.
Lemma F_crc32_z_x184 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x184)%Z) : word) = Some W_crc32_z_x184.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x184 : decode_any W_crc32_z_x184 = Some (OpImm ALU_AND 23 6 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x188 = 0x1cd00: 0ff8fc13 *)
Definition W_crc32_z_x188 : bv 32 := 0x0ff8fc13.
Lemma F_crc32_z_x188 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x188)%Z) : word) = Some W_crc32_z_x188.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x188 : decode_any W_crc32_z_x188 = Some (OpImm ALU_AND 24 17 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x18c = 0x1cd04: 0ff87c93 *)
Definition W_crc32_z_x18c : bv 32 := 0x0ff87c93.
Lemma F_crc32_z_x18c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x18c)%Z) : word) = Some W_crc32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x18c : decode_any W_crc32_z_x18c = Some (OpImm ALU_AND 25 16 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x190 = 0x1cd08: 0ff7fd13 *)
Definition W_crc32_z_x190 : bv 32 := 0x0ff7fd13.
Lemma F_crc32_z_x190 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x190)%Z) : word) = Some W_crc32_z_x190.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x190 : decode_any W_crc32_z_x190 = Some (OpImm ALU_AND 26 15 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x194 = 0x1cd0c: 00675d93 *)
Definition W_crc32_z_x194 : bv 32 := 0x00675d93.
Lemma F_crc32_z_x194 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x194)%Z) : word) = Some W_crc32_z_x194.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x194 : decode_any W_crc32_z_x194 = Some (ShiftImm ALU_SRL 27 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x198 = 0x1cd10: 00635093 *)
Definition W_crc32_z_x198 : bv 32 := 0x00635093.
Lemma F_crc32_z_x198 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x198)%Z) : word) = Some W_crc32_z_x198.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x198 : decode_any W_crc32_z_x198 = Some (ShiftImm ALU_SRL 1 6 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x19c = 0x1cd14: 0068d693 *)
Definition W_crc32_z_x19c : bv 32 := 0x0068d693.
Lemma F_crc32_z_x19c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x19c)%Z) : word) = Some W_crc32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x19c : decode_any W_crc32_z_x19c = Some (ShiftImm ALU_SRL 13 17 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1a0 = 0x1cd18: 00685e93 *)
Definition W_crc32_z_x1a0 : bv 32 := 0x00685e93.
Lemma F_crc32_z_x1a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1a0)%Z) : word) = Some W_crc32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a0 : decode_any W_crc32_z_x1a0 = Some (ShiftImm ALU_SRL 29 16 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1a4 = 0x1cd1c: 0067df13 *)
Definition W_crc32_z_x1a4 : bv 32 := 0x0067df13.
Lemma F_crc32_z_x1a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1a4)%Z) : word) = Some W_crc32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a4 : decode_any W_crc32_z_x1a4 = Some (ShiftImm ALU_SRL 30 15 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1a8 = 0x1cd20: 002b1b13 *)
Definition W_crc32_z_x1a8 : bv 32 := 0x002b1b13.
Lemma F_crc32_z_x1a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1a8)%Z) : word) = Some W_crc32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1a8 : decode_any W_crc32_z_x1a8 = Some (ShiftImm ALU_SLL 22 22 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1ac = 0x1cd24: 002b9b93 *)
Definition W_crc32_z_x1ac : bv 32 := 0x002b9b93.
Lemma F_crc32_z_x1ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1ac)%Z) : word) = Some W_crc32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1ac : decode_any W_crc32_z_x1ac = Some (ShiftImm ALU_SLL 23 23 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1b0 = 0x1cd28: 002c1c13 *)
Definition W_crc32_z_x1b0 : bv 32 := 0x002c1c13.
Lemma F_crc32_z_x1b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1b0)%Z) : word) = Some W_crc32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b0 : decode_any W_crc32_z_x1b0 = Some (ShiftImm ALU_SLL 24 24 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1b4 = 0x1cd2c: 002c9c93 *)
Definition W_crc32_z_x1b4 : bv 32 := 0x002c9c93.
Lemma F_crc32_z_x1b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1b4)%Z) : word) = Some W_crc32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b4 : decode_any W_crc32_z_x1b4 = Some (ShiftImm ALU_SLL 25 25 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1b8 = 0x1cd30: 002d1d13 *)
Definition W_crc32_z_x1b8 : bv 32 := 0x002d1d13.
Lemma F_crc32_z_x1b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1b8)%Z) : word) = Some W_crc32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1b8 : decode_any W_crc32_z_x1b8 = Some (ShiftImm ALU_SLL 26 26 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1bc = 0x1cd34: 3fcdfd93 *)
Definition W_crc32_z_x1bc : bv 32 := 0x3fcdfd93.
Lemma F_crc32_z_x1bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1bc)%Z) : word) = Some W_crc32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1bc : decode_any W_crc32_z_x1bc = Some (OpImm ALU_AND 27 27 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1c0 = 0x1cd38: 3fc0f093 *)
Definition W_crc32_z_x1c0 : bv 32 := 0x3fc0f093.
Lemma F_crc32_z_x1c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1c0)%Z) : word) = Some W_crc32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c0 : decode_any W_crc32_z_x1c0 = Some (OpImm ALU_AND 1 1 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1c4 = 0x1cd3c: 3fc6f693 *)
Definition W_crc32_z_x1c4 : bv 32 := 0x3fc6f693.
Lemma F_crc32_z_x1c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1c4)%Z) : word) = Some W_crc32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c4 : decode_any W_crc32_z_x1c4 = Some (OpImm ALU_AND 13 13 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1c8 = 0x1cd40: 01690b33 *)
Definition W_crc32_z_x1c8 : bv 32 := 0x01690b33.
Lemma F_crc32_z_x1c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1c8)%Z) : word) = Some W_crc32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1c8 : decode_any W_crc32_z_x1c8 = Some (Op ALU_ADD 22 18 22, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1cc = 0x1cd44: 01790bb3 *)
Definition W_crc32_z_x1cc : bv 32 := 0x01790bb3.
Lemma F_crc32_z_x1cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1cc)%Z) : word) = Some W_crc32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1cc : decode_any W_crc32_z_x1cc = Some (Op ALU_ADD 23 18 23, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1d0 = 0x1cd48: 01890c33 *)
Definition W_crc32_z_x1d0 : bv 32 := 0x01890c33.
Lemma F_crc32_z_x1d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1d0)%Z) : word) = Some W_crc32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d0 : decode_any W_crc32_z_x1d0 = Some (Op ALU_ADD 24 18 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1d4 = 0x1cd4c: 01990cb3 *)
Definition W_crc32_z_x1d4 : bv 32 := 0x01990cb3.
Lemma F_crc32_z_x1d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1d4)%Z) : word) = Some W_crc32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d4 : decode_any W_crc32_z_x1d4 = Some (Op ALU_ADD 25 18 25, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1d8 = 0x1cd50: 01a90d33 *)
Definition W_crc32_z_x1d8 : bv 32 := 0x01a90d33.
Lemma F_crc32_z_x1d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1d8)%Z) : word) = Some W_crc32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1d8 : decode_any W_crc32_z_x1d8 = Some (Op ALU_ADD 26 18 26, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1dc = 0x1cd54: 01b98db3 *)
Definition W_crc32_z_x1dc : bv 32 := 0x01b98db3.
Lemma F_crc32_z_x1dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1dc)%Z) : word) = Some W_crc32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1dc : decode_any W_crc32_z_x1dc = Some (Op ALU_ADD 27 19 27, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1e0 = 0x1cd58: 001980b3 *)
Definition W_crc32_z_x1e0 : bv 32 := 0x001980b3.
Lemma F_crc32_z_x1e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1e0)%Z) : word) = Some W_crc32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e0 : decode_any W_crc32_z_x1e0 = Some (Op ALU_ADD 1 19 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1e4 = 0x1cd5c: 00d986b3 *)
Definition W_crc32_z_x1e4 : bv 32 := 0x00d986b3.
Lemma F_crc32_z_x1e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1e4)%Z) : word) = Some W_crc32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e4 : decode_any W_crc32_z_x1e4 = Some (Op ALU_ADD 13 19 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1e8 = 0x1cd60: 000d2d03 *)
Definition W_crc32_z_x1e8 : bv 32 := 0x000d2d03.
Lemma F_crc32_z_x1e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1e8)%Z) : word) = Some W_crc32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1e8 : decode_any W_crc32_z_x1e8 = Some (Load SZ4 true 26 26 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1ec = 0x1cd64: 000dad83 *)
Definition W_crc32_z_x1ec : bv 32 := 0x000dad83.
Lemma F_crc32_z_x1ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1ec)%Z) : word) = Some W_crc32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1ec : decode_any W_crc32_z_x1ec = Some (Load SZ4 true 27 27 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1f0 = 0x1cd68: 000b2b03 *)
Definition W_crc32_z_x1f0 : bv 32 := 0x000b2b03.
Lemma F_crc32_z_x1f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1f0)%Z) : word) = Some W_crc32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f0 : decode_any W_crc32_z_x1f0 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1f4 = 0x1cd6c: 000bab83 *)
Definition W_crc32_z_x1f4 : bv 32 := 0x000bab83.
Lemma F_crc32_z_x1f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1f4)%Z) : word) = Some W_crc32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f4 : decode_any W_crc32_z_x1f4 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1f8 = 0x1cd70: 000c2c03 *)
Definition W_crc32_z_x1f8 : bv 32 := 0x000c2c03.
Lemma F_crc32_z_x1f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1f8)%Z) : word) = Some W_crc32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1f8 : decode_any W_crc32_z_x1f8 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x1fc = 0x1cd74: 000cac83 *)
Definition W_crc32_z_x1fc : bv 32 := 0x000cac83.
Lemma F_crc32_z_x1fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x1fc)%Z) : word) = Some W_crc32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x1fc : decode_any W_crc32_z_x1fc = Some (Load SZ4 true 25 25 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x200 = 0x1cd78: 0000a083 *)
Definition W_crc32_z_x200 : bv 32 := 0x0000a083.
Lemma F_crc32_z_x200 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x200)%Z) : word) = Some W_crc32_z_x200.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x200 : decode_any W_crc32_z_x200 = Some (Load SZ4 true 1 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x204 = 0x1cd7c: 0006a683 *)
Definition W_crc32_z_x204 : bv 32 := 0x0006a683.
Lemma F_crc32_z_x204 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x204)%Z) : word) = Some W_crc32_z_x204.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x204 : decode_any W_crc32_z_x204 = Some (Load SZ4 true 13 13 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x208 = 0x1cd80: 016dcb33 *)
Definition W_crc32_z_x208 : bv 32 := 0x016dcb33.
Lemma F_crc32_z_x208 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x208)%Z) : word) = Some W_crc32_z_x208.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x208 : decode_any W_crc32_z_x208 = Some (Op ALU_XOR 22 27 22, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x20c = 0x1cd84: 00e75d93 *)
Definition W_crc32_z_x20c : bv 32 := 0x00e75d93.
Lemma F_crc32_z_x20c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x20c)%Z) : word) = Some W_crc32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x20c : decode_any W_crc32_z_x20c = Some (ShiftImm ALU_SRL 27 14 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x210 = 0x1cd88: 0170cbb3 *)
Definition W_crc32_z_x210 : bv 32 := 0x0170cbb3.
Lemma F_crc32_z_x210 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x210)%Z) : word) = Some W_crc32_z_x210.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x210 : decode_any W_crc32_z_x210 = Some (Op ALU_XOR 23 1 23, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x214 = 0x1cd8c: 00e35093 *)
Definition W_crc32_z_x214 : bv 32 := 0x00e35093.
Lemma F_crc32_z_x214 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x214)%Z) : word) = Some W_crc32_z_x214.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x214 : decode_any W_crc32_z_x214 = Some (ShiftImm ALU_SRL 1 6 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x218 = 0x1cd90: 0186c6b3 *)
Definition W_crc32_z_x218 : bv 32 := 0x0186c6b3.
Lemma F_crc32_z_x218 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x218)%Z) : word) = Some W_crc32_z_x218.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x218 : decode_any W_crc32_z_x218 = Some (Op ALU_XOR 13 13 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x21c = 0x1cd94: 00e8dc13 *)
Definition W_crc32_z_x21c : bv 32 := 0x00e8dc13.
Lemma F_crc32_z_x21c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x21c)%Z) : word) = Some W_crc32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x21c : decode_any W_crc32_z_x21c = Some (ShiftImm ALU_SRL 24 17 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x220 = 0x1cd98: 3fcefe93 *)
Definition W_crc32_z_x220 : bv 32 := 0x3fcefe93.
Lemma F_crc32_z_x220 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x220)%Z) : word) = Some W_crc32_z_x220.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x220 : decode_any W_crc32_z_x220 = Some (OpImm ALU_AND 29 29 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x224 = 0x1cd9c: 3fcf7f13 *)
Definition W_crc32_z_x224 : bv 32 := 0x3fcf7f13.
Lemma F_crc32_z_x224 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x224)%Z) : word) = Some W_crc32_z_x224.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x224 : decode_any W_crc32_z_x224 = Some (OpImm ALU_AND 30 30 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x228 = 0x1cda0: 3fcdfd93 *)
Definition W_crc32_z_x228 : bv 32 := 0x3fcdfd93.
Lemma F_crc32_z_x228 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x228)%Z) : word) = Some W_crc32_z_x228.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x228 : decode_any W_crc32_z_x228 = Some (OpImm ALU_AND 27 27 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x22c = 0x1cda4: 3fc0f093 *)
Definition W_crc32_z_x22c : bv 32 := 0x3fc0f093.
Lemma F_crc32_z_x22c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x22c)%Z) : word) = Some W_crc32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x22c : decode_any W_crc32_z_x22c = Some (OpImm ALU_AND 1 1 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x230 = 0x1cda8: 01d98eb3 *)
Definition W_crc32_z_x230 : bv 32 := 0x01d98eb3.
Lemma F_crc32_z_x230 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x230)%Z) : word) = Some W_crc32_z_x230.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x230 : decode_any W_crc32_z_x230 = Some (Op ALU_ADD 29 19 29, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x234 = 0x1cdac: 01e98f33 *)
Definition W_crc32_z_x234 : bv 32 := 0x01e98f33.
Lemma F_crc32_z_x234 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x234)%Z) : word) = Some W_crc32_z_x234.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x234 : decode_any W_crc32_z_x234 = Some (Op ALU_ADD 30 19 30, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x238 = 0x1cdb0: 01ba0db3 *)
Definition W_crc32_z_x238 : bv 32 := 0x01ba0db3.
Lemma F_crc32_z_x238 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x238)%Z) : word) = Some W_crc32_z_x238.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x238 : decode_any W_crc32_z_x238 = Some (Op ALU_ADD 27 20 27, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x23c = 0x1cdb4: 001a00b3 *)
Definition W_crc32_z_x23c : bv 32 := 0x001a00b3.
Lemma F_crc32_z_x23c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x23c)%Z) : word) = Some W_crc32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x23c : decode_any W_crc32_z_x23c = Some (Op ALU_ADD 1 20 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x240 = 0x1cdb8: 000eae83 *)
Definition W_crc32_z_x240 : bv 32 := 0x000eae83.
Lemma F_crc32_z_x240 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x240)%Z) : word) = Some W_crc32_z_x240.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x240 : decode_any W_crc32_z_x240 = Some (Load SZ4 true 29 29 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x244 = 0x1cdbc: 000f2f03 *)
Definition W_crc32_z_x244 : bv 32 := 0x000f2f03.
Lemma F_crc32_z_x244 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x244)%Z) : word) = Some W_crc32_z_x244.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x244 : decode_any W_crc32_z_x244 = Some (Load SZ4 true 30 30 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x248 = 0x1cdc0: 000dad83 *)
Definition W_crc32_z_x248 : bv 32 := 0x000dad83.
Lemma F_crc32_z_x248 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x248)%Z) : word) = Some W_crc32_z_x248.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x248 : decode_any W_crc32_z_x248 = Some (Load SZ4 true 27 27 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x24c = 0x1cdc4: 0000a083 *)
Definition W_crc32_z_x24c : bv 32 := 0x0000a083.
Lemma F_crc32_z_x24c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x24c)%Z) : word) = Some W_crc32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x24c : decode_any W_crc32_z_x24c = Some (Load SZ4 true 1 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x250 = 0x1cdc8: 019eceb3 *)
Definition W_crc32_z_x250 : bv 32 := 0x019eceb3.
Lemma F_crc32_z_x250 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x250)%Z) : word) = Some W_crc32_z_x250.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x250 : decode_any W_crc32_z_x250 = Some (Op ALU_XOR 29 29 25, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x254 = 0x1cdcc: 00e85c93 *)
Definition W_crc32_z_x254 : bv 32 := 0x00e85c93.
Lemma F_crc32_z_x254 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x254)%Z) : word) = Some W_crc32_z_x254.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x254 : decode_any W_crc32_z_x254 = Some (ShiftImm ALU_SRL 25 16 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x258 = 0x1cdd0: 01af4f33 *)
Definition W_crc32_z_x258 : bv 32 := 0x01af4f33.
Lemma F_crc32_z_x258 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x258)%Z) : word) = Some W_crc32_z_x258.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x258 : decode_any W_crc32_z_x258 = Some (Op ALU_XOR 30 30 26, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x25c = 0x1cdd4: 00e7dd13 *)
Definition W_crc32_z_x25c : bv 32 := 0x00e7dd13.
Lemma F_crc32_z_x25c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x25c)%Z) : word) = Some W_crc32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x25c : decode_any W_crc32_z_x25c = Some (ShiftImm ALU_SRL 26 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x260 = 0x1cdd8: 0187571b *)
Definition W_crc32_z_x260 : bv 32 := 0x0187571b.
Lemma F_crc32_z_x260 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x260)%Z) : word) = Some W_crc32_z_x260.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x260 : decode_any W_crc32_z_x260 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x264 = 0x1cddc: 0183531b *)
Definition W_crc32_z_x264 : bv 32 := 0x0183531b.
Lemma F_crc32_z_x264 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x264)%Z) : word) = Some W_crc32_z_x264.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x264 : decode_any W_crc32_z_x264 = Some (ShiftImm32 ALU_SRL 6 6 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x268 = 0x1cde0: 0188d89b *)
Definition W_crc32_z_x268 : bv 32 := 0x0188d89b.
Lemma F_crc32_z_x268 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x268)%Z) : word) = Some W_crc32_z_x268.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x268 : decode_any W_crc32_z_x268 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x26c = 0x1cde4: 0188581b *)
Definition W_crc32_z_x26c : bv 32 := 0x0188581b.
Lemma F_crc32_z_x26c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x26c)%Z) : word) = Some W_crc32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x26c : decode_any W_crc32_z_x26c = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x270 = 0x1cde8: 0187d79b *)
Definition W_crc32_z_x270 : bv 32 := 0x0187d79b.
Lemma F_crc32_z_x270 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x270)%Z) : word) = Some W_crc32_z_x270.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x270 : decode_any W_crc32_z_x270 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x274 = 0x1cdec: 3fcc7c13 *)
Definition W_crc32_z_x274 : bv 32 := 0x3fcc7c13.
Lemma F_crc32_z_x274 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x274)%Z) : word) = Some W_crc32_z_x274.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x274 : decode_any W_crc32_z_x274 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x278 = 0x1cdf0: 3fccfc93 *)
Definition W_crc32_z_x278 : bv 32 := 0x3fccfc93.
Lemma F_crc32_z_x278 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x278)%Z) : word) = Some W_crc32_z_x278.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x278 : decode_any W_crc32_z_x278 = Some (OpImm ALU_AND 25 25 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x27c = 0x1cdf4: 3fcd7d13 *)
Definition W_crc32_z_x27c : bv 32 := 0x3fcd7d13.
Lemma F_crc32_z_x27c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x27c)%Z) : word) = Some W_crc32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x27c : decode_any W_crc32_z_x27c = Some (OpImm ALU_AND 26 26 1020, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x280 = 0x1cdf8: 00271713 *)
Definition W_crc32_z_x280 : bv 32 := 0x00271713.
Lemma F_crc32_z_x280 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x280)%Z) : word) = Some W_crc32_z_x280.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x280 : decode_any W_crc32_z_x280 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x284 = 0x1cdfc: 00231313 *)
Definition W_crc32_z_x284 : bv 32 := 0x00231313.
Lemma F_crc32_z_x284 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x284)%Z) : word) = Some W_crc32_z_x284.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x284 : decode_any W_crc32_z_x284 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x288 = 0x1ce00: 00289893 *)
Definition W_crc32_z_x288 : bv 32 := 0x00289893.
Lemma F_crc32_z_x288 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x288)%Z) : word) = Some W_crc32_z_x288.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x288 : decode_any W_crc32_z_x288 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x28c = 0x1ce04: 00281813 *)
Definition W_crc32_z_x28c : bv 32 := 0x00281813.
Lemma F_crc32_z_x28c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x28c)%Z) : word) = Some W_crc32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x28c : decode_any W_crc32_z_x28c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x290 = 0x1ce08: 00279793 *)
Definition W_crc32_z_x290 : bv 32 := 0x00279793.
Lemma F_crc32_z_x290 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x290)%Z) : word) = Some W_crc32_z_x290.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x290 : decode_any W_crc32_z_x290 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x294 = 0x1ce0c: 018a0c33 *)
Definition W_crc32_z_x294 : bv 32 := 0x018a0c33.
Lemma F_crc32_z_x294 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x294)%Z) : word) = Some W_crc32_z_x294.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x294 : decode_any W_crc32_z_x294 = Some (Op ALU_ADD 24 20 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x298 = 0x1ce10: 019a0cb3 *)
Definition W_crc32_z_x298 : bv 32 := 0x019a0cb3.
Lemma F_crc32_z_x298 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x298)%Z) : word) = Some W_crc32_z_x298.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x298 : decode_any W_crc32_z_x298 = Some (Op ALU_ADD 25 20 25, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x29c = 0x1ce14: 01aa0d33 *)
Definition W_crc32_z_x29c : bv 32 := 0x01aa0d33.
Lemma F_crc32_z_x29c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x29c)%Z) : word) = Some W_crc32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x29c : decode_any W_crc32_z_x29c = Some (Op ALU_ADD 26 20 26, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2a0 = 0x1ce18: 00ea8733 *)
Definition W_crc32_z_x2a0 : bv 32 := 0x00ea8733.
Lemma F_crc32_z_x2a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2a0)%Z) : word) = Some W_crc32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a0 : decode_any W_crc32_z_x2a0 = Some (Op ALU_ADD 14 21 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2a4 = 0x1ce1c: 006a8333 *)
Definition W_crc32_z_x2a4 : bv 32 := 0x006a8333.
Lemma F_crc32_z_x2a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2a4)%Z) : word) = Some W_crc32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a4 : decode_any W_crc32_z_x2a4 = Some (Op ALU_ADD 6 21 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2a8 = 0x1ce20: 011a88b3 *)
Definition W_crc32_z_x2a8 : bv 32 := 0x011a88b3.
Lemma F_crc32_z_x2a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2a8)%Z) : word) = Some W_crc32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2a8 : decode_any W_crc32_z_x2a8 = Some (Op ALU_ADD 17 21 17, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2ac = 0x1ce24: 010a8833 *)
Definition W_crc32_z_x2ac : bv 32 := 0x010a8833.
Lemma F_crc32_z_x2ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2ac)%Z) : word) = Some W_crc32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2ac : decode_any W_crc32_z_x2ac = Some (Op ALU_ADD 16 21 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2b0 = 0x1ce28: 00fa87b3 *)
Definition W_crc32_z_x2b0 : bv 32 := 0x00fa87b3.
Lemma F_crc32_z_x2b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2b0)%Z) : word) = Some W_crc32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b0 : decode_any W_crc32_z_x2b0 = Some (Op ALU_ADD 15 21 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2b4 = 0x1ce2c: 000c2c03 *)
Definition W_crc32_z_x2b4 : bv 32 := 0x000c2c03.
Lemma F_crc32_z_x2b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2b4)%Z) : word) = Some W_crc32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b4 : decode_any W_crc32_z_x2b4 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2b8 = 0x1ce30: 000cac83 *)
Definition W_crc32_z_x2b8 : bv 32 := 0x000cac83.
Lemma F_crc32_z_x2b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2b8)%Z) : word) = Some W_crc32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2b8 : decode_any W_crc32_z_x2b8 = Some (Load SZ4 true 25 25 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2bc = 0x1ce34: 000d2d03 *)
Definition W_crc32_z_x2bc : bv 32 := 0x000d2d03.
Lemma F_crc32_z_x2bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2bc)%Z) : word) = Some W_crc32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2bc : decode_any W_crc32_z_x2bc = Some (Load SZ4 true 26 26 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2c0 = 0x1ce38: 00072703 *)
Definition W_crc32_z_x2c0 : bv 32 := 0x00072703.
Lemma F_crc32_z_x2c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2c0)%Z) : word) = Some W_crc32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c0 : decode_any W_crc32_z_x2c0 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2c4 = 0x1ce3c: 00032303 *)
Definition W_crc32_z_x2c4 : bv 32 := 0x00032303.
Lemma F_crc32_z_x2c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2c4)%Z) : word) = Some W_crc32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c4 : decode_any W_crc32_z_x2c4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2c8 = 0x1ce40: 0008a883 *)
Definition W_crc32_z_x2c8 : bv 32 := 0x0008a883.
Lemma F_crc32_z_x2c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2c8)%Z) : word) = Some W_crc32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2c8 : decode_any W_crc32_z_x2c8 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2cc = 0x1ce44: 00082803 *)
Definition W_crc32_z_x2cc : bv 32 := 0x00082803.
Lemma F_crc32_z_x2cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2cc)%Z) : word) = Some W_crc32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2cc : decode_any W_crc32_z_x2cc = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2d0 = 0x1ce48: 0007a783 *)
Definition W_crc32_z_x2d0 : bv 32 := 0x0007a783.
Lemma F_crc32_z_x2d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2d0)%Z) : word) = Some W_crc32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d0 : decode_any W_crc32_z_x2d0 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2d4 = 0x1ce4c: 01b74733 *)
Definition W_crc32_z_x2d4 : bv 32 := 0x01b74733.
Lemma F_crc32_z_x2d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2d4)%Z) : word) = Some W_crc32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d4 : decode_any W_crc32_z_x2d4 = Some (Op ALU_XOR 14 14 27, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2d8 = 0x1ce50: 00134333 *)
Definition W_crc32_z_x2d8 : bv 32 := 0x00134333.
Lemma F_crc32_z_x2d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2d8)%Z) : word) = Some W_crc32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2d8 : decode_any W_crc32_z_x2d8 = Some (Op ALU_XOR 6 6 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2dc = 0x1ce54: 0188c8b3 *)
Definition W_crc32_z_x2dc : bv 32 := 0x0188c8b3.
Lemma F_crc32_z_x2dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2dc)%Z) : word) = Some W_crc32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2dc : decode_any W_crc32_z_x2dc = Some (Op ALU_XOR 17 17 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2e0 = 0x1ce58: 01984833 *)
Definition W_crc32_z_x2e0 : bv 32 := 0x01984833.
Lemma F_crc32_z_x2e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2e0)%Z) : word) = Some W_crc32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e0 : decode_any W_crc32_z_x2e0 = Some (Op ALU_XOR 16 16 25, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2e4 = 0x1ce5c: 01a7c7b3 *)
Definition W_crc32_z_x2e4 : bv 32 := 0x01a7c7b3.
Lemma F_crc32_z_x2e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2e4)%Z) : word) = Some W_crc32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e4 : decode_any W_crc32_z_x2e4 = Some (Op ALU_XOR 15 15 26, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2e8 = 0x1ce60: 01674733 *)
Definition W_crc32_z_x2e8 : bv 32 := 0x01674733.
Lemma F_crc32_z_x2e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2e8)%Z) : word) = Some W_crc32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2e8 : decode_any W_crc32_z_x2e8 = Some (Op ALU_XOR 14 14 22, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2ec = 0x1ce64: 01734333 *)
Definition W_crc32_z_x2ec : bv 32 := 0x01734333.
Lemma F_crc32_z_x2ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2ec)%Z) : word) = Some W_crc32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2ec : decode_any W_crc32_z_x2ec = Some (Op ALU_XOR 6 6 23, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2f0 = 0x1ce68: 00d8c8b3 *)
Definition W_crc32_z_x2f0 : bv 32 := 0x00d8c8b3.
Lemma F_crc32_z_x2f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2f0)%Z) : word) = Some W_crc32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f0 : decode_any W_crc32_z_x2f0 = Some (Op ALU_XOR 17 17 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2f4 = 0x1ce6c: 01d84833 *)
Definition W_crc32_z_x2f4 : bv 32 := 0x01d84833.
Lemma F_crc32_z_x2f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2f4)%Z) : word) = Some W_crc32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f4 : decode_any W_crc32_z_x2f4 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2f8 = 0x1ce70: 01e7c7b3 *)
Definition W_crc32_z_x2f8 : bv 32 := 0x01e7c7b3.
Lemma F_crc32_z_x2f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2f8)%Z) : word) = Some W_crc32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2f8 : decode_any W_crc32_z_x2f8 = Some (Op ALU_XOR 15 15 30, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x2fc = 0x1ce74: 01458593 *)
Definition W_crc32_z_x2fc : bv 32 := 0x01458593.
Lemma F_crc32_z_x2fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x2fc)%Z) : word) = Some W_crc32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x2fc : decode_any W_crc32_z_x2fc = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x300 = 0x1ce78: e2039ae3 *)
Definition W_crc32_z_x300 : bv 32 := 0xe2039ae3.
Lemma F_crc32_z_x300 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x300)%Z) : word) = Some W_crc32_z_x300.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x300 : decode_any W_crc32_z_x300 = Some (Branch BC_NE 7 0 7732, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x304 = 0x1ce7c: 00028593 *)
Definition W_crc32_z_x304 : bv 32 := 0x00028593.
Lemma F_crc32_z_x304 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x304)%Z) : word) = Some W_crc32_z_x304.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x304 : decode_any W_crc32_z_x304 = Some (OpImm ALU_ADD 11 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x308 = 0x1ce80: 0032f693 *)
Definition W_crc32_z_x308 : bv 32 := 0x0032f693.
Lemma F_crc32_z_x308 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x308)%Z) : word) = Some W_crc32_z_x308.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x308 : decode_any W_crc32_z_x308 = Some (OpImm ALU_AND 13 5 3, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x30c = 0x1ce84: 02068063 *)
Definition W_crc32_z_x30c : bv 32 := 0x02068063.
Lemma F_crc32_z_x30c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x30c)%Z) : word) = Some W_crc32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x30c : decode_any W_crc32_z_x30c = Some (Branch BC_EQ 13 0 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x310 = 0x1ce88: 4680006f *)
Definition W_crc32_z_x310 : bv 32 := 0x4680006f.
Lemma F_crc32_z_x310 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x310)%Z) : word) = Some W_crc32_z_x310.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x310 : decode_any W_crc32_z_x310 = Some (Jal 0 1128, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x314 = 0x1ce8c: 00000313 *)
Definition W_crc32_z_x314 : bv 32 := 0x00000313.
Lemma F_crc32_z_x314 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x314)%Z) : word) = Some W_crc32_z_x314.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x314 : decode_any W_crc32_z_x314 = Some (OpImm ALU_ADD 6 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x318 = 0x1ce90: 00000893 *)
Definition W_crc32_z_x318 : bv 32 := 0x00000893.
Lemma F_crc32_z_x318 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x318)%Z) : word) = Some W_crc32_z_x318.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x318 : decode_any W_crc32_z_x318 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x31c = 0x1ce94: 00000813 *)
Definition W_crc32_z_x31c : bv 32 := 0x00000813.
Lemma F_crc32_z_x31c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x31c)%Z) : word) = Some W_crc32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x31c : decode_any W_crc32_z_x31c = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x320 = 0x1ce98: 00000793 *)
Definition W_crc32_z_x320 : bv 32 := 0x00000793.
Lemma F_crc32_z_x320 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x320)%Z) : word) = Some W_crc32_z_x320.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x320 : decode_any W_crc32_z_x320 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x324 = 0x1ce9c: 0032f693 *)
Definition W_crc32_z_x324 : bv 32 := 0x0032f693.
Lemma F_crc32_z_x324 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x324)%Z) : word) = Some W_crc32_z_x324.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x324 : decode_any W_crc32_z_x324 = Some (OpImm ALU_AND 13 5 3, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x328 = 0x1cea0: 44069863 *)
Definition W_crc32_z_x328 : bv 32 := 0x44069863.
Lemma F_crc32_z_x328 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x328)%Z) : word) = Some W_crc32_z_x328.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x328 : decode_any W_crc32_z_x328 = Some (Branch BC_NE 13 0 1104, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x32c = 0x1cea4: ffb00693 *)
Definition W_crc32_z_x32c : bv 32 := 0xffb00693.
Lemma F_crc32_z_x32c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x32c)%Z) : word) = Some W_crc32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x32c : decode_any W_crc32_z_x32c = Some (OpImm ALU_ADD 13 0 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x330 = 0x1cea8: 44b6e463 *)
Definition W_crc32_z_x330 : bv 32 := 0x44b6e463.
Lemma F_crc32_z_x330 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x330)%Z) : word) = Some W_crc32_z_x330.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x330 : decode_any W_crc32_z_x330 = Some (Branch BC_LTU 13 11 1096, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x334 = 0x1ceac: ff700693 *)
Definition W_crc32_z_x334 : bv 32 := 0xff700693.
Lemma F_crc32_z_x334 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x334)%Z) : word) = Some W_crc32_z_x334.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x334 : decode_any W_crc32_z_x334 = Some (OpImm ALU_ADD 13 0 4087, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x338 = 0x1ceb0: 44b6e063 *)
Definition W_crc32_z_x338 : bv 32 := 0x44b6e063.
Lemma F_crc32_z_x338 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x338)%Z) : word) = Some W_crc32_z_x338.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x338 : decode_any W_crc32_z_x338 = Some (Branch BC_LTU 13 11 1088, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x33c = 0x1ceb4: ff300693 *)
Definition W_crc32_z_x33c : bv 32 := 0xff300693.
Lemma F_crc32_z_x33c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x33c)%Z) : word) = Some W_crc32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x33c : decode_any W_crc32_z_x33c = Some (OpImm ALU_ADD 13 0 4083, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x340 = 0x1ceb8: 42b6ec63 *)
Definition W_crc32_z_x340 : bv 32 := 0x42b6ec63.
Lemma F_crc32_z_x340 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x340)%Z) : word) = Some W_crc32_z_x340.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x340 : decode_any W_crc32_z_x340 = Some (Branch BC_LTU 13 11 1080, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x344 = 0x1cebc: fef00693 *)
Definition W_crc32_z_x344 : bv 32 := 0xfef00693.
Lemma F_crc32_z_x344 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x344)%Z) : word) = Some W_crc32_z_x344.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x344 : decode_any W_crc32_z_x344 = Some (OpImm ALU_ADD 13 0 4079, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x348 = 0x1cec0: 42b6e863 *)
Definition W_crc32_z_x348 : bv 32 := 0x42b6e863.
Lemma F_crc32_z_x348 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x348)%Z) : word) = Some W_crc32_z_x348.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x348 : decode_any W_crc32_z_x348 = Some (Branch BC_LTU 13 11 1072, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x34c = 0x1cec4: feb00693 *)
Definition W_crc32_z_x34c : bv 32 := 0xfeb00693.
Lemma F_crc32_z_x34c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x34c)%Z) : word) = Some W_crc32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x34c : decode_any W_crc32_z_x34c = Some (OpImm ALU_ADD 13 0 4075, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x350 = 0x1cec8: 42b6e463 *)
Definition W_crc32_z_x350 : bv 32 := 0x42b6e463.
Lemma F_crc32_z_x350 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x350)%Z) : word) = Some W_crc32_z_x350.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x350 : decode_any W_crc32_z_x350 = Some (Branch BC_LTU 13 11 1064, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x354 = 0x1cecc: 0005a283 *)
Definition W_crc32_z_x354 : bv 32 := 0x0005a283.
Lemma F_crc32_z_x354 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x354)%Z) : word) = Some W_crc32_z_x354.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x354 : decode_any W_crc32_z_x354 = Some (Load SZ4 true 5 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x358 = 0x1ced0: 0045a383 *)
Definition W_crc32_z_x358 : bv 32 := 0x0045a383.
Lemma F_crc32_z_x358 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x358)%Z) : word) = Some W_crc32_z_x358.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x358 : decode_any W_crc32_z_x358 = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x35c = 0x1ced4: 0085ae03 *)
Definition W_crc32_z_x35c : bv 32 := 0x0085ae03.
Lemma F_crc32_z_x35c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x35c)%Z) : word) = Some W_crc32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x35c : decode_any W_crc32_z_x35c = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x360 = 0x1ced8: 00c5ae83 *)
Definition W_crc32_z_x360 : bv 32 := 0x00c5ae83.
Lemma F_crc32_z_x360 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x360)%Z) : word) = Some W_crc32_z_x360.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x360 : decode_any W_crc32_z_x360 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x364 = 0x1cedc: 00e2c6b3 *)
Definition W_crc32_z_x364 : bv 32 := 0x00e2c6b3.
Lemma F_crc32_z_x364 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x364)%Z) : word) = Some W_crc32_z_x364.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x364 : decode_any W_crc32_z_x364 = Some (Op ALU_XOR 13 5 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x368 = 0x1cee0: 0ff6f713 *)
Definition W_crc32_z_x368 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x368 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x368)%Z) : word) = Some W_crc32_z_x368.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x368 : decode_any W_crc32_z_x368 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x36c = 0x1cee4: 00271713 *)
Definition W_crc32_z_x36c : bv 32 := 0x00271713.
Lemma F_crc32_z_x36c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x36c)%Z) : word) = Some W_crc32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x36c : decode_any W_crc32_z_x36c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x370 = 0x1cee8: 00e50733 *)
Definition W_crc32_z_x370 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x370 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x370)%Z) : word) = Some W_crc32_z_x370.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x370 : decode_any W_crc32_z_x370 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x374 = 0x1ceec: 00072703 *)
Definition W_crc32_z_x374 : bv 32 := 0x00072703.
Lemma F_crc32_z_x374 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x374)%Z) : word) = Some W_crc32_z_x374.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x374 : decode_any W_crc32_z_x374 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x378 = 0x1cef0: 0086d69b *)
Definition W_crc32_z_x378 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x378 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x378)%Z) : word) = Some W_crc32_z_x378.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x378 : decode_any W_crc32_z_x378 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x37c = 0x1cef4: 00d746b3 *)
Definition W_crc32_z_x37c : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x37c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x37c)%Z) : word) = Some W_crc32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x37c : decode_any W_crc32_z_x37c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x380 = 0x1cef8: 0ff6f713 *)
Definition W_crc32_z_x380 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x380 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x380)%Z) : word) = Some W_crc32_z_x380.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x380 : decode_any W_crc32_z_x380 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x384 = 0x1cefc: 00271713 *)
Definition W_crc32_z_x384 : bv 32 := 0x00271713.
Lemma F_crc32_z_x384 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x384)%Z) : word) = Some W_crc32_z_x384.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x384 : decode_any W_crc32_z_x384 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x388 = 0x1cf00: 00e50733 *)
Definition W_crc32_z_x388 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x388 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x388)%Z) : word) = Some W_crc32_z_x388.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x388 : decode_any W_crc32_z_x388 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x38c = 0x1cf04: 00072703 *)
Definition W_crc32_z_x38c : bv 32 := 0x00072703.
Lemma F_crc32_z_x38c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x38c)%Z) : word) = Some W_crc32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x38c : decode_any W_crc32_z_x38c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x390 = 0x1cf08: 0086d69b *)
Definition W_crc32_z_x390 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x390 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x390)%Z) : word) = Some W_crc32_z_x390.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x390 : decode_any W_crc32_z_x390 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x394 = 0x1cf0c: 00d746b3 *)
Definition W_crc32_z_x394 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x394 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x394)%Z) : word) = Some W_crc32_z_x394.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x394 : decode_any W_crc32_z_x394 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x398 = 0x1cf10: 0ff6f713 *)
Definition W_crc32_z_x398 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x398 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x398)%Z) : word) = Some W_crc32_z_x398.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x398 : decode_any W_crc32_z_x398 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x39c = 0x1cf14: 00271713 *)
Definition W_crc32_z_x39c : bv 32 := 0x00271713.
Lemma F_crc32_z_x39c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x39c)%Z) : word) = Some W_crc32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x39c : decode_any W_crc32_z_x39c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3a0 = 0x1cf18: 00e50733 *)
Definition W_crc32_z_x3a0 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x3a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3a0)%Z) : word) = Some W_crc32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a0 : decode_any W_crc32_z_x3a0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3a4 = 0x1cf1c: 00072703 *)
Definition W_crc32_z_x3a4 : bv 32 := 0x00072703.
Lemma F_crc32_z_x3a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3a4)%Z) : word) = Some W_crc32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a4 : decode_any W_crc32_z_x3a4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3a8 = 0x1cf20: 0086d69b *)
Definition W_crc32_z_x3a8 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x3a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3a8)%Z) : word) = Some W_crc32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3a8 : decode_any W_crc32_z_x3a8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3ac = 0x1cf24: 00d746b3 *)
Definition W_crc32_z_x3ac : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x3ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3ac)%Z) : word) = Some W_crc32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3ac : decode_any W_crc32_z_x3ac = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3b0 = 0x1cf28: 0ff6f713 *)
Definition W_crc32_z_x3b0 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x3b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3b0)%Z) : word) = Some W_crc32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b0 : decode_any W_crc32_z_x3b0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3b4 = 0x1cf2c: 00271713 *)
Definition W_crc32_z_x3b4 : bv 32 := 0x00271713.
Lemma F_crc32_z_x3b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3b4)%Z) : word) = Some W_crc32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b4 : decode_any W_crc32_z_x3b4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3b8 = 0x1cf30: 00e50733 *)
Definition W_crc32_z_x3b8 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x3b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3b8)%Z) : word) = Some W_crc32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3b8 : decode_any W_crc32_z_x3b8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3bc = 0x1cf34: 00072703 *)
Definition W_crc32_z_x3bc : bv 32 := 0x00072703.
Lemma F_crc32_z_x3bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3bc)%Z) : word) = Some W_crc32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3bc : decode_any W_crc32_z_x3bc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3c0 = 0x1cf38: 0086d69b *)
Definition W_crc32_z_x3c0 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x3c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3c0)%Z) : word) = Some W_crc32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c0 : decode_any W_crc32_z_x3c0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3c4 = 0x1cf3c: 0066c6b3 *)
Definition W_crc32_z_x3c4 : bv 32 := 0x0066c6b3.
Lemma F_crc32_z_x3c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3c4)%Z) : word) = Some W_crc32_z_x3c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c4 : decode_any W_crc32_z_x3c4 = Some (Op ALU_XOR 13 13 6, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3c8 = 0x1cf40: 0076c6b3 *)
Definition W_crc32_z_x3c8 : bv 32 := 0x0076c6b3.
Lemma F_crc32_z_x3c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3c8)%Z) : word) = Some W_crc32_z_x3c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3c8 : decode_any W_crc32_z_x3c8 = Some (Op ALU_XOR 13 13 7, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3cc = 0x1cf44: 00e6c6b3 *)
Definition W_crc32_z_x3cc : bv 32 := 0x00e6c6b3.
Lemma F_crc32_z_x3cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3cc)%Z) : word) = Some W_crc32_z_x3cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3cc : decode_any W_crc32_z_x3cc = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3d0 = 0x1cf48: 0ff6f713 *)
Definition W_crc32_z_x3d0 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x3d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3d0)%Z) : word) = Some W_crc32_z_x3d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d0 : decode_any W_crc32_z_x3d0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3d4 = 0x1cf4c: 00271713 *)
Definition W_crc32_z_x3d4 : bv 32 := 0x00271713.
Lemma F_crc32_z_x3d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3d4)%Z) : word) = Some W_crc32_z_x3d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d4 : decode_any W_crc32_z_x3d4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3d8 = 0x1cf50: 00e50733 *)
Definition W_crc32_z_x3d8 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x3d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3d8)%Z) : word) = Some W_crc32_z_x3d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3d8 : decode_any W_crc32_z_x3d8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3dc = 0x1cf54: 00072703 *)
Definition W_crc32_z_x3dc : bv 32 := 0x00072703.
Lemma F_crc32_z_x3dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3dc)%Z) : word) = Some W_crc32_z_x3dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3dc : decode_any W_crc32_z_x3dc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3e0 = 0x1cf58: 0086d69b *)
Definition W_crc32_z_x3e0 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x3e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3e0)%Z) : word) = Some W_crc32_z_x3e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e0 : decode_any W_crc32_z_x3e0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3e4 = 0x1cf5c: 00d746b3 *)
Definition W_crc32_z_x3e4 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x3e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3e4)%Z) : word) = Some W_crc32_z_x3e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e4 : decode_any W_crc32_z_x3e4 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3e8 = 0x1cf60: 0ff6f713 *)
Definition W_crc32_z_x3e8 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x3e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3e8)%Z) : word) = Some W_crc32_z_x3e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3e8 : decode_any W_crc32_z_x3e8 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3ec = 0x1cf64: 00271713 *)
Definition W_crc32_z_x3ec : bv 32 := 0x00271713.
Lemma F_crc32_z_x3ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3ec)%Z) : word) = Some W_crc32_z_x3ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3ec : decode_any W_crc32_z_x3ec = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3f0 = 0x1cf68: 00e50733 *)
Definition W_crc32_z_x3f0 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x3f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3f0)%Z) : word) = Some W_crc32_z_x3f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f0 : decode_any W_crc32_z_x3f0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3f4 = 0x1cf6c: 00072703 *)
Definition W_crc32_z_x3f4 : bv 32 := 0x00072703.
Lemma F_crc32_z_x3f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3f4)%Z) : word) = Some W_crc32_z_x3f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f4 : decode_any W_crc32_z_x3f4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3f8 = 0x1cf70: 0086d69b *)
Definition W_crc32_z_x3f8 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x3f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3f8)%Z) : word) = Some W_crc32_z_x3f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3f8 : decode_any W_crc32_z_x3f8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x3fc = 0x1cf74: 00d746b3 *)
Definition W_crc32_z_x3fc : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x3fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x3fc)%Z) : word) = Some W_crc32_z_x3fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x3fc : decode_any W_crc32_z_x3fc = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x400 = 0x1cf78: 0ff6f713 *)
Definition W_crc32_z_x400 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x400 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x400)%Z) : word) = Some W_crc32_z_x400.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x400 : decode_any W_crc32_z_x400 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x404 = 0x1cf7c: 00271713 *)
Definition W_crc32_z_x404 : bv 32 := 0x00271713.
Lemma F_crc32_z_x404 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x404)%Z) : word) = Some W_crc32_z_x404.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x404 : decode_any W_crc32_z_x404 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x408 = 0x1cf80: 00e50733 *)
Definition W_crc32_z_x408 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x408 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x408)%Z) : word) = Some W_crc32_z_x408.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x408 : decode_any W_crc32_z_x408 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x40c = 0x1cf84: 00072703 *)
Definition W_crc32_z_x40c : bv 32 := 0x00072703.
Lemma F_crc32_z_x40c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x40c)%Z) : word) = Some W_crc32_z_x40c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x40c : decode_any W_crc32_z_x40c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x410 = 0x1cf88: 0086d69b *)
Definition W_crc32_z_x410 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x410 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x410)%Z) : word) = Some W_crc32_z_x410.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x410 : decode_any W_crc32_z_x410 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x414 = 0x1cf8c: 00d746b3 *)
Definition W_crc32_z_x414 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x414 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x414)%Z) : word) = Some W_crc32_z_x414.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x414 : decode_any W_crc32_z_x414 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x418 = 0x1cf90: 0ff6f713 *)
Definition W_crc32_z_x418 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x418 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x418)%Z) : word) = Some W_crc32_z_x418.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x418 : decode_any W_crc32_z_x418 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x41c = 0x1cf94: 00271713 *)
Definition W_crc32_z_x41c : bv 32 := 0x00271713.
Lemma F_crc32_z_x41c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x41c)%Z) : word) = Some W_crc32_z_x41c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x41c : decode_any W_crc32_z_x41c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x420 = 0x1cf98: 00e50733 *)
Definition W_crc32_z_x420 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x420 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x420)%Z) : word) = Some W_crc32_z_x420.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x420 : decode_any W_crc32_z_x420 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x424 = 0x1cf9c: 00072703 *)
Definition W_crc32_z_x424 : bv 32 := 0x00072703.
Lemma F_crc32_z_x424 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x424)%Z) : word) = Some W_crc32_z_x424.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x424 : decode_any W_crc32_z_x424 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x428 = 0x1cfa0: 0086d69b *)
Definition W_crc32_z_x428 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x428 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x428)%Z) : word) = Some W_crc32_z_x428.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x428 : decode_any W_crc32_z_x428 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x42c = 0x1cfa4: 0116c6b3 *)
Definition W_crc32_z_x42c : bv 32 := 0x0116c6b3.
Lemma F_crc32_z_x42c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x42c)%Z) : word) = Some W_crc32_z_x42c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x42c : decode_any W_crc32_z_x42c = Some (Op ALU_XOR 13 13 17, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x430 = 0x1cfa8: 01c6c6b3 *)
Definition W_crc32_z_x430 : bv 32 := 0x01c6c6b3.
Lemma F_crc32_z_x430 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x430)%Z) : word) = Some W_crc32_z_x430.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x430 : decode_any W_crc32_z_x430 = Some (Op ALU_XOR 13 13 28, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x434 = 0x1cfac: 00e6c6b3 *)
Definition W_crc32_z_x434 : bv 32 := 0x00e6c6b3.
Lemma F_crc32_z_x434 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x434)%Z) : word) = Some W_crc32_z_x434.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x434 : decode_any W_crc32_z_x434 = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x438 = 0x1cfb0: 0ff6f713 *)
Definition W_crc32_z_x438 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x438 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x438)%Z) : word) = Some W_crc32_z_x438.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x438 : decode_any W_crc32_z_x438 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x43c = 0x1cfb4: 00271713 *)
Definition W_crc32_z_x43c : bv 32 := 0x00271713.
Lemma F_crc32_z_x43c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x43c)%Z) : word) = Some W_crc32_z_x43c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x43c : decode_any W_crc32_z_x43c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x440 = 0x1cfb8: 00e50733 *)
Definition W_crc32_z_x440 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x440 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x440)%Z) : word) = Some W_crc32_z_x440.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x440 : decode_any W_crc32_z_x440 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x444 = 0x1cfbc: 00072703 *)
Definition W_crc32_z_x444 : bv 32 := 0x00072703.
Lemma F_crc32_z_x444 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x444)%Z) : word) = Some W_crc32_z_x444.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x444 : decode_any W_crc32_z_x444 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x448 = 0x1cfc0: 0086d69b *)
Definition W_crc32_z_x448 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x448 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x448)%Z) : word) = Some W_crc32_z_x448.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x448 : decode_any W_crc32_z_x448 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x44c = 0x1cfc4: 00d746b3 *)
Definition W_crc32_z_x44c : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x44c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x44c)%Z) : word) = Some W_crc32_z_x44c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x44c : decode_any W_crc32_z_x44c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x450 = 0x1cfc8: 0ff6f713 *)
Definition W_crc32_z_x450 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x450 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x450)%Z) : word) = Some W_crc32_z_x450.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x450 : decode_any W_crc32_z_x450 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x454 = 0x1cfcc: 00271713 *)
Definition W_crc32_z_x454 : bv 32 := 0x00271713.
Lemma F_crc32_z_x454 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x454)%Z) : word) = Some W_crc32_z_x454.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x454 : decode_any W_crc32_z_x454 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x458 = 0x1cfd0: 00e50733 *)
Definition W_crc32_z_x458 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x458 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x458)%Z) : word) = Some W_crc32_z_x458.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x458 : decode_any W_crc32_z_x458 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x45c = 0x1cfd4: 00072703 *)
Definition W_crc32_z_x45c : bv 32 := 0x00072703.
Lemma F_crc32_z_x45c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x45c)%Z) : word) = Some W_crc32_z_x45c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x45c : decode_any W_crc32_z_x45c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x460 = 0x1cfd8: 0086d69b *)
Definition W_crc32_z_x460 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x460 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x460)%Z) : word) = Some W_crc32_z_x460.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x460 : decode_any W_crc32_z_x460 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x464 = 0x1cfdc: 00d746b3 *)
Definition W_crc32_z_x464 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x464 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x464)%Z) : word) = Some W_crc32_z_x464.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x464 : decode_any W_crc32_z_x464 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x468 = 0x1cfe0: 0ff6f713 *)
Definition W_crc32_z_x468 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x468 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x468)%Z) : word) = Some W_crc32_z_x468.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x468 : decode_any W_crc32_z_x468 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x46c = 0x1cfe4: 00271713 *)
Definition W_crc32_z_x46c : bv 32 := 0x00271713.
Lemma F_crc32_z_x46c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x46c)%Z) : word) = Some W_crc32_z_x46c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x46c : decode_any W_crc32_z_x46c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x470 = 0x1cfe8: 00e50733 *)
Definition W_crc32_z_x470 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x470 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x470)%Z) : word) = Some W_crc32_z_x470.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x470 : decode_any W_crc32_z_x470 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x474 = 0x1cfec: 00072703 *)
Definition W_crc32_z_x474 : bv 32 := 0x00072703.
Lemma F_crc32_z_x474 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x474)%Z) : word) = Some W_crc32_z_x474.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x474 : decode_any W_crc32_z_x474 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x478 = 0x1cff0: 0086d69b *)
Definition W_crc32_z_x478 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x478 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x478)%Z) : word) = Some W_crc32_z_x478.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x478 : decode_any W_crc32_z_x478 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x47c = 0x1cff4: 00d746b3 *)
Definition W_crc32_z_x47c : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x47c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x47c)%Z) : word) = Some W_crc32_z_x47c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x47c : decode_any W_crc32_z_x47c = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x480 = 0x1cff8: 0ff6f713 *)
Definition W_crc32_z_x480 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x480 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x480)%Z) : word) = Some W_crc32_z_x480.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x480 : decode_any W_crc32_z_x480 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x484 = 0x1cffc: 00271713 *)
Definition W_crc32_z_x484 : bv 32 := 0x00271713.
Lemma F_crc32_z_x484 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x484)%Z) : word) = Some W_crc32_z_x484.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x484 : decode_any W_crc32_z_x484 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x488 = 0x1d000: 00e50733 *)
Definition W_crc32_z_x488 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x488 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x488)%Z) : word) = Some W_crc32_z_x488.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x488 : decode_any W_crc32_z_x488 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x48c = 0x1d004: 00072703 *)
Definition W_crc32_z_x48c : bv 32 := 0x00072703.
Lemma F_crc32_z_x48c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x48c)%Z) : word) = Some W_crc32_z_x48c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x48c : decode_any W_crc32_z_x48c = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x490 = 0x1d008: 0086d69b *)
Definition W_crc32_z_x490 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x490 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x490)%Z) : word) = Some W_crc32_z_x490.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x490 : decode_any W_crc32_z_x490 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x494 = 0x1d00c: 0106c6b3 *)
Definition W_crc32_z_x494 : bv 32 := 0x0106c6b3.
Lemma F_crc32_z_x494 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x494)%Z) : word) = Some W_crc32_z_x494.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x494 : decode_any W_crc32_z_x494 = Some (Op ALU_XOR 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x498 = 0x1d010: 01d6c6b3 *)
Definition W_crc32_z_x498 : bv 32 := 0x01d6c6b3.
Lemma F_crc32_z_x498 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x498)%Z) : word) = Some W_crc32_z_x498.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x498 : decode_any W_crc32_z_x498 = Some (Op ALU_XOR 13 13 29, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x49c = 0x1d014: 00e6c6b3 *)
Definition W_crc32_z_x49c : bv 32 := 0x00e6c6b3.
Lemma F_crc32_z_x49c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x49c)%Z) : word) = Some W_crc32_z_x49c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x49c : decode_any W_crc32_z_x49c = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4a0 = 0x1d018: 0ff6f713 *)
Definition W_crc32_z_x4a0 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x4a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4a0)%Z) : word) = Some W_crc32_z_x4a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a0 : decode_any W_crc32_z_x4a0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4a4 = 0x1d01c: 00271713 *)
Definition W_crc32_z_x4a4 : bv 32 := 0x00271713.
Lemma F_crc32_z_x4a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4a4)%Z) : word) = Some W_crc32_z_x4a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a4 : decode_any W_crc32_z_x4a4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4a8 = 0x1d020: 00e50733 *)
Definition W_crc32_z_x4a8 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x4a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4a8)%Z) : word) = Some W_crc32_z_x4a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4a8 : decode_any W_crc32_z_x4a8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4ac = 0x1d024: 00072703 *)
Definition W_crc32_z_x4ac : bv 32 := 0x00072703.
Lemma F_crc32_z_x4ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4ac)%Z) : word) = Some W_crc32_z_x4ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4ac : decode_any W_crc32_z_x4ac = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4b0 = 0x1d028: 0086d69b *)
Definition W_crc32_z_x4b0 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x4b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4b0)%Z) : word) = Some W_crc32_z_x4b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b0 : decode_any W_crc32_z_x4b0 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4b4 = 0x1d02c: 00d746b3 *)
Definition W_crc32_z_x4b4 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x4b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4b4)%Z) : word) = Some W_crc32_z_x4b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b4 : decode_any W_crc32_z_x4b4 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4b8 = 0x1d030: 0ff6f713 *)
Definition W_crc32_z_x4b8 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x4b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4b8)%Z) : word) = Some W_crc32_z_x4b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4b8 : decode_any W_crc32_z_x4b8 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4bc = 0x1d034: 00271713 *)
Definition W_crc32_z_x4bc : bv 32 := 0x00271713.
Lemma F_crc32_z_x4bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4bc)%Z) : word) = Some W_crc32_z_x4bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4bc : decode_any W_crc32_z_x4bc = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4c0 = 0x1d038: 00e50733 *)
Definition W_crc32_z_x4c0 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x4c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4c0)%Z) : word) = Some W_crc32_z_x4c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c0 : decode_any W_crc32_z_x4c0 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4c4 = 0x1d03c: 00072703 *)
Definition W_crc32_z_x4c4 : bv 32 := 0x00072703.
Lemma F_crc32_z_x4c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4c4)%Z) : word) = Some W_crc32_z_x4c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c4 : decode_any W_crc32_z_x4c4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4c8 = 0x1d040: 0086d69b *)
Definition W_crc32_z_x4c8 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x4c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4c8)%Z) : word) = Some W_crc32_z_x4c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4c8 : decode_any W_crc32_z_x4c8 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4cc = 0x1d044: 00d746b3 *)
Definition W_crc32_z_x4cc : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x4cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4cc)%Z) : word) = Some W_crc32_z_x4cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4cc : decode_any W_crc32_z_x4cc = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4d0 = 0x1d048: 0ff6f713 *)
Definition W_crc32_z_x4d0 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x4d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4d0)%Z) : word) = Some W_crc32_z_x4d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d0 : decode_any W_crc32_z_x4d0 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4d4 = 0x1d04c: 00271713 *)
Definition W_crc32_z_x4d4 : bv 32 := 0x00271713.
Lemma F_crc32_z_x4d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4d4)%Z) : word) = Some W_crc32_z_x4d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d4 : decode_any W_crc32_z_x4d4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4d8 = 0x1d050: 00e50733 *)
Definition W_crc32_z_x4d8 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x4d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4d8)%Z) : word) = Some W_crc32_z_x4d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4d8 : decode_any W_crc32_z_x4d8 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4dc = 0x1d054: 00072703 *)
Definition W_crc32_z_x4dc : bv 32 := 0x00072703.
Lemma F_crc32_z_x4dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4dc)%Z) : word) = Some W_crc32_z_x4dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4dc : decode_any W_crc32_z_x4dc = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4e0 = 0x1d058: 0105a803 *)
Definition W_crc32_z_x4e0 : bv 32 := 0x0105a803.
Lemma F_crc32_z_x4e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4e0)%Z) : word) = Some W_crc32_z_x4e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e0 : decode_any W_crc32_z_x4e0 = Some (Load SZ4 true 16 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4e4 = 0x1d05c: 0086d69b *)
Definition W_crc32_z_x4e4 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x4e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4e4)%Z) : word) = Some W_crc32_z_x4e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e4 : decode_any W_crc32_z_x4e4 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4e8 = 0x1d060: 00d746b3 *)
Definition W_crc32_z_x4e8 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x4e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4e8)%Z) : word) = Some W_crc32_z_x4e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4e8 : decode_any W_crc32_z_x4e8 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4ec = 0x1d064: 0ff6f713 *)
Definition W_crc32_z_x4ec : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x4ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4ec)%Z) : word) = Some W_crc32_z_x4ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4ec : decode_any W_crc32_z_x4ec = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4f0 = 0x1d068: 00271713 *)
Definition W_crc32_z_x4f0 : bv 32 := 0x00271713.
Lemma F_crc32_z_x4f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4f0)%Z) : word) = Some W_crc32_z_x4f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f0 : decode_any W_crc32_z_x4f0 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4f4 = 0x1d06c: 00e50733 *)
Definition W_crc32_z_x4f4 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x4f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4f4)%Z) : word) = Some W_crc32_z_x4f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f4 : decode_any W_crc32_z_x4f4 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4f8 = 0x1d070: 00072703 *)
Definition W_crc32_z_x4f8 : bv 32 := 0x00072703.
Lemma F_crc32_z_x4f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4f8)%Z) : word) = Some W_crc32_z_x4f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4f8 : decode_any W_crc32_z_x4f8 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x4fc = 0x1d074: 0086d69b *)
Definition W_crc32_z_x4fc : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x4fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x4fc)%Z) : word) = Some W_crc32_z_x4fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x4fc : decode_any W_crc32_z_x4fc = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x500 = 0x1d078: 00f6c6b3 *)
Definition W_crc32_z_x500 : bv 32 := 0x00f6c6b3.
Lemma F_crc32_z_x500 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x500)%Z) : word) = Some W_crc32_z_x500.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x500 : decode_any W_crc32_z_x500 = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x504 = 0x1d07c: 0106c6b3 *)
Definition W_crc32_z_x504 : bv 32 := 0x0106c6b3.
Lemma F_crc32_z_x504 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x504)%Z) : word) = Some W_crc32_z_x504.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x504 : decode_any W_crc32_z_x504 = Some (Op ALU_XOR 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x508 = 0x1d080: 00e6c6b3 *)
Definition W_crc32_z_x508 : bv 32 := 0x00e6c6b3.
Lemma F_crc32_z_x508 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x508)%Z) : word) = Some W_crc32_z_x508.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x508 : decode_any W_crc32_z_x508 = Some (Op ALU_XOR 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x50c = 0x1d084: 0ff6f713 *)
Definition W_crc32_z_x50c : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x50c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x50c)%Z) : word) = Some W_crc32_z_x50c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x50c : decode_any W_crc32_z_x50c = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x510 = 0x1d088: 00271713 *)
Definition W_crc32_z_x510 : bv 32 := 0x00271713.
Lemma F_crc32_z_x510 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x510)%Z) : word) = Some W_crc32_z_x510.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x510 : decode_any W_crc32_z_x510 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x514 = 0x1d08c: 00e50733 *)
Definition W_crc32_z_x514 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x514 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x514)%Z) : word) = Some W_crc32_z_x514.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x514 : decode_any W_crc32_z_x514 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x518 = 0x1d090: 00072703 *)
Definition W_crc32_z_x518 : bv 32 := 0x00072703.
Lemma F_crc32_z_x518 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x518)%Z) : word) = Some W_crc32_z_x518.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x518 : decode_any W_crc32_z_x518 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x51c = 0x1d094: 0086d69b *)
Definition W_crc32_z_x51c : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x51c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x51c)%Z) : word) = Some W_crc32_z_x51c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x51c : decode_any W_crc32_z_x51c = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x520 = 0x1d098: 00d746b3 *)
Definition W_crc32_z_x520 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x520 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x520)%Z) : word) = Some W_crc32_z_x520.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x520 : decode_any W_crc32_z_x520 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x524 = 0x1d09c: 0ff6f713 *)
Definition W_crc32_z_x524 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x524 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x524)%Z) : word) = Some W_crc32_z_x524.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x524 : decode_any W_crc32_z_x524 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x528 = 0x1d0a0: 00271713 *)
Definition W_crc32_z_x528 : bv 32 := 0x00271713.
Lemma F_crc32_z_x528 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x528)%Z) : word) = Some W_crc32_z_x528.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x528 : decode_any W_crc32_z_x528 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x52c = 0x1d0a4: 00e50733 *)
Definition W_crc32_z_x52c : bv 32 := 0x00e50733.
Lemma F_crc32_z_x52c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x52c)%Z) : word) = Some W_crc32_z_x52c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x52c : decode_any W_crc32_z_x52c = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x530 = 0x1d0a8: 00072703 *)
Definition W_crc32_z_x530 : bv 32 := 0x00072703.
Lemma F_crc32_z_x530 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x530)%Z) : word) = Some W_crc32_z_x530.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x530 : decode_any W_crc32_z_x530 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x534 = 0x1d0ac: 0086d69b *)
Definition W_crc32_z_x534 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x534 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x534)%Z) : word) = Some W_crc32_z_x534.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x534 : decode_any W_crc32_z_x534 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x538 = 0x1d0b0: 00d746b3 *)
Definition W_crc32_z_x538 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x538 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x538)%Z) : word) = Some W_crc32_z_x538.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x538 : decode_any W_crc32_z_x538 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x53c = 0x1d0b4: 0ff6f713 *)
Definition W_crc32_z_x53c : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x53c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x53c)%Z) : word) = Some W_crc32_z_x53c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x53c : decode_any W_crc32_z_x53c = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x540 = 0x1d0b8: 00271713 *)
Definition W_crc32_z_x540 : bv 32 := 0x00271713.
Lemma F_crc32_z_x540 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x540)%Z) : word) = Some W_crc32_z_x540.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x540 : decode_any W_crc32_z_x540 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x544 = 0x1d0bc: 00e50733 *)
Definition W_crc32_z_x544 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x544 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x544)%Z) : word) = Some W_crc32_z_x544.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x544 : decode_any W_crc32_z_x544 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x548 = 0x1d0c0: 00072703 *)
Definition W_crc32_z_x548 : bv 32 := 0x00072703.
Lemma F_crc32_z_x548 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x548)%Z) : word) = Some W_crc32_z_x548.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x548 : decode_any W_crc32_z_x548 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x54c = 0x1d0c4: fec00793 *)
Definition W_crc32_z_x54c : bv 32 := 0xfec00793.
Lemma F_crc32_z_x54c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x54c)%Z) : word) = Some W_crc32_z_x54c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x54c : decode_any W_crc32_z_x54c = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x550 = 0x1d0c8: 0086d69b *)
Definition W_crc32_z_x550 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x550 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x550)%Z) : word) = Some W_crc32_z_x550.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x550 : decode_any W_crc32_z_x550 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x554 = 0x1d0cc: 00d746b3 *)
Definition W_crc32_z_x554 : bv 32 := 0x00d746b3.
Lemma F_crc32_z_x554 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x554)%Z) : word) = Some W_crc32_z_x554.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x554 : decode_any W_crc32_z_x554 = Some (Op ALU_XOR 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x558 = 0x1d0d0: 0ff6f713 *)
Definition W_crc32_z_x558 : bv 32 := 0x0ff6f713.
Lemma F_crc32_z_x558 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x558)%Z) : word) = Some W_crc32_z_x558.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x558 : decode_any W_crc32_z_x558 = Some (OpImm ALU_AND 14 13 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x55c = 0x1d0d4: 00271713 *)
Definition W_crc32_z_x55c : bv 32 := 0x00271713.
Lemma F_crc32_z_x55c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x55c)%Z) : word) = Some W_crc32_z_x55c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x55c : decode_any W_crc32_z_x55c = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x560 = 0x1d0d8: 00e50733 *)
Definition W_crc32_z_x560 : bv 32 := 0x00e50733.
Lemma F_crc32_z_x560 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x560)%Z) : word) = Some W_crc32_z_x560.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x560 : decode_any W_crc32_z_x560 = Some (Op ALU_ADD 14 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x564 = 0x1d0dc: 00076703 *)
Definition W_crc32_z_x564 : bv 32 := 0x00076703.
Lemma F_crc32_z_x564 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x564)%Z) : word) = Some W_crc32_z_x564.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x564 : decode_any W_crc32_z_x564 = Some (Load SZ4 false 14 14 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x568 = 0x1d0e0: 00013803 *)
Definition W_crc32_z_x568 : bv 32 := 0x00013803.
Lemma F_crc32_z_x568 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x568)%Z) : word) = Some W_crc32_z_x568.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x568 : decode_any W_crc32_z_x568 = Some (Load SZ8 true 16 2 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x56c = 0x1d0e4: 02f807b3 *)
Definition W_crc32_z_x56c : bv 32 := 0x02f807b3.
Lemma F_crc32_z_x56c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x56c)%Z) : word) = Some W_crc32_z_x56c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x56c : decode_any W_crc32_z_x56c = Some (Mul M_MUL 15 16 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x570 = 0x1d0e8: 00c78633 *)
Definition W_crc32_z_x570 : bv 32 := 0x00c78633.
Lemma F_crc32_z_x570 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x570)%Z) : word) = Some W_crc32_z_x570.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x570 : decode_any W_crc32_z_x570 = Some (Op ALU_ADD 12 15 12, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x574 = 0x1d0ec: 0086d69b *)
Definition W_crc32_z_x574 : bv 32 := 0x0086d69b.
Lemma F_crc32_z_x574 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x574)%Z) : word) = Some W_crc32_z_x574.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x574 : decode_any W_crc32_z_x574 = Some (ShiftImm32 ALU_SRL 13 13 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x578 = 0x1d0f0: 00d74733 *)
Definition W_crc32_z_x578 : bv 32 := 0x00d74733.
Lemma F_crc32_z_x578 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x578)%Z) : word) = Some W_crc32_z_x578.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x578 : decode_any W_crc32_z_x578 = Some (Op ALU_XOR 14 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x57c = 0x1d0f4: 01458593 *)
Definition W_crc32_z_x57c : bv 32 := 0x01458593.
Lemma F_crc32_z_x57c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x57c)%Z) : word) = Some W_crc32_z_x57c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x57c : decode_any W_crc32_z_x57c = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x580 = 0x1d0f8: 00800693 *)
Definition W_crc32_z_x580 : bv 32 := 0x00800693.
Lemma F_crc32_z_x580 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x580)%Z) : word) = Some W_crc32_z_x580.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x580 : decode_any W_crc32_z_x580 = Some (OpImm ALU_ADD 13 0 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x584 = 0x1d0fc: 14d66e63 *)
Definition W_crc32_z_x584 : bv 32 := 0x14d66e63.
Lemma F_crc32_z_x584 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x584)%Z) : word) = Some W_crc32_z_x584.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x584 : decode_any W_crc32_z_x584 = Some (Branch BC_LTU 12 13 348, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x588 = 0x1d100: fff00693 *)
Definition W_crc32_z_x588 : bv 32 := 0xfff00693.
Lemma F_crc32_z_x588 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x588)%Z) : word) = Some W_crc32_z_x588.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x588 : decode_any W_crc32_z_x588 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x58c = 0x1d104: ffe00793 *)
Definition W_crc32_z_x58c : bv 32 := 0xffe00793.
Lemma F_crc32_z_x58c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x58c)%Z) : word) = Some W_crc32_z_x58c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x58c : decode_any W_crc32_z_x58c = Some (OpImm ALU_ADD 15 0 4094, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x590 = 0x1d108: 00700813 *)
Definition W_crc32_z_x590 : bv 32 := 0x00700813.
Lemma F_crc32_z_x590 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x590)%Z) : word) = Some W_crc32_z_x590.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x590 : decode_any W_crc32_z_x590 = Some (OpImm ALU_ADD 16 0 7, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x594 = 0x1d10c: 1ed58263 *)
Definition W_crc32_z_x594 : bv 32 := 0x1ed58263.
Lemma F_crc32_z_x594 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x594)%Z) : word) = Some W_crc32_z_x594.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x594 : decode_any W_crc32_z_x594 = Some (Branch BC_EQ 11 13 484, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x598 = 0x1d110: 00058893 *)
Definition W_crc32_z_x598 : bv 32 := 0x00058893.
Lemma F_crc32_z_x598 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x598)%Z) : word) = Some W_crc32_z_x598.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x598 : decode_any W_crc32_z_x598 = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x59c = 0x1d114: 00158593 *)
Definition W_crc32_z_x59c : bv 32 := 0x00158593.
Lemma F_crc32_z_x59c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x59c)%Z) : word) = Some W_crc32_z_x59c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x59c : decode_any W_crc32_z_x59c = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5a0 = 0x1d118: 1cd58c63 *)
Definition W_crc32_z_x5a0 : bv 32 := 0x1cd58c63.
Lemma F_crc32_z_x5a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5a0)%Z) : word) = Some W_crc32_z_x5a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a0 : decode_any W_crc32_z_x5a0 = Some (Branch BC_EQ 11 13 472, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5a4 = 0x1d11c: 00158593 *)
Definition W_crc32_z_x5a4 : bv 32 := 0x00158593.
Lemma F_crc32_z_x5a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5a4)%Z) : word) = Some W_crc32_z_x5a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a4 : decode_any W_crc32_z_x5a4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5a8 = 0x1d120: 1cd58863 *)
Definition W_crc32_z_x5a8 : bv 32 := 0x1cd58863.
Lemma F_crc32_z_x5a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5a8)%Z) : word) = Some W_crc32_z_x5a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5a8 : decode_any W_crc32_z_x5a8 = Some (Branch BC_EQ 11 13 464, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5ac = 0x1d124: 00158593 *)
Definition W_crc32_z_x5ac : bv 32 := 0x00158593.
Lemma F_crc32_z_x5ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5ac)%Z) : word) = Some W_crc32_z_x5ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5ac : decode_any W_crc32_z_x5ac = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5b0 = 0x1d128: 1cd58463 *)
Definition W_crc32_z_x5b0 : bv 32 := 0x1cd58463.
Lemma F_crc32_z_x5b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5b0)%Z) : word) = Some W_crc32_z_x5b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b0 : decode_any W_crc32_z_x5b0 = Some (Branch BC_EQ 11 13 456, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5b4 = 0x1d12c: 00158593 *)
Definition W_crc32_z_x5b4 : bv 32 := 0x00158593.
Lemma F_crc32_z_x5b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5b4)%Z) : word) = Some W_crc32_z_x5b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b4 : decode_any W_crc32_z_x5b4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5b8 = 0x1d130: 1cd58063 *)
Definition W_crc32_z_x5b8 : bv 32 := 0x1cd58063.
Lemma F_crc32_z_x5b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5b8)%Z) : word) = Some W_crc32_z_x5b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5b8 : decode_any W_crc32_z_x5b8 = Some (Branch BC_EQ 11 13 448, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5bc = 0x1d134: 00158593 *)
Definition W_crc32_z_x5bc : bv 32 := 0x00158593.
Lemma F_crc32_z_x5bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5bc)%Z) : word) = Some W_crc32_z_x5bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5bc : decode_any W_crc32_z_x5bc = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5c0 = 0x1d138: 1ad58c63 *)
Definition W_crc32_z_x5c0 : bv 32 := 0x1ad58c63.
Lemma F_crc32_z_x5c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5c0)%Z) : word) = Some W_crc32_z_x5c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c0 : decode_any W_crc32_z_x5c0 = Some (Branch BC_EQ 11 13 440, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5c4 = 0x1d13c: 1af58a63 *)
Definition W_crc32_z_x5c4 : bv 32 := 0x1af58a63.
Lemma F_crc32_z_x5c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5c4)%Z) : word) = Some W_crc32_z_x5c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c4 : decode_any W_crc32_z_x5c4 = Some (Branch BC_EQ 11 15 436, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5c8 = 0x1d140: 00258593 *)
Definition W_crc32_z_x5c8 : bv 32 := 0x00258593.
Lemma F_crc32_z_x5c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5c8)%Z) : word) = Some W_crc32_z_x5c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5c8 : decode_any W_crc32_z_x5c8 = Some (OpImm ALU_ADD 11 11 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5cc = 0x1d144: 1ad58663 *)
Definition W_crc32_z_x5cc : bv 32 := 0x1ad58663.
Lemma F_crc32_z_x5cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5cc)%Z) : word) = Some W_crc32_z_x5cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5cc : decode_any W_crc32_z_x5cc = Some (Branch BC_EQ 11 13 428, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5d0 = 0x1d148: ff95c283 *)
Definition W_crc32_z_x5d0 : bv 32 := 0xff95c283.
Lemma F_crc32_z_x5d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5d0)%Z) : word) = Some W_crc32_z_x5d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d0 : decode_any W_crc32_z_x5d0 = Some (Load SZ1 false 5 11 4089, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5d4 = 0x1d14c: ffa5c303 *)
Definition W_crc32_z_x5d4 : bv 32 := 0xffa5c303.
Lemma F_crc32_z_x5d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5d4)%Z) : word) = Some W_crc32_z_x5d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d4 : decode_any W_crc32_z_x5d4 = Some (Load SZ1 false 6 11 4090, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5d8 = 0x1d150: ffb5c383 *)
Definition W_crc32_z_x5d8 : bv 32 := 0xffb5c383.
Lemma F_crc32_z_x5d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5d8)%Z) : word) = Some W_crc32_z_x5d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5d8 : decode_any W_crc32_z_x5d8 = Some (Load SZ1 false 7 11 4091, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5dc = 0x1d154: ffc5ce03 *)
Definition W_crc32_z_x5dc : bv 32 := 0xffc5ce03.
Lemma F_crc32_z_x5dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5dc)%Z) : word) = Some W_crc32_z_x5dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5dc : decode_any W_crc32_z_x5dc = Some (Load SZ1 false 28 11 4092, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5e0 = 0x1d158: 00e2c2b3 *)
Definition W_crc32_z_x5e0 : bv 32 := 0x00e2c2b3.
Lemma F_crc32_z_x5e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5e0)%Z) : word) = Some W_crc32_z_x5e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e0 : decode_any W_crc32_z_x5e0 = Some (Op ALU_XOR 5 5 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5e4 = 0x1d15c: 0ff2f293 *)
Definition W_crc32_z_x5e4 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x5e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5e4)%Z) : word) = Some W_crc32_z_x5e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e4 : decode_any W_crc32_z_x5e4 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5e8 = 0x1d160: 00229293 *)
Definition W_crc32_z_x5e8 : bv 32 := 0x00229293.
Lemma F_crc32_z_x5e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5e8)%Z) : word) = Some W_crc32_z_x5e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5e8 : decode_any W_crc32_z_x5e8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5ec = 0x1d164: 005502b3 *)
Definition W_crc32_z_x5ec : bv 32 := 0x005502b3.
Lemma F_crc32_z_x5ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5ec)%Z) : word) = Some W_crc32_z_x5ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5ec : decode_any W_crc32_z_x5ec = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5f0 = 0x1d168: 0002e283 *)
Definition W_crc32_z_x5f0 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x5f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5f0)%Z) : word) = Some W_crc32_z_x5f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f0 : decode_any W_crc32_z_x5f0 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5f4 = 0x1d16c: 00875713 *)
Definition W_crc32_z_x5f4 : bv 32 := 0x00875713.
Lemma F_crc32_z_x5f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5f4)%Z) : word) = Some W_crc32_z_x5f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f4 : decode_any W_crc32_z_x5f4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5f8 = 0x1d170: 00574733 *)
Definition W_crc32_z_x5f8 : bv 32 := 0x00574733.
Lemma F_crc32_z_x5f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5f8)%Z) : word) = Some W_crc32_z_x5f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5f8 : decode_any W_crc32_z_x5f8 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x5fc = 0x1d174: 00e342b3 *)
Definition W_crc32_z_x5fc : bv 32 := 0x00e342b3.
Lemma F_crc32_z_x5fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x5fc)%Z) : word) = Some W_crc32_z_x5fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x5fc : decode_any W_crc32_z_x5fc = Some (Op ALU_XOR 5 6 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x600 = 0x1d178: 0ff2f293 *)
Definition W_crc32_z_x600 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x600 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x600)%Z) : word) = Some W_crc32_z_x600.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x600 : decode_any W_crc32_z_x600 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x604 = 0x1d17c: 00229293 *)
Definition W_crc32_z_x604 : bv 32 := 0x00229293.
Lemma F_crc32_z_x604 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x604)%Z) : word) = Some W_crc32_z_x604.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x604 : decode_any W_crc32_z_x604 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x608 = 0x1d180: 005502b3 *)
Definition W_crc32_z_x608 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x608 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x608)%Z) : word) = Some W_crc32_z_x608.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x608 : decode_any W_crc32_z_x608 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x60c = 0x1d184: 0002e283 *)
Definition W_crc32_z_x60c : bv 32 := 0x0002e283.
Lemma F_crc32_z_x60c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x60c)%Z) : word) = Some W_crc32_z_x60c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x60c : decode_any W_crc32_z_x60c = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x610 = 0x1d188: 00875713 *)
Definition W_crc32_z_x610 : bv 32 := 0x00875713.
Lemma F_crc32_z_x610 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x610)%Z) : word) = Some W_crc32_z_x610.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x610 : decode_any W_crc32_z_x610 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x614 = 0x1d18c: 00574733 *)
Definition W_crc32_z_x614 : bv 32 := 0x00574733.
Lemma F_crc32_z_x614 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x614)%Z) : word) = Some W_crc32_z_x614.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x614 : decode_any W_crc32_z_x614 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x618 = 0x1d190: 00e3c2b3 *)
Definition W_crc32_z_x618 : bv 32 := 0x00e3c2b3.
Lemma F_crc32_z_x618 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x618)%Z) : word) = Some W_crc32_z_x618.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x618 : decode_any W_crc32_z_x618 = Some (Op ALU_XOR 5 7 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x61c = 0x1d194: 0ff2f293 *)
Definition W_crc32_z_x61c : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x61c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x61c)%Z) : word) = Some W_crc32_z_x61c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x61c : decode_any W_crc32_z_x61c = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x620 = 0x1d198: 00229293 *)
Definition W_crc32_z_x620 : bv 32 := 0x00229293.
Lemma F_crc32_z_x620 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x620)%Z) : word) = Some W_crc32_z_x620.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x620 : decode_any W_crc32_z_x620 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x624 = 0x1d19c: 005502b3 *)
Definition W_crc32_z_x624 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x624 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x624)%Z) : word) = Some W_crc32_z_x624.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x624 : decode_any W_crc32_z_x624 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x628 = 0x1d1a0: 0002e283 *)
Definition W_crc32_z_x628 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x628 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x628)%Z) : word) = Some W_crc32_z_x628.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x628 : decode_any W_crc32_z_x628 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x62c = 0x1d1a4: 00875713 *)
Definition W_crc32_z_x62c : bv 32 := 0x00875713.
Lemma F_crc32_z_x62c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x62c)%Z) : word) = Some W_crc32_z_x62c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x62c : decode_any W_crc32_z_x62c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x630 = 0x1d1a8: 00574733 *)
Definition W_crc32_z_x630 : bv 32 := 0x00574733.
Lemma F_crc32_z_x630 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x630)%Z) : word) = Some W_crc32_z_x630.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x630 : decode_any W_crc32_z_x630 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x634 = 0x1d1ac: 00ee42b3 *)
Definition W_crc32_z_x634 : bv 32 := 0x00ee42b3.
Lemma F_crc32_z_x634 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x634)%Z) : word) = Some W_crc32_z_x634.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x634 : decode_any W_crc32_z_x634 = Some (Op ALU_XOR 5 28 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x638 = 0x1d1b0: 0ff2f293 *)
Definition W_crc32_z_x638 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x638 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x638)%Z) : word) = Some W_crc32_z_x638.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x638 : decode_any W_crc32_z_x638 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x63c = 0x1d1b4: 00229293 *)
Definition W_crc32_z_x63c : bv 32 := 0x00229293.
Lemma F_crc32_z_x63c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x63c)%Z) : word) = Some W_crc32_z_x63c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x63c : decode_any W_crc32_z_x63c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x640 = 0x1d1b8: 005502b3 *)
Definition W_crc32_z_x640 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x640 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x640)%Z) : word) = Some W_crc32_z_x640.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x640 : decode_any W_crc32_z_x640 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x644 = 0x1d1bc: 0002e283 *)
Definition W_crc32_z_x644 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x644 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x644)%Z) : word) = Some W_crc32_z_x644.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x644 : decode_any W_crc32_z_x644 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x648 = 0x1d1c0: 00875713 *)
Definition W_crc32_z_x648 : bv 32 := 0x00875713.
Lemma F_crc32_z_x648 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x648)%Z) : word) = Some W_crc32_z_x648.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x648 : decode_any W_crc32_z_x648 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x64c = 0x1d1c4: 00574733 *)
Definition W_crc32_z_x64c : bv 32 := 0x00574733.
Lemma F_crc32_z_x64c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x64c)%Z) : word) = Some W_crc32_z_x64c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x64c : decode_any W_crc32_z_x64c = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x650 = 0x1d1c8: ffd5c283 *)
Definition W_crc32_z_x650 : bv 32 := 0xffd5c283.
Lemma F_crc32_z_x650 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x650)%Z) : word) = Some W_crc32_z_x650.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x650 : decode_any W_crc32_z_x650 = Some (Load SZ1 false 5 11 4093, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x654 = 0x1d1cc: ffe5c303 *)
Definition W_crc32_z_x654 : bv 32 := 0xffe5c303.
Lemma F_crc32_z_x654 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x654)%Z) : word) = Some W_crc32_z_x654.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x654 : decode_any W_crc32_z_x654 = Some (Load SZ1 false 6 11 4094, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x658 = 0x1d1d0: fff5c383 *)
Definition W_crc32_z_x658 : bv 32 := 0xfff5c383.
Lemma F_crc32_z_x658 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x658)%Z) : word) = Some W_crc32_z_x658.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x658 : decode_any W_crc32_z_x658 = Some (Load SZ1 false 7 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x65c = 0x1d1d4: 0005ce03 *)
Definition W_crc32_z_x65c : bv 32 := 0x0005ce03.
Lemma F_crc32_z_x65c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x65c)%Z) : word) = Some W_crc32_z_x65c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x65c : decode_any W_crc32_z_x65c = Some (Load SZ1 false 28 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x660 = 0x1d1d8: 00e2c2b3 *)
Definition W_crc32_z_x660 : bv 32 := 0x00e2c2b3.
Lemma F_crc32_z_x660 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x660)%Z) : word) = Some W_crc32_z_x660.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x660 : decode_any W_crc32_z_x660 = Some (Op ALU_XOR 5 5 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x664 = 0x1d1dc: 0ff2f293 *)
Definition W_crc32_z_x664 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x664 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x664)%Z) : word) = Some W_crc32_z_x664.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x664 : decode_any W_crc32_z_x664 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x668 = 0x1d1e0: 00229293 *)
Definition W_crc32_z_x668 : bv 32 := 0x00229293.
Lemma F_crc32_z_x668 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x668)%Z) : word) = Some W_crc32_z_x668.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x668 : decode_any W_crc32_z_x668 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x66c = 0x1d1e4: 005502b3 *)
Definition W_crc32_z_x66c : bv 32 := 0x005502b3.
Lemma F_crc32_z_x66c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x66c)%Z) : word) = Some W_crc32_z_x66c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x66c : decode_any W_crc32_z_x66c = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x670 = 0x1d1e8: 0002e283 *)
Definition W_crc32_z_x670 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x670 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x670)%Z) : word) = Some W_crc32_z_x670.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x670 : decode_any W_crc32_z_x670 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x674 = 0x1d1ec: 00875713 *)
Definition W_crc32_z_x674 : bv 32 := 0x00875713.
Lemma F_crc32_z_x674 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x674)%Z) : word) = Some W_crc32_z_x674.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x674 : decode_any W_crc32_z_x674 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x678 = 0x1d1f0: 00574733 *)
Definition W_crc32_z_x678 : bv 32 := 0x00574733.
Lemma F_crc32_z_x678 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x678)%Z) : word) = Some W_crc32_z_x678.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x678 : decode_any W_crc32_z_x678 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x67c = 0x1d1f4: 00e342b3 *)
Definition W_crc32_z_x67c : bv 32 := 0x00e342b3.
Lemma F_crc32_z_x67c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x67c)%Z) : word) = Some W_crc32_z_x67c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x67c : decode_any W_crc32_z_x67c = Some (Op ALU_XOR 5 6 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x680 = 0x1d1f8: 0ff2f293 *)
Definition W_crc32_z_x680 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x680 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x680)%Z) : word) = Some W_crc32_z_x680.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x680 : decode_any W_crc32_z_x680 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x684 = 0x1d1fc: 00229293 *)
Definition W_crc32_z_x684 : bv 32 := 0x00229293.
Lemma F_crc32_z_x684 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x684)%Z) : word) = Some W_crc32_z_x684.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x684 : decode_any W_crc32_z_x684 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x688 = 0x1d200: 005502b3 *)
Definition W_crc32_z_x688 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x688 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x688)%Z) : word) = Some W_crc32_z_x688.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x688 : decode_any W_crc32_z_x688 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x68c = 0x1d204: 0002e283 *)
Definition W_crc32_z_x68c : bv 32 := 0x0002e283.
Lemma F_crc32_z_x68c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x68c)%Z) : word) = Some W_crc32_z_x68c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x68c : decode_any W_crc32_z_x68c = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x690 = 0x1d208: 00875713 *)
Definition W_crc32_z_x690 : bv 32 := 0x00875713.
Lemma F_crc32_z_x690 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x690)%Z) : word) = Some W_crc32_z_x690.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x690 : decode_any W_crc32_z_x690 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x694 = 0x1d20c: 00574733 *)
Definition W_crc32_z_x694 : bv 32 := 0x00574733.
Lemma F_crc32_z_x694 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x694)%Z) : word) = Some W_crc32_z_x694.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x694 : decode_any W_crc32_z_x694 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x698 = 0x1d210: 00e3c2b3 *)
Definition W_crc32_z_x698 : bv 32 := 0x00e3c2b3.
Lemma F_crc32_z_x698 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x698)%Z) : word) = Some W_crc32_z_x698.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x698 : decode_any W_crc32_z_x698 = Some (Op ALU_XOR 5 7 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x69c = 0x1d214: 0ff2f293 *)
Definition W_crc32_z_x69c : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x69c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x69c)%Z) : word) = Some W_crc32_z_x69c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x69c : decode_any W_crc32_z_x69c = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6a0 = 0x1d218: 00229293 *)
Definition W_crc32_z_x6a0 : bv 32 := 0x00229293.
Lemma F_crc32_z_x6a0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6a0)%Z) : word) = Some W_crc32_z_x6a0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a0 : decode_any W_crc32_z_x6a0 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6a4 = 0x1d21c: 005502b3 *)
Definition W_crc32_z_x6a4 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x6a4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6a4)%Z) : word) = Some W_crc32_z_x6a4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a4 : decode_any W_crc32_z_x6a4 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6a8 = 0x1d220: 0002e283 *)
Definition W_crc32_z_x6a8 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x6a8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6a8)%Z) : word) = Some W_crc32_z_x6a8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6a8 : decode_any W_crc32_z_x6a8 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6ac = 0x1d224: 00875713 *)
Definition W_crc32_z_x6ac : bv 32 := 0x00875713.
Lemma F_crc32_z_x6ac : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6ac)%Z) : word) = Some W_crc32_z_x6ac.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6ac : decode_any W_crc32_z_x6ac = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6b0 = 0x1d228: 00574733 *)
Definition W_crc32_z_x6b0 : bv 32 := 0x00574733.
Lemma F_crc32_z_x6b0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6b0)%Z) : word) = Some W_crc32_z_x6b0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b0 : decode_any W_crc32_z_x6b0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6b4 = 0x1d22c: 00ee42b3 *)
Definition W_crc32_z_x6b4 : bv 32 := 0x00ee42b3.
Lemma F_crc32_z_x6b4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6b4)%Z) : word) = Some W_crc32_z_x6b4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b4 : decode_any W_crc32_z_x6b4 = Some (Op ALU_XOR 5 28 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6b8 = 0x1d230: 0ff2f293 *)
Definition W_crc32_z_x6b8 : bv 32 := 0x0ff2f293.
Lemma F_crc32_z_x6b8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6b8)%Z) : word) = Some W_crc32_z_x6b8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6b8 : decode_any W_crc32_z_x6b8 = Some (OpImm ALU_AND 5 5 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6bc = 0x1d234: 00229293 *)
Definition W_crc32_z_x6bc : bv 32 := 0x00229293.
Lemma F_crc32_z_x6bc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6bc)%Z) : word) = Some W_crc32_z_x6bc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6bc : decode_any W_crc32_z_x6bc = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6c0 = 0x1d238: 005502b3 *)
Definition W_crc32_z_x6c0 : bv 32 := 0x005502b3.
Lemma F_crc32_z_x6c0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6c0)%Z) : word) = Some W_crc32_z_x6c0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c0 : decode_any W_crc32_z_x6c0 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6c4 = 0x1d23c: 0002e283 *)
Definition W_crc32_z_x6c4 : bv 32 := 0x0002e283.
Lemma F_crc32_z_x6c4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6c4)%Z) : word) = Some W_crc32_z_x6c4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c4 : decode_any W_crc32_z_x6c4 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6c8 = 0x1d240: ff860613 *)
Definition W_crc32_z_x6c8 : bv 32 := 0xff860613.
Lemma F_crc32_z_x6c8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6c8)%Z) : word) = Some W_crc32_z_x6c8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6c8 : decode_any W_crc32_z_x6c8 = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6cc = 0x1d244: 00875713 *)
Definition W_crc32_z_x6cc : bv 32 := 0x00875713.
Lemma F_crc32_z_x6cc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6cc)%Z) : word) = Some W_crc32_z_x6cc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6cc : decode_any W_crc32_z_x6cc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6d0 = 0x1d248: 00574733 *)
Definition W_crc32_z_x6d0 : bv 32 := 0x00574733.
Lemma F_crc32_z_x6d0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6d0)%Z) : word) = Some W_crc32_z_x6d0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d0 : decode_any W_crc32_z_x6d0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6d4 = 0x1d24c: 00158593 *)
Definition W_crc32_z_x6d4 : bv 32 := 0x00158593.
Lemma F_crc32_z_x6d4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6d4)%Z) : word) = Some W_crc32_z_x6d4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d4 : decode_any W_crc32_z_x6d4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6d8 = 0x1d250: eac86ee3 *)
Definition W_crc32_z_x6d8 : bv 32 := 0xeac86ee3.
Lemma F_crc32_z_x6d8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6d8)%Z) : word) = Some W_crc32_z_x6d8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6d8 : decode_any W_crc32_z_x6d8 = Some (Branch BC_LTU 16 12 7868, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6dc = 0x1d254: 00888593 *)
Definition W_crc32_z_x6dc : bv 32 := 0x00888593.
Lemma F_crc32_z_x6dc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6dc)%Z) : word) = Some W_crc32_z_x6dc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6dc : decode_any W_crc32_z_x6dc = Some (OpImm ALU_ADD 11 17 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6e0 = 0x1d258: 04060863 *)
Definition W_crc32_z_x6e0 : bv 32 := 0x04060863.
Lemma F_crc32_z_x6e0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6e0)%Z) : word) = Some W_crc32_z_x6e0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e0 : decode_any W_crc32_z_x6e0 = Some (Branch BC_EQ 12 0 80, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6e4 = 0x1d25c: fff5c693 *)
Definition W_crc32_z_x6e4 : bv 32 := 0xfff5c693.
Lemma F_crc32_z_x6e4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6e4)%Z) : word) = Some W_crc32_z_x6e4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e4 : decode_any W_crc32_z_x6e4 = Some (OpImm ALU_XOR 13 11 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6e8 = 0x1d260: fff60613 *)
Definition W_crc32_z_x6e8 : bv 32 := 0xfff60613.
Lemma F_crc32_z_x6e8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6e8)%Z) : word) = Some W_crc32_z_x6e8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6e8 : decode_any W_crc32_z_x6e8 = Some (OpImm ALU_ADD 12 12 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6ec = 0x1d264: 00c6e463 *)
Definition W_crc32_z_x6ec : bv 32 := 0x00c6e463.
Lemma F_crc32_z_x6ec : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6ec)%Z) : word) = Some W_crc32_z_x6ec.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6ec : decode_any W_crc32_z_x6ec = Some (Branch BC_LTU 13 12 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6f0 = 0x1d268: 00060693 *)
Definition W_crc32_z_x6f0 : bv 32 := 0x00060693.
Lemma F_crc32_z_x6f0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6f0)%Z) : word) = Some W_crc32_z_x6f0.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f0 : decode_any W_crc32_z_x6f0 = Some (OpImm ALU_ADD 13 12 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6f4 = 0x1d26c: 00b68633 *)
Definition W_crc32_z_x6f4 : bv 32 := 0x00b68633.
Lemma F_crc32_z_x6f4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6f4)%Z) : word) = Some W_crc32_z_x6f4.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f4 : decode_any W_crc32_z_x6f4 = Some (Op ALU_ADD 12 13 11, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6f8 = 0x1d270: 00160613 *)
Definition W_crc32_z_x6f8 : bv 32 := 0x00160613.
Lemma F_crc32_z_x6f8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6f8)%Z) : word) = Some W_crc32_z_x6f8.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6f8 : decode_any W_crc32_z_x6f8 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x6fc = 0x1d274: fff00693 *)
Definition W_crc32_z_x6fc : bv 32 := 0xfff00693.
Lemma F_crc32_z_x6fc : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x6fc)%Z) : word) = Some W_crc32_z_x6fc.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x6fc : decode_any W_crc32_z_x6fc = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x700 = 0x1d278: 06d58c63 *)
Definition W_crc32_z_x700 : bv 32 := 0x06d58c63.
Lemma F_crc32_z_x700 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x700)%Z) : word) = Some W_crc32_z_x700.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x700 : decode_any W_crc32_z_x700 = Some (Branch BC_EQ 11 13 120, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x704 = 0x1d27c: 0005c783 *)
Definition W_crc32_z_x704 : bv 32 := 0x0005c783.
Lemma F_crc32_z_x704 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x704)%Z) : word) = Some W_crc32_z_x704.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x704 : decode_any W_crc32_z_x704 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x708 = 0x1d280: 00e7c7b3 *)
Definition W_crc32_z_x708 : bv 32 := 0x00e7c7b3.
Lemma F_crc32_z_x708 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x708)%Z) : word) = Some W_crc32_z_x708.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x708 : decode_any W_crc32_z_x708 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x70c = 0x1d284: 0ff7f793 *)
Definition W_crc32_z_x70c : bv 32 := 0x0ff7f793.
Lemma F_crc32_z_x70c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x70c)%Z) : word) = Some W_crc32_z_x70c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x70c : decode_any W_crc32_z_x70c = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x710 = 0x1d288: 00279793 *)
Definition W_crc32_z_x710 : bv 32 := 0x00279793.
Lemma F_crc32_z_x710 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x710)%Z) : word) = Some W_crc32_z_x710.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x710 : decode_any W_crc32_z_x710 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x714 = 0x1d28c: 00f507b3 *)
Definition W_crc32_z_x714 : bv 32 := 0x00f507b3.
Lemma F_crc32_z_x714 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x714)%Z) : word) = Some W_crc32_z_x714.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x714 : decode_any W_crc32_z_x714 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x718 = 0x1d290: 0007e783 *)
Definition W_crc32_z_x718 : bv 32 := 0x0007e783.
Lemma F_crc32_z_x718 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x718)%Z) : word) = Some W_crc32_z_x718.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x718 : decode_any W_crc32_z_x718 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x71c = 0x1d294: 00158813 *)
Definition W_crc32_z_x71c : bv 32 := 0x00158813.
Lemma F_crc32_z_x71c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x71c)%Z) : word) = Some W_crc32_z_x71c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x71c : decode_any W_crc32_z_x71c = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x720 = 0x1d298: 00875713 *)
Definition W_crc32_z_x720 : bv 32 := 0x00875713.
Lemma F_crc32_z_x720 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x720)%Z) : word) = Some W_crc32_z_x720.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x720 : decode_any W_crc32_z_x720 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x724 = 0x1d29c: 00f74733 *)
Definition W_crc32_z_x724 : bv 32 := 0x00f74733.
Lemma F_crc32_z_x724 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x724)%Z) : word) = Some W_crc32_z_x724.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x724 : decode_any W_crc32_z_x724 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x728 = 0x1d2a0: 00080593 *)
Definition W_crc32_z_x728 : bv 32 := 0x00080593.
Lemma F_crc32_z_x728 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x728)%Z) : word) = Some W_crc32_z_x728.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x728 : decode_any W_crc32_z_x728 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x72c = 0x1d2a4: fcc81ae3 *)
Definition W_crc32_z_x72c : bv 32 := 0xfcc81ae3.
Lemma F_crc32_z_x72c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x72c)%Z) : word) = Some W_crc32_z_x72c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x72c : decode_any W_crc32_z_x72c = Some (Branch BC_NE 16 12 8148, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x730 = 0x1d2a8: fff00513 *)
Definition W_crc32_z_x730 : bv 32 := 0xfff00513.
Lemma F_crc32_z_x730 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x730)%Z) : word) = Some W_crc32_z_x730.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x730 : decode_any W_crc32_z_x730 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x734 = 0x1d2ac: 02055513 *)
Definition W_crc32_z_x734 : bv 32 := 0x02055513.
Lemma F_crc32_z_x734 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x734)%Z) : word) = Some W_crc32_z_x734.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x734 : decode_any W_crc32_z_x734 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x738 = 0x1d2b0: 00a74533 *)
Definition W_crc32_z_x738 : bv 32 := 0x00a74533.
Lemma F_crc32_z_x738 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x738)%Z) : word) = Some W_crc32_z_x738.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x738 : decode_any W_crc32_z_x738 = Some (Op ALU_XOR 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x73c = 0x1d2b4: 06813083 *)
Definition W_crc32_z_x73c : bv 32 := 0x06813083.
Lemma F_crc32_z_x73c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x73c)%Z) : word) = Some W_crc32_z_x73c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x73c : decode_any W_crc32_z_x73c = Some (Load SZ8 true 1 2 104, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x740 = 0x1d2b8: 06013403 *)
Definition W_crc32_z_x740 : bv 32 := 0x06013403.
Lemma F_crc32_z_x740 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x740)%Z) : word) = Some W_crc32_z_x740.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x740 : decode_any W_crc32_z_x740 = Some (Load SZ8 true 8 2 96, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x744 = 0x1d2bc: 05813483 *)
Definition W_crc32_z_x744 : bv 32 := 0x05813483.
Lemma F_crc32_z_x744 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x744)%Z) : word) = Some W_crc32_z_x744.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x744 : decode_any W_crc32_z_x744 = Some (Load SZ8 true 9 2 88, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x748 = 0x1d2c0: 05013903 *)
Definition W_crc32_z_x748 : bv 32 := 0x05013903.
Lemma F_crc32_z_x748 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x748)%Z) : word) = Some W_crc32_z_x748.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x748 : decode_any W_crc32_z_x748 = Some (Load SZ8 true 18 2 80, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x74c = 0x1d2c4: 04813983 *)
Definition W_crc32_z_x74c : bv 32 := 0x04813983.
Lemma F_crc32_z_x74c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x74c)%Z) : word) = Some W_crc32_z_x74c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x74c : decode_any W_crc32_z_x74c = Some (Load SZ8 true 19 2 72, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x750 = 0x1d2c8: 04013a03 *)
Definition W_crc32_z_x750 : bv 32 := 0x04013a03.
Lemma F_crc32_z_x750 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x750)%Z) : word) = Some W_crc32_z_x750.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x750 : decode_any W_crc32_z_x750 = Some (Load SZ8 true 20 2 64, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x754 = 0x1d2cc: 03813a83 *)
Definition W_crc32_z_x754 : bv 32 := 0x03813a83.
Lemma F_crc32_z_x754 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x754)%Z) : word) = Some W_crc32_z_x754.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x754 : decode_any W_crc32_z_x754 = Some (Load SZ8 true 21 2 56, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x758 = 0x1d2d0: 03013b03 *)
Definition W_crc32_z_x758 : bv 32 := 0x03013b03.
Lemma F_crc32_z_x758 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x758)%Z) : word) = Some W_crc32_z_x758.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x758 : decode_any W_crc32_z_x758 = Some (Load SZ8 true 22 2 48, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x75c = 0x1d2d4: 02813b83 *)
Definition W_crc32_z_x75c : bv 32 := 0x02813b83.
Lemma F_crc32_z_x75c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x75c)%Z) : word) = Some W_crc32_z_x75c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x75c : decode_any W_crc32_z_x75c = Some (Load SZ8 true 23 2 40, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x760 = 0x1d2d8: 02013c03 *)
Definition W_crc32_z_x760 : bv 32 := 0x02013c03.
Lemma F_crc32_z_x760 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x760)%Z) : word) = Some W_crc32_z_x760.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x760 : decode_any W_crc32_z_x760 = Some (Load SZ8 true 24 2 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x764 = 0x1d2dc: 01813c83 *)
Definition W_crc32_z_x764 : bv 32 := 0x01813c83.
Lemma F_crc32_z_x764 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x764)%Z) : word) = Some W_crc32_z_x764.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x764 : decode_any W_crc32_z_x764 = Some (Load SZ8 true 25 2 24, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x768 = 0x1d2e0: 01013d03 *)
Definition W_crc32_z_x768 : bv 32 := 0x01013d03.
Lemma F_crc32_z_x768 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x768)%Z) : word) = Some W_crc32_z_x768.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x768 : decode_any W_crc32_z_x768 = Some (Load SZ8 true 26 2 16, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x76c = 0x1d2e4: 00813d83 *)
Definition W_crc32_z_x76c : bv 32 := 0x00813d83.
Lemma F_crc32_z_x76c : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x76c)%Z) : word) = Some W_crc32_z_x76c.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x76c : decode_any W_crc32_z_x76c = Some (Load SZ8 true 27 2 8, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x770 = 0x1d2e8: 07010113 *)
Definition W_crc32_z_x770 : bv 32 := 0x07010113.
Lemma F_crc32_z_x770 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x770)%Z) : word) = Some W_crc32_z_x770.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x770 : decode_any W_crc32_z_x770 = Some (OpImm ALU_ADD 2 2 112, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x774 = 0x1d2ec: 00008067 *)
Definition W_crc32_z_x774 : bv 32 := 0x00008067.
Lemma F_crc32_z_x774 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x774)%Z) : word) = Some W_crc32_z_x774.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x774 : decode_any W_crc32_z_x774 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32_z + 0x778 = 0x1d2f0: c0001073 *)
Definition W_crc32_z_x778 : bv 32 := 0xc0001073.
Lemma F_crc32_z_x778 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32_z + 0x778)%Z) : word) = Some W_crc32_z_x778.
Proof. vm_refl. Qed.
Lemma D_crc32_z_x778 : decode_any W_crc32_z_x778 = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32 + 0x0 = 0x1d2f4: 02061613 *)
Definition W_crc32_x0 : bv 32 := 0x02061613.
Lemma F_crc32_x0 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr Symbols.Ubsan.s_crc32) : word) = Some W_crc32_x0.
Proof. vm_refl. Qed.
Lemma D_crc32_x0 : decode_any W_crc32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32 + 0x4 = 0x1d2f8: 02065613 *)
Definition W_crc32_x4 : bv 32 := 0x02065613.
Lemma F_crc32_x4 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32 + 0x4)%Z) : word) = Some W_crc32_x4.
Proof. vm_refl. Qed.
Lemma D_crc32_x4 : decode_any W_crc32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_crc32 + 0x8 = 0x1d2fc: 87dff06f *)
Definition W_crc32_x8 : bv 32 := 0x87dff06f.
Lemma F_crc32_x8 : fetch_word Tgt_minigzip_fuzzer_ubsan.M.loaded_segments ((symaddr (Symbols.Ubsan.s_crc32 + 0x8)%Z) : word) = Some W_crc32_x8.
Proof. vm_refl. Qed.
Lemma D_crc32_x8 : decode_any W_crc32_x8 = Some (Jal 0 2095228, 4%Z).
Proof. vm_refl. Qed.
