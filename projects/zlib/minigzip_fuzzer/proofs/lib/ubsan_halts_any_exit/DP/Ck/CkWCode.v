(*          moved to the 0003 r2 build by                        (412 facts, 412 pcs moved, 2 words changed and re-decoded). *)
(* wordcache_fix: moved to the new link (             ): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (zl14-85kb): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (0004-plain): fact pcs by the MAP, words re-read from the new ELF *)
(*         minigzip S1: moved onto    's 0003 candidate by                        (412 facts, 4 words changed and re-decoded; names are gzio's address labels). *)
(*         2026-11-02 (HNE-2 plain P2): moved to gzio's plain image by                           (crc32 only). *)
(* mmap-port CkWCode (CK_P): checksum_fuzzer's S0Fuzz_code moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_1d994 : bv 32 := 0x2a058463.
Lemma F_1d994 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr Symbols.Plain.s_crc32_z) : word) = Some W_1d994.
Proof. vm_refl. Qed.
Lemma D_1d994 : decode_any W_1d994 = Some (Branch BC_EQ 11 0 680, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d998 : bv 32 := 0xfb010113.
Lemma F_1d998 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4)%Z) : word) = Some W_1d998.
Proof. vm_refl. Qed.
Lemma D_1d998 : decode_any W_1d998 = Some (OpImm ALU_ADD 2 2 4016, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d99c : bv 32 := 0x04813423.
Lemma F_1d99c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x8)%Z) : word) = Some W_1d99c.
Proof. vm_refl. Qed.
Lemma D_1d99c : decode_any W_1d99c = Some (Store SZ8 2 8 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a0 : bv 32 := 0x04913023.
Lemma F_1d9a0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc)%Z) : word) = Some W_1d9a0.
Proof. vm_refl. Qed.
Lemma D_1d9a0 : decode_any W_1d9a0 = Some (Store SZ8 2 9 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a4 : bv 32 := 0x03213c23.
Lemma F_1d9a4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x10)%Z) : word) = Some W_1d9a4.
Proof. vm_refl. Qed.
Lemma D_1d9a4 : decode_any W_1d9a4 = Some (Store SZ8 2 18 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a8 : bv 32 := 0x03313823.
Lemma F_1d9a8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x14)%Z) : word) = Some W_1d9a8.
Proof. vm_refl. Qed.
Lemma D_1d9a8 : decode_any W_1d9a8 = Some (Store SZ8 2 19 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9ac : bv 32 := 0x03413423.
Lemma F_1d9ac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x18)%Z) : word) = Some W_1d9ac.
Proof. vm_refl. Qed.
Lemma D_1d9ac : decode_any W_1d9ac = Some (Store SZ8 2 20 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b0 : bv 32 := 0x03513023.
Lemma F_1d9b0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c)%Z) : word) = Some W_1d9b0.
Proof. vm_refl. Qed.
Lemma D_1d9b0 : decode_any W_1d9b0 = Some (Store SZ8 2 21 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b4 : bv 32 := 0x01613c23.
Lemma F_1d9b4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x20)%Z) : word) = Some W_1d9b4.
Proof. vm_refl. Qed.
Lemma D_1d9b4 : decode_any W_1d9b4 = Some (Store SZ8 2 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b8 : bv 32 := 0x01713823.
Lemma F_1d9b8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x24)%Z) : word) = Some W_1d9b8.
Proof. vm_refl. Qed.
Lemma D_1d9b8 : decode_any W_1d9b8 = Some (Store SZ8 2 23 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9bc : bv 32 := 0x01813423.
Lemma F_1d9bc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x28)%Z) : word) = Some W_1d9bc.
Proof. vm_refl. Qed.
Lemma D_1d9bc : decode_any W_1d9bc = Some (Store SZ8 2 24 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c0 : bv 32 := 0xfff54513.
Lemma F_1d9c0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c)%Z) : word) = Some W_1d9c0.
Proof. vm_refl. Qed.
Lemma D_1d9c0 : decode_any W_1d9c0 = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c4 : bv 32 := 0x01700693.
Lemma F_1d9c4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x30)%Z) : word) = Some W_1d9c4.
Proof. vm_refl. Qed.
Lemma D_1d9c4 : decode_any W_1d9c4 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c8 : bv 32 := 0xffff5797.
Lemma F_1d9c8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x34)%Z) : word) = Some W_1d9c8.
Proof. vm_refl. Qed.
Lemma D_1d9c8 : decode_any W_1d9c8 = Some (Auipc 15 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9cc : bv 32 := 0x02051513.
Lemma F_1d9cc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x38)%Z) : word) = Some W_1d9cc.
Proof. vm_refl. Qed.
Lemma D_1d9cc : decode_any W_1d9cc = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d0 : bv 32 := 0x02055713.
Lemma F_1d9d0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c)%Z) : word) = Some W_1d9d0.
Proof. vm_refl. Qed.
Lemma D_1d9d0 : decode_any W_1d9d0 = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d4 : bv 32 := 0xc8c78513.
Lemma F_1d9d4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x40)%Z) : word) = Some W_1d9d4.
Proof. vm_refl. Qed.
Lemma D_1d9d4 : decode_any W_1d9d4 = Some (OpImm ALU_ADD 10 15 3212, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d8 : bv 32 := 0x48d66e63.
Lemma F_1d9d8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x44)%Z) : word) = Some W_1d9d8.
Proof. vm_refl. Qed.
Lemma D_1d9d8 : decode_any W_1d9d8 = Some (Branch BC_LTU 12 13 1180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9dc : bv 32 := 0x0035f693.
Lemma F_1d9dc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x48)%Z) : word) = Some W_1d9dc.
Proof. vm_refl. Qed.
Lemma D_1d9dc : decode_any W_1d9dc = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e0 : bv 32 := 0x04068463.
Lemma F_1d9e0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c)%Z) : word) = Some W_1d9e0.
Proof. vm_refl. Qed.
Lemma D_1d9e0 : decode_any W_1d9e0 = Some (Branch BC_EQ 13 0 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e4 : bv 32 := 0x00158693.
Lemma F_1d9e4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x50)%Z) : word) = Some W_1d9e4.
Proof. vm_refl. Qed.
Lemma D_1d9e4 : decode_any W_1d9e4 = Some (OpImm ALU_ADD 13 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e8 : bv 32 := 0x00100793.
Lemma F_1d9e8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x54)%Z) : word) = Some W_1d9e8.
Proof. vm_refl. Qed.
Lemma D_1d9e8 : decode_any W_1d9e8 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9ec : bv 32 := 0x0005c803.
Lemma F_1d9ec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x58)%Z) : word) = Some W_1d9ec.
Proof. vm_refl. Qed.
Lemma D_1d9ec : decode_any W_1d9ec = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f0 : bv 32 := 0x00060893.
Lemma F_1d9f0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c)%Z) : word) = Some W_1d9f0.
Proof. vm_refl. Qed.
Lemma D_1d9f0 : decode_any W_1d9f0 = Some (OpImm ALU_ADD 17 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f4 : bv 32 := 0x00e84633.
Lemma F_1d9f4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x60)%Z) : word) = Some W_1d9f4.
Proof. vm_refl. Qed.
Lemma D_1d9f4 : decode_any W_1d9f4 = Some (Op ALU_XOR 12 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f8 : bv 32 := 0x0ff67613.
Lemma F_1d9f8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x64)%Z) : word) = Some W_1d9f8.
Proof. vm_refl. Qed.
Lemma D_1d9f8 : decode_any W_1d9f8 = Some (OpImm ALU_AND 12 12 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9fc : bv 32 := 0x00261613.
Lemma F_1d9fc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x68)%Z) : word) = Some W_1d9fc.
Proof. vm_refl. Qed.
Lemma D_1d9fc : decode_any W_1d9fc = Some (ShiftImm ALU_SLL 12 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da00 : bv 32 := 0x00c50633.
Lemma F_1da00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x6c)%Z) : word) = Some W_1da00.
Proof. vm_refl. Qed.
Lemma D_1da00 : decode_any W_1da00 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da04 : bv 32 := 0x00066803.
Lemma F_1da04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x70)%Z) : word) = Some W_1da04.
Proof. vm_refl. Qed.
Lemma D_1da04 : decode_any W_1da04 = Some (Load SZ4 false 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da08 : bv 32 := 0xfff88613.
Lemma F_1da08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x74)%Z) : word) = Some W_1da08.
Proof. vm_refl. Qed.
Lemma D_1da08 : decode_any W_1da08 = Some (OpImm ALU_ADD 12 17 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da0c : bv 32 := 0x00875713.
Lemma F_1da0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x78)%Z) : word) = Some W_1da0c.
Proof. vm_refl. Qed.
Lemma D_1da0c : decode_any W_1da0c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da10 : bv 32 := 0x00158593.
Lemma F_1da10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x7c)%Z) : word) = Some W_1da10.
Proof. vm_refl. Qed.
Lemma D_1da10 : decode_any W_1da10 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da14 : bv 32 := 0x01074733.
Lemma F_1da14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x80)%Z) : word) = Some W_1da14.
Proof. vm_refl. Qed.
Lemma D_1da14 : decode_any W_1da14 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da18 : bv 32 := 0x00f88863.
Lemma F_1da18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x84)%Z) : word) = Some W_1da18.
Proof. vm_refl. Qed.
Lemma D_1da18 : decode_any W_1da18 = Some (Branch BC_EQ 17 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da1c : bv 32 := 0x0036f813.
Lemma F_1da1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x88)%Z) : word) = Some W_1da1c.
Proof. vm_refl. Qed.
Lemma D_1da1c : decode_any W_1da1c = Some (OpImm ALU_AND 16 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da20 : bv 32 := 0x00168693.
Lemma F_1da20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x8c)%Z) : word) = Some W_1da20.
Proof. vm_refl. Qed.
Lemma D_1da20 : decode_any W_1da20 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da24 : bv 32 := 0xfc0814e3.
Lemma F_1da24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x90)%Z) : word) = Some W_1da24.
Proof. vm_refl. Qed.
Lemma D_1da24 : decode_any W_1da24 = Some (Branch BC_NE 16 0 8136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da28 : bv 32 := 0xccccd6b7.
Lemma F_1da28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) = Some W_1da28.
Proof. vm_refl. Qed.
Lemma D_1da28 : decode_any W_1da28 = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da2c : bv 32 := 0xfec00793.
Lemma F_1da2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x98)%Z) : word) = Some W_1da2c.
Proof. vm_refl. Qed.
Lemma D_1da2c : decode_any W_1da2c = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da30 : bv 32 := 0xccd6869b.
Lemma F_1da30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x9c)%Z) : word) = Some W_1da30.
Proof. vm_refl. Qed.
Lemma D_1da30 : decode_any W_1da30 = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da34 : bv 32 := 0x02069813.
Lemma F_1da34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa0)%Z) : word) = Some W_1da34.
Proof. vm_refl. Qed.
Lemma D_1da34 : decode_any W_1da34 = Some (ShiftImm ALU_SLL 16 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da38 : bv 32 := 0x010686b3.
Lemma F_1da38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa4)%Z) : word) = Some W_1da38.
Proof. vm_refl. Qed.
Lemma D_1da38 : decode_any W_1da38 = Some (Op ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da3c : bv 32 := 0x02d636b3.
Lemma F_1da3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa8)%Z) : word) = Some W_1da3c.
Proof. vm_refl. Qed.
Lemma D_1da3c : decode_any W_1da3c = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da40 : bv 32 := 0x0046d313.
Lemma F_1da40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xac)%Z) : word) = Some W_1da40.
Proof. vm_refl. Qed.
Lemma D_1da40 : decode_any W_1da40 = Some (ShiftImm ALU_SRL 6 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da44 : bv 32 := 0x00100813.
Lemma F_1da44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb0)%Z) : word) = Some W_1da44.
Proof. vm_refl. Qed.
Lemma D_1da44 : decode_any W_1da44 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da48 : bv 32 := 0x02f306b3.
Lemma F_1da48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb4)%Z) : word) = Some W_1da48.
Proof. vm_refl. Qed.
Lemma D_1da48 : decode_any W_1da48 = Some (Mul M_MUL 13 6 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da4c : bv 32 := 0x1f030c63.
Lemma F_1da4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb8)%Z) : word) = Some W_1da4c.
Proof. vm_refl. Qed.
Lemma D_1da4c : decode_any W_1da4c = Some (Branch BC_EQ 6 16 504, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da50 : bv 32 := 0x00000793.
Lemma F_1da50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xbc)%Z) : word) = Some W_1da50.
Proof. vm_refl. Qed.
Lemma D_1da50 : decode_any W_1da50 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da54 : bv 32 := 0x00000813.
Lemma F_1da54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc0)%Z) : word) = Some W_1da54.
Proof. vm_refl. Qed.
Lemma D_1da54 : decode_any W_1da54 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da58 : bv 32 := 0x00000293.
Lemma F_1da58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc4)%Z) : word) = Some W_1da58.
Proof. vm_refl. Qed.
Lemma D_1da58 : decode_any W_1da58 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da5c : bv 32 := 0x00000893.
Lemma F_1da5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc8)%Z) : word) = Some W_1da5c.
Proof. vm_refl. Qed.
Lemma D_1da5c : decode_any W_1da5c = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da60 : bv 32 := 0x01400393.
Lemma F_1da60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xcc)%Z) : word) = Some W_1da60.
Proof. vm_refl. Qed.
Lemma D_1da60 : decode_any W_1da60 = Some (OpImm ALU_ADD 7 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da64 : bv 32 := 0xffff5e17.
Lemma F_1da64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd0)%Z) : word) = Some W_1da64.
Proof. vm_refl. Qed.
Lemma D_1da64 : decode_any W_1da64 = Some (Auipc 28 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da68 : bv 32 := 0x02730333.
Lemma F_1da68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd4)%Z) : word) = Some W_1da68.
Proof. vm_refl. Qed.
Lemma D_1da68 : decode_any W_1da68 = Some (Mul M_MUL 6 6 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da6c : bv 32 := 0xff0e0393.
Lemma F_1da6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd8)%Z) : word) = Some W_1da6c.
Proof. vm_refl. Qed.
Lemma D_1da6c : decode_any W_1da6c = Some (OpImm ALU_ADD 7 28 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da70 : bv 32 := 0x00b30333.
Lemma F_1da70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xdc)%Z) : word) = Some W_1da70.
Proof. vm_refl. Qed.
Lemma D_1da70 : decode_any W_1da70 = Some (Op ALU_ADD 6 6 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da74 : bv 32 := 0x40038e13.
Lemma F_1da74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe0)%Z) : word) = Some W_1da74.
Proof. vm_refl. Qed.
Lemma D_1da74 : decode_any W_1da74 = Some (OpImm ALU_ADD 28 7 1024, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da78 : bv 32 := 0x7ff38f13.
Lemma F_1da78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe4)%Z) : word) = Some W_1da78.
Proof. vm_refl. Qed.
Lemma D_1da78 : decode_any W_1da78 = Some (OpImm ALU_ADD 30 7 2047, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da7c : bv 32 := 0xfec30313.
Lemma F_1da7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe8)%Z) : word) = Some W_1da7c.
Proof. vm_refl. Qed.
Lemma D_1da7c : decode_any W_1da7c = Some (OpImm ALU_ADD 6 6 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da80 : bv 32 := 0x001f0e93.
Lemma F_1da80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xec)%Z) : word) = Some W_1da80.
Proof. vm_refl. Qed.
Lemma D_1da80 : decode_any W_1da80 = Some (OpImm ALU_ADD 29 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da84 : bv 32 := 0x401f0f13.
Lemma F_1da84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf0)%Z) : word) = Some W_1da84.
Proof. vm_refl. Qed.
Lemma D_1da84 : decode_any W_1da84 = Some (OpImm ALU_ADD 30 30 1025, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da88 : bv 32 := 0x0005af83.
Lemma F_1da88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) = Some W_1da88.
Proof. vm_refl. Qed.
Lemma D_1da88 : decode_any W_1da88 = Some (Load SZ4 true 31 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da8c : bv 32 := 0x0045a403.
Lemma F_1da8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf8)%Z) : word) = Some W_1da8c.
Proof. vm_refl. Qed.
Lemma D_1da8c : decode_any W_1da8c = Some (Load SZ4 true 8 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da90 : bv 32 := 0x0085a483.
Lemma F_1da90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xfc)%Z) : word) = Some W_1da90.
Proof. vm_refl. Qed.
Lemma D_1da90 : decode_any W_1da90 = Some (Load SZ4 true 9 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da94 : bv 32 := 0x00c5a903.
Lemma F_1da94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x100)%Z) : word) = Some W_1da94.
Proof. vm_refl. Qed.
Lemma D_1da94 : decode_any W_1da94 = Some (Load SZ4 true 18 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da98 : bv 32 := 0x0105a983.
Lemma F_1da98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x104)%Z) : word) = Some W_1da98.
Proof. vm_refl. Qed.
Lemma D_1da98 : decode_any W_1da98 = Some (Load SZ4 true 19 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da9c : bv 32 := 0x01458593.
Lemma F_1da9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x108)%Z) : word) = Some W_1da9c.
Proof. vm_refl. Qed.
Lemma D_1da9c : decode_any W_1da9c = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa0 : bv 32 := 0x00efc733.
Lemma F_1daa0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x10c)%Z) : word) = Some W_1daa0.
Proof. vm_refl. Qed.
Lemma D_1daa0 : decode_any W_1daa0 = Some (Op ALU_XOR 14 31 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa4 : bv 32 := 0x005442b3.
Lemma F_1daa4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x110)%Z) : word) = Some W_1daa4.
Proof. vm_refl. Qed.
Lemma D_1daa4 : decode_any W_1daa4 = Some (Op ALU_XOR 5 8 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa8 : bv 32 := 0x0114c8b3.
Lemma F_1daa8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x114)%Z) : word) = Some W_1daa8.
Proof. vm_refl. Qed.
Lemma D_1daa8 : decode_any W_1daa8 = Some (Op ALU_XOR 17 9 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daac : bv 32 := 0x01094833.
Lemma F_1daac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x118)%Z) : word) = Some W_1daac.
Proof. vm_refl. Qed.
Lemma D_1daac : decode_any W_1daac = Some (Op ALU_XOR 16 18 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab0 : bv 32 := 0x00f9c7b3.
Lemma F_1dab0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x11c)%Z) : word) = Some W_1dab0.
Proof. vm_refl. Qed.
Lemma D_1dab0 : decode_any W_1dab0 = Some (Op ALU_XOR 15 19 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab4 : bv 32 := 0x0ff77f93.
Lemma F_1dab4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x120)%Z) : word) = Some W_1dab4.
Proof. vm_refl. Qed.
Lemma D_1dab4 : decode_any W_1dab4 = Some (OpImm ALU_AND 31 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab8 : bv 32 := 0x0ff2f413.
Lemma F_1dab8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x124)%Z) : word) = Some W_1dab8.
Proof. vm_refl. Qed.
Lemma D_1dab8 : decode_any W_1dab8 = Some (OpImm ALU_AND 8 5 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dabc : bv 32 := 0x0ff8f493.
Lemma F_1dabc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x128)%Z) : word) = Some W_1dabc.
Proof. vm_refl. Qed.
Lemma D_1dabc : decode_any W_1dabc = Some (OpImm ALU_AND 9 17 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac0 : bv 32 := 0x0ff87913.
Lemma F_1dac0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x12c)%Z) : word) = Some W_1dac0.
Proof. vm_refl. Qed.
Lemma D_1dac0 : decode_any W_1dac0 = Some (OpImm ALU_AND 18 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac4 : bv 32 := 0x0ff7f993.
Lemma F_1dac4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x130)%Z) : word) = Some W_1dac4.
Proof. vm_refl. Qed.
Lemma D_1dac4 : decode_any W_1dac4 = Some (OpImm ALU_AND 19 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac8 : bv 32 := 0x00675a13.
Lemma F_1dac8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x134)%Z) : word) = Some W_1dac8.
Proof. vm_refl. Qed.
Lemma D_1dac8 : decode_any W_1dac8 = Some (ShiftImm ALU_SRL 20 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dacc : bv 32 := 0x0062da93.
Lemma F_1dacc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x138)%Z) : word) = Some W_1dacc.
Proof. vm_refl. Qed.
Lemma D_1dacc : decode_any W_1dacc = Some (ShiftImm ALU_SRL 21 5 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad0 : bv 32 := 0x0068db13.
Lemma F_1dad0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x13c)%Z) : word) = Some W_1dad0.
Proof. vm_refl. Qed.
Lemma D_1dad0 : decode_any W_1dad0 = Some (ShiftImm ALU_SRL 22 17 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad4 : bv 32 := 0x00685b93.
Lemma F_1dad4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x140)%Z) : word) = Some W_1dad4.
Proof. vm_refl. Qed.
Lemma D_1dad4 : decode_any W_1dad4 = Some (ShiftImm ALU_SRL 23 16 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad8 : bv 32 := 0x0067dc13.
Lemma F_1dad8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x144)%Z) : word) = Some W_1dad8.
Proof. vm_refl. Qed.
Lemma D_1dad8 : decode_any W_1dad8 = Some (ShiftImm ALU_SRL 24 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dadc : bv 32 := 0x002f9f93.
Lemma F_1dadc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x148)%Z) : word) = Some W_1dadc.
Proof. vm_refl. Qed.
Lemma D_1dadc : decode_any W_1dadc = Some (ShiftImm ALU_SLL 31 31 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae0 : bv 32 := 0x00241413.
Lemma F_1dae0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x14c)%Z) : word) = Some W_1dae0.
Proof. vm_refl. Qed.
Lemma D_1dae0 : decode_any W_1dae0 = Some (ShiftImm ALU_SLL 8 8 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae4 : bv 32 := 0x00249493.
Lemma F_1dae4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x150)%Z) : word) = Some W_1dae4.
Proof. vm_refl. Qed.
Lemma D_1dae4 : decode_any W_1dae4 = Some (ShiftImm ALU_SLL 9 9 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae8 : bv 32 := 0x00291913.
Lemma F_1dae8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x154)%Z) : word) = Some W_1dae8.
Proof. vm_refl. Qed.
Lemma D_1dae8 : decode_any W_1dae8 = Some (ShiftImm ALU_SLL 18 18 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daec : bv 32 := 0x00299993.
Lemma F_1daec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x158)%Z) : word) = Some W_1daec.
Proof. vm_refl. Qed.
Lemma D_1daec : decode_any W_1daec = Some (ShiftImm ALU_SLL 19 19 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf0 : bv 32 := 0x3fca7a13.
Lemma F_1daf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x15c)%Z) : word) = Some W_1daf0.
Proof. vm_refl. Qed.
Lemma D_1daf0 : decode_any W_1daf0 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf4 : bv 32 := 0x3fcafa93.
Lemma F_1daf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x160)%Z) : word) = Some W_1daf4.
Proof. vm_refl. Qed.
Lemma D_1daf4 : decode_any W_1daf4 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf8 : bv 32 := 0x3fcb7b13.
Lemma F_1daf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x164)%Z) : word) = Some W_1daf8.
Proof. vm_refl. Qed.
Lemma D_1daf8 : decode_any W_1daf8 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dafc : bv 32 := 0x01f38fb3.
Lemma F_1dafc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x168)%Z) : word) = Some W_1dafc.
Proof. vm_refl. Qed.
Lemma D_1dafc : decode_any W_1dafc = Some (Op ALU_ADD 31 7 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db00 : bv 32 := 0x00838433.
Lemma F_1db00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x16c)%Z) : word) = Some W_1db00.
Proof. vm_refl. Qed.
Lemma D_1db00 : decode_any W_1db00 = Some (Op ALU_ADD 8 7 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db04 : bv 32 := 0x009384b3.
Lemma F_1db04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x170)%Z) : word) = Some W_1db04.
Proof. vm_refl. Qed.
Lemma D_1db04 : decode_any W_1db04 = Some (Op ALU_ADD 9 7 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db08 : bv 32 := 0x01238933.
Lemma F_1db08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x174)%Z) : word) = Some W_1db08.
Proof. vm_refl. Qed.
Lemma D_1db08 : decode_any W_1db08 = Some (Op ALU_ADD 18 7 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db0c : bv 32 := 0x013389b3.
Lemma F_1db0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x178)%Z) : word) = Some W_1db0c.
Proof. vm_refl. Qed.
Lemma D_1db0c : decode_any W_1db0c = Some (Op ALU_ADD 19 7 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db10 : bv 32 := 0x014e0a33.
Lemma F_1db10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x17c)%Z) : word) = Some W_1db10.
Proof. vm_refl. Qed.
Lemma D_1db10 : decode_any W_1db10 = Some (Op ALU_ADD 20 28 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db14 : bv 32 := 0x015e0ab3.
Lemma F_1db14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x180)%Z) : word) = Some W_1db14.
Proof. vm_refl. Qed.
Lemma D_1db14 : decode_any W_1db14 = Some (Op ALU_ADD 21 28 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db18 : bv 32 := 0x016e0b33.
Lemma F_1db18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x184)%Z) : word) = Some W_1db18.
Proof. vm_refl. Qed.
Lemma D_1db18 : decode_any W_1db18 = Some (Op ALU_ADD 22 28 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db1c : bv 32 := 0x0009a983.
Lemma F_1db1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x188)%Z) : word) = Some W_1db1c.
Proof. vm_refl. Qed.
Lemma D_1db1c : decode_any W_1db1c = Some (Load SZ4 true 19 19 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db20 : bv 32 := 0x000a2a03.
Lemma F_1db20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x18c)%Z) : word) = Some W_1db20.
Proof. vm_refl. Qed.
Lemma D_1db20 : decode_any W_1db20 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db24 : bv 32 := 0x000faf83.
Lemma F_1db24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x190)%Z) : word) = Some W_1db24.
Proof. vm_refl. Qed.
Lemma D_1db24 : decode_any W_1db24 = Some (Load SZ4 true 31 31 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db28 : bv 32 := 0x00042403.
Lemma F_1db28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x194)%Z) : word) = Some W_1db28.
Proof. vm_refl. Qed.
Lemma D_1db28 : decode_any W_1db28 = Some (Load SZ4 true 8 8 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db2c : bv 32 := 0x0004a483.
Lemma F_1db2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x198)%Z) : word) = Some W_1db2c.
Proof. vm_refl. Qed.
Lemma D_1db2c : decode_any W_1db2c = Some (Load SZ4 true 9 9 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db30 : bv 32 := 0x00092903.
Lemma F_1db30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x19c)%Z) : word) = Some W_1db30.
Proof. vm_refl. Qed.
Lemma D_1db30 : decode_any W_1db30 = Some (Load SZ4 true 18 18 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db34 : bv 32 := 0x000aaa83.
Lemma F_1db34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a0)%Z) : word) = Some W_1db34.
Proof. vm_refl. Qed.
Lemma D_1db34 : decode_any W_1db34 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db38 : bv 32 := 0x000b2b03.
Lemma F_1db38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a4)%Z) : word) = Some W_1db38.
Proof. vm_refl. Qed.
Lemma D_1db38 : decode_any W_1db38 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db3c : bv 32 := 0x01fa4fb3.
Lemma F_1db3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a8)%Z) : word) = Some W_1db3c.
Proof. vm_refl. Qed.
Lemma D_1db3c : decode_any W_1db3c = Some (Op ALU_XOR 31 20 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db40 : bv 32 := 0x00e75a13.
Lemma F_1db40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1ac)%Z) : word) = Some W_1db40.
Proof. vm_refl. Qed.
Lemma D_1db40 : decode_any W_1db40 = Some (ShiftImm ALU_SRL 20 14 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db44 : bv 32 := 0x008ac433.
Lemma F_1db44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b0)%Z) : word) = Some W_1db44.
Proof. vm_refl. Qed.
Lemma D_1db44 : decode_any W_1db44 = Some (Op ALU_XOR 8 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db48 : bv 32 := 0x00e2da93.
Lemma F_1db48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b4)%Z) : word) = Some W_1db48.
Proof. vm_refl. Qed.
Lemma D_1db48 : decode_any W_1db48 = Some (ShiftImm ALU_SRL 21 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db4c : bv 32 := 0x009b44b3.
Lemma F_1db4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b8)%Z) : word) = Some W_1db4c.
Proof. vm_refl. Qed.
Lemma D_1db4c : decode_any W_1db4c = Some (Op ALU_XOR 9 22 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db50 : bv 32 := 0x00e8db13.
Lemma F_1db50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1bc)%Z) : word) = Some W_1db50.
Proof. vm_refl. Qed.
Lemma D_1db50 : decode_any W_1db50 = Some (ShiftImm ALU_SRL 22 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db54 : bv 32 := 0x3fcbfb93.
Lemma F_1db54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c0)%Z) : word) = Some W_1db54.
Proof. vm_refl. Qed.
Lemma D_1db54 : decode_any W_1db54 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db58 : bv 32 := 0x3fcc7c13.
Lemma F_1db58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c4)%Z) : word) = Some W_1db58.
Proof. vm_refl. Qed.
Lemma D_1db58 : decode_any W_1db58 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db5c : bv 32 := 0x3fca7a13.
Lemma F_1db5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c8)%Z) : word) = Some W_1db5c.
Proof. vm_refl. Qed.
Lemma D_1db5c : decode_any W_1db5c = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db60 : bv 32 := 0x3fcafa93.
Lemma F_1db60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1cc)%Z) : word) = Some W_1db60.
Proof. vm_refl. Qed.
Lemma D_1db60 : decode_any W_1db60 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db64 : bv 32 := 0x017e0bb3.
Lemma F_1db64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d0)%Z) : word) = Some W_1db64.
Proof. vm_refl. Qed.
Lemma D_1db64 : decode_any W_1db64 = Some (Op ALU_ADD 23 28 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db68 : bv 32 := 0x018e0c33.
Lemma F_1db68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d4)%Z) : word) = Some W_1db68.
Proof. vm_refl. Qed.
Lemma D_1db68 : decode_any W_1db68 = Some (Op ALU_ADD 24 28 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db6c : bv 32 := 0x014e8a33.
Lemma F_1db6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d8)%Z) : word) = Some W_1db6c.
Proof. vm_refl. Qed.
Lemma D_1db6c : decode_any W_1db6c = Some (Op ALU_ADD 20 29 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db70 : bv 32 := 0x015e8ab3.
Lemma F_1db70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1dc)%Z) : word) = Some W_1db70.
Proof. vm_refl. Qed.
Lemma D_1db70 : decode_any W_1db70 = Some (Op ALU_ADD 21 29 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db74 : bv 32 := 0x000bab83.
Lemma F_1db74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e0)%Z) : word) = Some W_1db74.
Proof. vm_refl. Qed.
Lemma D_1db74 : decode_any W_1db74 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db78 : bv 32 := 0x000c2c03.
Lemma F_1db78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e4)%Z) : word) = Some W_1db78.
Proof. vm_refl. Qed.
Lemma D_1db78 : decode_any W_1db78 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db7c : bv 32 := 0x000a2a03.
Lemma F_1db7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e8)%Z) : word) = Some W_1db7c.
Proof. vm_refl. Qed.
Lemma D_1db7c : decode_any W_1db7c = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db80 : bv 32 := 0x000aaa83.
Lemma F_1db80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1ec)%Z) : word) = Some W_1db80.
Proof. vm_refl. Qed.
Lemma D_1db80 : decode_any W_1db80 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db84 : bv 32 := 0x012bc933.
Lemma F_1db84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f0)%Z) : word) = Some W_1db84.
Proof. vm_refl. Qed.
Lemma D_1db84 : decode_any W_1db84 = Some (Op ALU_XOR 18 23 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db88 : bv 32 := 0x00e85b93.
Lemma F_1db88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f4)%Z) : word) = Some W_1db88.
Proof. vm_refl. Qed.
Lemma D_1db88 : decode_any W_1db88 = Some (ShiftImm ALU_SRL 23 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db8c : bv 32 := 0x013c49b3.
Lemma F_1db8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f8)%Z) : word) = Some W_1db8c.
Proof. vm_refl. Qed.
Lemma D_1db8c : decode_any W_1db8c = Some (Op ALU_XOR 19 24 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db90 : bv 32 := 0x00e7dc13.
Lemma F_1db90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1fc)%Z) : word) = Some W_1db90.
Proof. vm_refl. Qed.
Lemma D_1db90 : decode_any W_1db90 = Some (ShiftImm ALU_SRL 24 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db94 : bv 32 := 0x0187571b.
Lemma F_1db94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x200)%Z) : word) = Some W_1db94.
Proof. vm_refl. Qed.
Lemma D_1db94 : decode_any W_1db94 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db98 : bv 32 := 0x0182d29b.
Lemma F_1db98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x204)%Z) : word) = Some W_1db98.
Proof. vm_refl. Qed.
Lemma D_1db98 : decode_any W_1db98 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db9c : bv 32 := 0x0188d89b.
Lemma F_1db9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x208)%Z) : word) = Some W_1db9c.
Proof. vm_refl. Qed.
Lemma D_1db9c : decode_any W_1db9c = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba0 : bv 32 := 0x0188581b.
Lemma F_1dba0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x20c)%Z) : word) = Some W_1dba0.
Proof. vm_refl. Qed.
Lemma D_1dba0 : decode_any W_1dba0 = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba4 : bv 32 := 0x0187d79b.
Lemma F_1dba4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x210)%Z) : word) = Some W_1dba4.
Proof. vm_refl. Qed.
Lemma D_1dba4 : decode_any W_1dba4 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba8 : bv 32 := 0x3fcb7b13.
Lemma F_1dba8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x214)%Z) : word) = Some W_1dba8.
Proof. vm_refl. Qed.
Lemma D_1dba8 : decode_any W_1dba8 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbac : bv 32 := 0x3fcbfb93.
Lemma F_1dbac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x218)%Z) : word) = Some W_1dbac.
Proof. vm_refl. Qed.
Lemma D_1dbac : decode_any W_1dbac = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb0 : bv 32 := 0x3fcc7c13.
Lemma F_1dbb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x21c)%Z) : word) = Some W_1dbb0.
Proof. vm_refl. Qed.
Lemma D_1dbb0 : decode_any W_1dbb0 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb4 : bv 32 := 0x00271713.
Lemma F_1dbb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x220)%Z) : word) = Some W_1dbb4.
Proof. vm_refl. Qed.
Lemma D_1dbb4 : decode_any W_1dbb4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb8 : bv 32 := 0x00229293.
Lemma F_1dbb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x224)%Z) : word) = Some W_1dbb8.
Proof. vm_refl. Qed.
Lemma D_1dbb8 : decode_any W_1dbb8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbbc : bv 32 := 0x00289893.
Lemma F_1dbbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x228)%Z) : word) = Some W_1dbbc.
Proof. vm_refl. Qed.
Lemma D_1dbbc : decode_any W_1dbbc = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc0 : bv 32 := 0x00281813.
Lemma F_1dbc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x22c)%Z) : word) = Some W_1dbc0.
Proof. vm_refl. Qed.
Lemma D_1dbc0 : decode_any W_1dbc0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc4 : bv 32 := 0x00279793.
Lemma F_1dbc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x230)%Z) : word) = Some W_1dbc4.
Proof. vm_refl. Qed.
Lemma D_1dbc4 : decode_any W_1dbc4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc8 : bv 32 := 0x016e8b33.
Lemma F_1dbc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x234)%Z) : word) = Some W_1dbc8.
Proof. vm_refl. Qed.
Lemma D_1dbc8 : decode_any W_1dbc8 = Some (Op ALU_ADD 22 29 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbcc : bv 32 := 0x017e8bb3.
Lemma F_1dbcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x238)%Z) : word) = Some W_1dbcc.
Proof. vm_refl. Qed.
Lemma D_1dbcc : decode_any W_1dbcc = Some (Op ALU_ADD 23 29 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd0 : bv 32 := 0x018e8c33.
Lemma F_1dbd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x23c)%Z) : word) = Some W_1dbd0.
Proof. vm_refl. Qed.
Lemma D_1dbd0 : decode_any W_1dbd0 = Some (Op ALU_ADD 24 29 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd4 : bv 32 := 0x00ef0733.
Lemma F_1dbd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x240)%Z) : word) = Some W_1dbd4.
Proof. vm_refl. Qed.
Lemma D_1dbd4 : decode_any W_1dbd4 = Some (Op ALU_ADD 14 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd8 : bv 32 := 0x005f02b3.
Lemma F_1dbd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x244)%Z) : word) = Some W_1dbd8.
Proof. vm_refl. Qed.
Lemma D_1dbd8 : decode_any W_1dbd8 = Some (Op ALU_ADD 5 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbdc : bv 32 := 0x011f08b3.
Lemma F_1dbdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x248)%Z) : word) = Some W_1dbdc.
Proof. vm_refl. Qed.
Lemma D_1dbdc : decode_any W_1dbdc = Some (Op ALU_ADD 17 30 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe0 : bv 32 := 0x010f0833.
Lemma F_1dbe0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x24c)%Z) : word) = Some W_1dbe0.
Proof. vm_refl. Qed.
Lemma D_1dbe0 : decode_any W_1dbe0 = Some (Op ALU_ADD 16 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe4 : bv 32 := 0x00ff07b3.
Lemma F_1dbe4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x250)%Z) : word) = Some W_1dbe4.
Proof. vm_refl. Qed.
Lemma D_1dbe4 : decode_any W_1dbe4 = Some (Op ALU_ADD 15 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe8 : bv 32 := 0x000b2b03.
Lemma F_1dbe8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x254)%Z) : word) = Some W_1dbe8.
Proof. vm_refl. Qed.
Lemma D_1dbe8 : decode_any W_1dbe8 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbec : bv 32 := 0x000bab83.
Lemma F_1dbec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x258)%Z) : word) = Some W_1dbec.
Proof. vm_refl. Qed.
Lemma D_1dbec : decode_any W_1dbec = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf0 : bv 32 := 0x000c2c03.
Lemma F_1dbf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x25c)%Z) : word) = Some W_1dbf0.
Proof. vm_refl. Qed.
Lemma D_1dbf0 : decode_any W_1dbf0 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf4 : bv 32 := 0x00072703.
Lemma F_1dbf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x260)%Z) : word) = Some W_1dbf4.
Proof. vm_refl. Qed.
Lemma D_1dbf4 : decode_any W_1dbf4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf8 : bv 32 := 0x0002a283.
Lemma F_1dbf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x264)%Z) : word) = Some W_1dbf8.
Proof. vm_refl. Qed.
Lemma D_1dbf8 : decode_any W_1dbf8 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbfc : bv 32 := 0x0008a883.
Lemma F_1dbfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x268)%Z) : word) = Some W_1dbfc.
Proof. vm_refl. Qed.
Lemma D_1dbfc : decode_any W_1dbfc = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc00 : bv 32 := 0x00082803.
Lemma F_1dc00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x26c)%Z) : word) = Some W_1dc00.
Proof. vm_refl. Qed.
Lemma D_1dc00 : decode_any W_1dc00 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc04 : bv 32 := 0x0007a783.
Lemma F_1dc04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x270)%Z) : word) = Some W_1dc04.
Proof. vm_refl. Qed.
Lemma D_1dc04 : decode_any W_1dc04 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc08 : bv 32 := 0x01474733.
Lemma F_1dc08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x274)%Z) : word) = Some W_1dc08.
Proof. vm_refl. Qed.
Lemma D_1dc08 : decode_any W_1dc08 = Some (Op ALU_XOR 14 14 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc0c : bv 32 := 0x0152c2b3.
Lemma F_1dc0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x278)%Z) : word) = Some W_1dc0c.
Proof. vm_refl. Qed.
Lemma D_1dc0c : decode_any W_1dc0c = Some (Op ALU_XOR 5 5 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc10 : bv 32 := 0x0168c8b3.
Lemma F_1dc10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x27c)%Z) : word) = Some W_1dc10.
Proof. vm_refl. Qed.
Lemma D_1dc10 : decode_any W_1dc10 = Some (Op ALU_XOR 17 17 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc14 : bv 32 := 0x01784833.
Lemma F_1dc14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x280)%Z) : word) = Some W_1dc14.
Proof. vm_refl. Qed.
Lemma D_1dc14 : decode_any W_1dc14 = Some (Op ALU_XOR 16 16 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc18 : bv 32 := 0x0187c7b3.
Lemma F_1dc18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x284)%Z) : word) = Some W_1dc18.
Proof. vm_refl. Qed.
Lemma D_1dc18 : decode_any W_1dc18 = Some (Op ALU_XOR 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc1c : bv 32 := 0x01f74733.
Lemma F_1dc1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x288)%Z) : word) = Some W_1dc1c.
Proof. vm_refl. Qed.
Lemma D_1dc1c : decode_any W_1dc1c = Some (Op ALU_XOR 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc20 : bv 32 := 0x0082c2b3.
Lemma F_1dc20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x28c)%Z) : word) = Some W_1dc20.
Proof. vm_refl. Qed.
Lemma D_1dc20 : decode_any W_1dc20 = Some (Op ALU_XOR 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc24 : bv 32 := 0x0098c8b3.
Lemma F_1dc24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x290)%Z) : word) = Some W_1dc24.
Proof. vm_refl. Qed.
Lemma D_1dc24 : decode_any W_1dc24 = Some (Op ALU_XOR 17 17 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc28 : bv 32 := 0x01284833.
Lemma F_1dc28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x294)%Z) : word) = Some W_1dc28.
Proof. vm_refl. Qed.
Lemma D_1dc28 : decode_any W_1dc28 = Some (Op ALU_XOR 16 16 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc2c : bv 32 := 0x0137c7b3.
Lemma F_1dc2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x298)%Z) : word) = Some W_1dc2c.
Proof. vm_refl. Qed.
Lemma D_1dc2c : decode_any W_1dc2c = Some (Op ALU_XOR 15 15 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc30 : bv 32 := 0xe4659ce3.
Lemma F_1dc30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x29c)%Z) : word) = Some W_1dc30.
Proof. vm_refl. Qed.
Lemma D_1dc30 : decode_any W_1dc30 = Some (Branch BC_NE 11 6 7768, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc34 : bv 32 := 0x00030593.
Lemma F_1dc34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a0)%Z) : word) = Some W_1dc34.
Proof. vm_refl. Qed.
Lemma D_1dc34 : decode_any W_1dc34 = Some (OpImm ALU_ADD 11 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc38 : bv 32 := 0x01c0006f.
Lemma F_1dc38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a4)%Z) : word) = Some W_1dc38.
Proof. vm_refl. Qed.
Lemma D_1dc38 : decode_any W_1dc38 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc3c : bv 32 := 0x00000513.
Lemma F_1dc3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a8)%Z) : word) = Some W_1dc3c.
Proof. vm_refl. Qed.
Lemma D_1dc3c : decode_any W_1dc3c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc40 : bv 32 := 0x00008067.
Lemma F_1dc40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2ac)%Z) : word) = Some W_1dc40.
Proof. vm_refl. Qed.
Lemma D_1dc40 : decode_any W_1dc40 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc44 : bv 32 := 0x00000893.
Lemma F_1dc44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b0)%Z) : word) = Some W_1dc44.
Proof. vm_refl. Qed.
Lemma D_1dc44 : decode_any W_1dc44 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc48 : bv 32 := 0x00000293.
Lemma F_1dc48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b4)%Z) : word) = Some W_1dc48.
Proof. vm_refl. Qed.
Lemma D_1dc48 : decode_any W_1dc48 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc4c : bv 32 := 0x00000813.
Lemma F_1dc4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b8)%Z) : word) = Some W_1dc4c.
Proof. vm_refl. Qed.
Lemma D_1dc4c : decode_any W_1dc4c = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc50 : bv 32 := 0x00000793.
Lemma F_1dc50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2bc)%Z) : word) = Some W_1dc50.
Proof. vm_refl. Qed.
Lemma D_1dc50 : decode_any W_1dc50 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc54 : bv 32 := 0x0005a303.
Lemma F_1dc54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c0)%Z) : word) = Some W_1dc54.
Proof. vm_refl. Qed.
Lemma D_1dc54 : decode_any W_1dc54 = Some (Load SZ4 true 6 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc58 : bv 32 := 0x0045a383.
Lemma F_1dc58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c4)%Z) : word) = Some W_1dc58.
Proof. vm_refl. Qed.
Lemma D_1dc58 : decode_any W_1dc58 = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc5c : bv 32 := 0x0085ae03.
Lemma F_1dc5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c8)%Z) : word) = Some W_1dc5c.
Proof. vm_refl. Qed.
Lemma D_1dc5c : decode_any W_1dc5c = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc60 : bv 32 := 0x00c5ae83.
Lemma F_1dc60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2cc)%Z) : word) = Some W_1dc60.
Proof. vm_refl. Qed.
Lemma D_1dc60 : decode_any W_1dc60 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc64 : bv 32 := 0x00e34733.
Lemma F_1dc64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d0)%Z) : word) = Some W_1dc64.
Proof. vm_refl. Qed.
Lemma D_1dc64 : decode_any W_1dc64 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc68 : bv 32 := 0x0ff77313.
Lemma F_1dc68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d4)%Z) : word) = Some W_1dc68.
Proof. vm_refl. Qed.
Lemma D_1dc68 : decode_any W_1dc68 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc6c : bv 32 := 0x00231313.
Lemma F_1dc6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d8)%Z) : word) = Some W_1dc6c.
Proof. vm_refl. Qed.
Lemma D_1dc6c : decode_any W_1dc6c = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc70 : bv 32 := 0x00650333.
Lemma F_1dc70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2dc)%Z) : word) = Some W_1dc70.
Proof. vm_refl. Qed.
Lemma D_1dc70 : decode_any W_1dc70 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc74 : bv 32 := 0x00032303.
Lemma F_1dc74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e0)%Z) : word) = Some W_1dc74.
Proof. vm_refl. Qed.
Lemma D_1dc74 : decode_any W_1dc74 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc78 : bv 32 := 0x0087571b.
Lemma F_1dc78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e4)%Z) : word) = Some W_1dc78.
Proof. vm_refl. Qed.
Lemma D_1dc78 : decode_any W_1dc78 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc7c : bv 32 := 0x00674733.
Lemma F_1dc7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e8)%Z) : word) = Some W_1dc7c.
Proof. vm_refl. Qed.
Lemma D_1dc7c : decode_any W_1dc7c = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc80 : bv 32 := 0x0ff77313.
Lemma F_1dc80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2ec)%Z) : word) = Some W_1dc80.
Proof. vm_refl. Qed.
Lemma D_1dc80 : decode_any W_1dc80 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc84 : bv 32 := 0x00231313.
Lemma F_1dc84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f0)%Z) : word) = Some W_1dc84.
Proof. vm_refl. Qed.
Lemma D_1dc84 : decode_any W_1dc84 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc88 : bv 32 := 0x00650333.
Lemma F_1dc88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f4)%Z) : word) = Some W_1dc88.
Proof. vm_refl. Qed.
Lemma D_1dc88 : decode_any W_1dc88 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc8c : bv 32 := 0x00032303.
Lemma F_1dc8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f8)%Z) : word) = Some W_1dc8c.
Proof. vm_refl. Qed.
Lemma D_1dc8c : decode_any W_1dc8c = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc90 : bv 32 := 0x0087571b.
Lemma F_1dc90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2fc)%Z) : word) = Some W_1dc90.
Proof. vm_refl. Qed.
Lemma D_1dc90 : decode_any W_1dc90 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc94 : bv 32 := 0x00674733.
Lemma F_1dc94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x300)%Z) : word) = Some W_1dc94.
Proof. vm_refl. Qed.
Lemma D_1dc94 : decode_any W_1dc94 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc98 : bv 32 := 0x0ff77313.
Lemma F_1dc98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x304)%Z) : word) = Some W_1dc98.
Proof. vm_refl. Qed.
Lemma D_1dc98 : decode_any W_1dc98 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc9c : bv 32 := 0x00231313.
Lemma F_1dc9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x308)%Z) : word) = Some W_1dc9c.
Proof. vm_refl. Qed.
Lemma D_1dc9c : decode_any W_1dc9c = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca0 : bv 32 := 0x00650333.
Lemma F_1dca0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x30c)%Z) : word) = Some W_1dca0.
Proof. vm_refl. Qed.
Lemma D_1dca0 : decode_any W_1dca0 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca4 : bv 32 := 0x00032303.
Lemma F_1dca4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x310)%Z) : word) = Some W_1dca4.
Proof. vm_refl. Qed.
Lemma D_1dca4 : decode_any W_1dca4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca8 : bv 32 := 0x0087571b.
Lemma F_1dca8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x314)%Z) : word) = Some W_1dca8.
Proof. vm_refl. Qed.
Lemma D_1dca8 : decode_any W_1dca8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcac : bv 32 := 0x00674733.
Lemma F_1dcac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x318)%Z) : word) = Some W_1dcac.
Proof. vm_refl. Qed.
Lemma D_1dcac : decode_any W_1dcac = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb0 : bv 32 := 0x0ff77313.
Lemma F_1dcb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x31c)%Z) : word) = Some W_1dcb0.
Proof. vm_refl. Qed.
Lemma D_1dcb0 : decode_any W_1dcb0 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb4 : bv 32 := 0x00231313.
Lemma F_1dcb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x320)%Z) : word) = Some W_1dcb4.
Proof. vm_refl. Qed.
Lemma D_1dcb4 : decode_any W_1dcb4 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb8 : bv 32 := 0x00650333.
Lemma F_1dcb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x324)%Z) : word) = Some W_1dcb8.
Proof. vm_refl. Qed.
Lemma D_1dcb8 : decode_any W_1dcb8 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcbc : bv 32 := 0x00032303.
Lemma F_1dcbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x328)%Z) : word) = Some W_1dcbc.
Proof. vm_refl. Qed.
Lemma D_1dcbc : decode_any W_1dcbc = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc0 : bv 32 := 0x0072c2b3.
Lemma F_1dcc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x32c)%Z) : word) = Some W_1dcc0.
Proof. vm_refl. Qed.
Lemma D_1dcc0 : decode_any W_1dcc0 = Some (Op ALU_XOR 5 5 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc4 : bv 32 := 0x0087571b.
Lemma F_1dcc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x330)%Z) : word) = Some W_1dcc4.
Proof. vm_refl. Qed.
Lemma D_1dcc4 : decode_any W_1dcc4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc8 : bv 32 := 0x00e2c733.
Lemma F_1dcc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x334)%Z) : word) = Some W_1dcc8.
Proof. vm_refl. Qed.
Lemma D_1dcc8 : decode_any W_1dcc8 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dccc : bv 32 := 0x00e34733.
Lemma F_1dccc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x338)%Z) : word) = Some W_1dccc.
Proof. vm_refl. Qed.
Lemma D_1dccc : decode_any W_1dccc = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd0 : bv 32 := 0x0ff77293.
Lemma F_1dcd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x33c)%Z) : word) = Some W_1dcd0.
Proof. vm_refl. Qed.
Lemma D_1dcd0 : decode_any W_1dcd0 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd4 : bv 32 := 0x00229293.
Lemma F_1dcd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x340)%Z) : word) = Some W_1dcd4.
Proof. vm_refl. Qed.
Lemma D_1dcd4 : decode_any W_1dcd4 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd8 : bv 32 := 0x005502b3.
Lemma F_1dcd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x344)%Z) : word) = Some W_1dcd8.
Proof. vm_refl. Qed.
Lemma D_1dcd8 : decode_any W_1dcd8 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcdc : bv 32 := 0x0002a283.
Lemma F_1dcdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x348)%Z) : word) = Some W_1dcdc.
Proof. vm_refl. Qed.
Lemma D_1dcdc : decode_any W_1dcdc = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce0 : bv 32 := 0x0087571b.
Lemma F_1dce0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x34c)%Z) : word) = Some W_1dce0.
Proof. vm_refl. Qed.
Lemma D_1dce0 : decode_any W_1dce0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce4 : bv 32 := 0x00574733.
Lemma F_1dce4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x350)%Z) : word) = Some W_1dce4.
Proof. vm_refl. Qed.
Lemma D_1dce4 : decode_any W_1dce4 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce8 : bv 32 := 0x0ff77293.
Lemma F_1dce8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x354)%Z) : word) = Some W_1dce8.
Proof. vm_refl. Qed.
Lemma D_1dce8 : decode_any W_1dce8 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcec : bv 32 := 0x00229293.
Lemma F_1dcec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x358)%Z) : word) = Some W_1dcec.
Proof. vm_refl. Qed.
Lemma D_1dcec : decode_any W_1dcec = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf0 : bv 32 := 0x005502b3.
Lemma F_1dcf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x35c)%Z) : word) = Some W_1dcf0.
Proof. vm_refl. Qed.
Lemma D_1dcf0 : decode_any W_1dcf0 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf4 : bv 32 := 0x0002a283.
Lemma F_1dcf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x360)%Z) : word) = Some W_1dcf4.
Proof. vm_refl. Qed.
Lemma D_1dcf4 : decode_any W_1dcf4 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf8 : bv 32 := 0x0087571b.
Lemma F_1dcf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x364)%Z) : word) = Some W_1dcf8.
Proof. vm_refl. Qed.
Lemma D_1dcf8 : decode_any W_1dcf8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcfc : bv 32 := 0x00574733.
Lemma F_1dcfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x368)%Z) : word) = Some W_1dcfc.
Proof. vm_refl. Qed.
Lemma D_1dcfc : decode_any W_1dcfc = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd00 : bv 32 := 0x0ff77293.
Lemma F_1dd00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x36c)%Z) : word) = Some W_1dd00.
Proof. vm_refl. Qed.
Lemma D_1dd00 : decode_any W_1dd00 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd04 : bv 32 := 0x00229293.
Lemma F_1dd04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x370)%Z) : word) = Some W_1dd04.
Proof. vm_refl. Qed.
Lemma D_1dd04 : decode_any W_1dd04 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd08 : bv 32 := 0x005502b3.
Lemma F_1dd08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x374)%Z) : word) = Some W_1dd08.
Proof. vm_refl. Qed.
Lemma D_1dd08 : decode_any W_1dd08 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd0c : bv 32 := 0x0002a283.
Lemma F_1dd0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x378)%Z) : word) = Some W_1dd0c.
Proof. vm_refl. Qed.
Lemma D_1dd0c : decode_any W_1dd0c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd10 : bv 32 := 0x0087571b.
Lemma F_1dd10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x37c)%Z) : word) = Some W_1dd10.
Proof. vm_refl. Qed.
Lemma D_1dd10 : decode_any W_1dd10 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd14 : bv 32 := 0x00574733.
Lemma F_1dd14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x380)%Z) : word) = Some W_1dd14.
Proof. vm_refl. Qed.
Lemma D_1dd14 : decode_any W_1dd14 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd18 : bv 32 := 0x0ff77293.
Lemma F_1dd18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x384)%Z) : word) = Some W_1dd18.
Proof. vm_refl. Qed.
Lemma D_1dd18 : decode_any W_1dd18 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd1c : bv 32 := 0x00229293.
Lemma F_1dd1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x388)%Z) : word) = Some W_1dd1c.
Proof. vm_refl. Qed.
Lemma D_1dd1c : decode_any W_1dd1c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd20 : bv 32 := 0x005502b3.
Lemma F_1dd20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x38c)%Z) : word) = Some W_1dd20.
Proof. vm_refl. Qed.
Lemma D_1dd20 : decode_any W_1dd20 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd24 : bv 32 := 0x0002a283.
Lemma F_1dd24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x390)%Z) : word) = Some W_1dd24.
Proof. vm_refl. Qed.
Lemma D_1dd24 : decode_any W_1dd24 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd28 : bv 32 := 0x01c8c8b3.
Lemma F_1dd28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x394)%Z) : word) = Some W_1dd28.
Proof. vm_refl. Qed.
Lemma D_1dd28 : decode_any W_1dd28 = Some (Op ALU_XOR 17 17 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd2c : bv 32 := 0x0087571b.
Lemma F_1dd2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x398)%Z) : word) = Some W_1dd2c.
Proof. vm_refl. Qed.
Lemma D_1dd2c : decode_any W_1dd2c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd30 : bv 32 := 0x00e8c733.
Lemma F_1dd30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x39c)%Z) : word) = Some W_1dd30.
Proof. vm_refl. Qed.
Lemma D_1dd30 : decode_any W_1dd30 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd34 : bv 32 := 0x00e2c733.
Lemma F_1dd34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a0)%Z) : word) = Some W_1dd34.
Proof. vm_refl. Qed.
Lemma D_1dd34 : decode_any W_1dd34 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd38 : bv 32 := 0x0ff77893.
Lemma F_1dd38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a4)%Z) : word) = Some W_1dd38.
Proof. vm_refl. Qed.
Lemma D_1dd38 : decode_any W_1dd38 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd3c : bv 32 := 0x00289893.
Lemma F_1dd3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a8)%Z) : word) = Some W_1dd3c.
Proof. vm_refl. Qed.
Lemma D_1dd3c : decode_any W_1dd3c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd40 : bv 32 := 0x011508b3.
Lemma F_1dd40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3ac)%Z) : word) = Some W_1dd40.
Proof. vm_refl. Qed.
Lemma D_1dd40 : decode_any W_1dd40 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd44 : bv 32 := 0x0008a883.
Lemma F_1dd44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b0)%Z) : word) = Some W_1dd44.
Proof. vm_refl. Qed.
Lemma D_1dd44 : decode_any W_1dd44 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd48 : bv 32 := 0x0087571b.
Lemma F_1dd48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b4)%Z) : word) = Some W_1dd48.
Proof. vm_refl. Qed.
Lemma D_1dd48 : decode_any W_1dd48 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd4c : bv 32 := 0x01174733.
Lemma F_1dd4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b8)%Z) : word) = Some W_1dd4c.
Proof. vm_refl. Qed.
Lemma D_1dd4c : decode_any W_1dd4c = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd50 : bv 32 := 0x0ff77893.
Lemma F_1dd50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3bc)%Z) : word) = Some W_1dd50.
Proof. vm_refl. Qed.
Lemma D_1dd50 : decode_any W_1dd50 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd54 : bv 32 := 0x00289893.
Lemma F_1dd54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c0)%Z) : word) = Some W_1dd54.
Proof. vm_refl. Qed.
Lemma D_1dd54 : decode_any W_1dd54 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd58 : bv 32 := 0x011508b3.
Lemma F_1dd58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c4)%Z) : word) = Some W_1dd58.
Proof. vm_refl. Qed.
Lemma D_1dd58 : decode_any W_1dd58 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd5c : bv 32 := 0x0008a883.
Lemma F_1dd5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c8)%Z) : word) = Some W_1dd5c.
Proof. vm_refl. Qed.
Lemma D_1dd5c : decode_any W_1dd5c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd60 : bv 32 := 0x0087571b.
Lemma F_1dd60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3cc)%Z) : word) = Some W_1dd60.
Proof. vm_refl. Qed.
Lemma D_1dd60 : decode_any W_1dd60 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd64 : bv 32 := 0x01174733.
Lemma F_1dd64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d0)%Z) : word) = Some W_1dd64.
Proof. vm_refl. Qed.
Lemma D_1dd64 : decode_any W_1dd64 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd68 : bv 32 := 0x0ff77893.
Lemma F_1dd68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d4)%Z) : word) = Some W_1dd68.
Proof. vm_refl. Qed.
Lemma D_1dd68 : decode_any W_1dd68 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd6c : bv 32 := 0x00289893.
Lemma F_1dd6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d8)%Z) : word) = Some W_1dd6c.
Proof. vm_refl. Qed.
Lemma D_1dd6c : decode_any W_1dd6c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd70 : bv 32 := 0x011508b3.
Lemma F_1dd70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3dc)%Z) : word) = Some W_1dd70.
Proof. vm_refl. Qed.
Lemma D_1dd70 : decode_any W_1dd70 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd74 : bv 32 := 0x0008a883.
Lemma F_1dd74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e0)%Z) : word) = Some W_1dd74.
Proof. vm_refl. Qed.
Lemma D_1dd74 : decode_any W_1dd74 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd78 : bv 32 := 0x0087571b.
Lemma F_1dd78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e4)%Z) : word) = Some W_1dd78.
Proof. vm_refl. Qed.
Lemma D_1dd78 : decode_any W_1dd78 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd7c : bv 32 := 0x01174733.
Lemma F_1dd7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e8)%Z) : word) = Some W_1dd7c.
Proof. vm_refl. Qed.
Lemma D_1dd7c : decode_any W_1dd7c = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd80 : bv 32 := 0x0ff77893.
Lemma F_1dd80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3ec)%Z) : word) = Some W_1dd80.
Proof. vm_refl. Qed.
Lemma D_1dd80 : decode_any W_1dd80 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd84 : bv 32 := 0x00289893.
Lemma F_1dd84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f0)%Z) : word) = Some W_1dd84.
Proof. vm_refl. Qed.
Lemma D_1dd84 : decode_any W_1dd84 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd88 : bv 32 := 0x011508b3.
Lemma F_1dd88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f4)%Z) : word) = Some W_1dd88.
Proof. vm_refl. Qed.
Lemma D_1dd88 : decode_any W_1dd88 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd8c : bv 32 := 0x0008a883.
Lemma F_1dd8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f8)%Z) : word) = Some W_1dd8c.
Proof. vm_refl. Qed.
Lemma D_1dd8c : decode_any W_1dd8c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd90 : bv 32 := 0x01d84833.
Lemma F_1dd90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3fc)%Z) : word) = Some W_1dd90.
Proof. vm_refl. Qed.
Lemma D_1dd90 : decode_any W_1dd90 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd94 : bv 32 := 0x0087571b.
Lemma F_1dd94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x400)%Z) : word) = Some W_1dd94.
Proof. vm_refl. Qed.
Lemma D_1dd94 : decode_any W_1dd94 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd98 : bv 32 := 0x00e84733.
Lemma F_1dd98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x404)%Z) : word) = Some W_1dd98.
Proof. vm_refl. Qed.
Lemma D_1dd98 : decode_any W_1dd98 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd9c : bv 32 := 0x00e8c733.
Lemma F_1dd9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x408)%Z) : word) = Some W_1dd9c.
Proof. vm_refl. Qed.
Lemma D_1dd9c : decode_any W_1dd9c = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda0 : bv 32 := 0x0ff77813.
Lemma F_1dda0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x40c)%Z) : word) = Some W_1dda0.
Proof. vm_refl. Qed.
Lemma D_1dda0 : decode_any W_1dda0 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda4 : bv 32 := 0x00281813.
Lemma F_1dda4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x410)%Z) : word) = Some W_1dda4.
Proof. vm_refl. Qed.
Lemma D_1dda4 : decode_any W_1dda4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda8 : bv 32 := 0x01050833.
Lemma F_1dda8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x414)%Z) : word) = Some W_1dda8.
Proof. vm_refl. Qed.
Lemma D_1dda8 : decode_any W_1dda8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddac : bv 32 := 0x00082803.
Lemma F_1ddac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x418)%Z) : word) = Some W_1ddac.
Proof. vm_refl. Qed.
Lemma D_1ddac : decode_any W_1ddac = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb0 : bv 32 := 0x0087571b.
Lemma F_1ddb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x41c)%Z) : word) = Some W_1ddb0.
Proof. vm_refl. Qed.
Lemma D_1ddb0 : decode_any W_1ddb0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb4 : bv 32 := 0x01074733.
Lemma F_1ddb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x420)%Z) : word) = Some W_1ddb4.
Proof. vm_refl. Qed.
Lemma D_1ddb4 : decode_any W_1ddb4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb8 : bv 32 := 0x0ff77813.
Lemma F_1ddb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x424)%Z) : word) = Some W_1ddb8.
Proof. vm_refl. Qed.
Lemma D_1ddb8 : decode_any W_1ddb8 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddbc : bv 32 := 0x00281813.
Lemma F_1ddbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x428)%Z) : word) = Some W_1ddbc.
Proof. vm_refl. Qed.
Lemma D_1ddbc : decode_any W_1ddbc = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc0 : bv 32 := 0x01050833.
Lemma F_1ddc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x42c)%Z) : word) = Some W_1ddc0.
Proof. vm_refl. Qed.
Lemma D_1ddc0 : decode_any W_1ddc0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc4 : bv 32 := 0x00082803.
Lemma F_1ddc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x430)%Z) : word) = Some W_1ddc4.
Proof. vm_refl. Qed.
Lemma D_1ddc4 : decode_any W_1ddc4 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc8 : bv 32 := 0x0087571b.
Lemma F_1ddc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x434)%Z) : word) = Some W_1ddc8.
Proof. vm_refl. Qed.
Lemma D_1ddc8 : decode_any W_1ddc8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddcc : bv 32 := 0x01074733.
Lemma F_1ddcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x438)%Z) : word) = Some W_1ddcc.
Proof. vm_refl. Qed.
Lemma D_1ddcc : decode_any W_1ddcc = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd0 : bv 32 := 0x0ff77813.
Lemma F_1ddd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x43c)%Z) : word) = Some W_1ddd0.
Proof. vm_refl. Qed.
Lemma D_1ddd0 : decode_any W_1ddd0 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd4 : bv 32 := 0x00281813.
Lemma F_1ddd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x440)%Z) : word) = Some W_1ddd4.
Proof. vm_refl. Qed.
Lemma D_1ddd4 : decode_any W_1ddd4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd8 : bv 32 := 0x01050833.
Lemma F_1ddd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x444)%Z) : word) = Some W_1ddd8.
Proof. vm_refl. Qed.
Lemma D_1ddd8 : decode_any W_1ddd8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dddc : bv 32 := 0x00082803.
Lemma F_1dddc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x448)%Z) : word) = Some W_1dddc.
Proof. vm_refl. Qed.
Lemma D_1dddc : decode_any W_1dddc = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde0 : bv 32 := 0x0105a883.
Lemma F_1dde0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x44c)%Z) : word) = Some W_1dde0.
Proof. vm_refl. Qed.
Lemma D_1dde0 : decode_any W_1dde0 = Some (Load SZ4 true 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde4 : bv 32 := 0x0087571b.
Lemma F_1dde4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x450)%Z) : word) = Some W_1dde4.
Proof. vm_refl. Qed.
Lemma D_1dde4 : decode_any W_1dde4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde8 : bv 32 := 0x01074733.
Lemma F_1dde8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x454)%Z) : word) = Some W_1dde8.
Proof. vm_refl. Qed.
Lemma D_1dde8 : decode_any W_1dde8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddec : bv 32 := 0x0ff77813.
Lemma F_1ddec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x458)%Z) : word) = Some W_1ddec.
Proof. vm_refl. Qed.
Lemma D_1ddec : decode_any W_1ddec = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf0 : bv 32 := 0x00281813.
Lemma F_1ddf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x45c)%Z) : word) = Some W_1ddf0.
Proof. vm_refl. Qed.
Lemma D_1ddf0 : decode_any W_1ddf0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf4 : bv 32 := 0x01050833.
Lemma F_1ddf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x460)%Z) : word) = Some W_1ddf4.
Proof. vm_refl. Qed.
Lemma D_1ddf4 : decode_any W_1ddf4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf8 : bv 32 := 0x00082803.
Lemma F_1ddf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x464)%Z) : word) = Some W_1ddf8.
Proof. vm_refl. Qed.
Lemma D_1ddf8 : decode_any W_1ddf8 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddfc : bv 32 := 0x0117c7b3.
Lemma F_1ddfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x468)%Z) : word) = Some W_1ddfc.
Proof. vm_refl. Qed.
Lemma D_1ddfc : decode_any W_1ddfc = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de00 : bv 32 := 0x0087571b.
Lemma F_1de00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x46c)%Z) : word) = Some W_1de00.
Proof. vm_refl. Qed.
Lemma D_1de00 : decode_any W_1de00 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de04 : bv 32 := 0x00e7c733.
Lemma F_1de04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x470)%Z) : word) = Some W_1de04.
Proof. vm_refl. Qed.
Lemma D_1de04 : decode_any W_1de04 = Some (Op ALU_XOR 14 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de08 : bv 32 := 0x00e84733.
Lemma F_1de08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x474)%Z) : word) = Some W_1de08.
Proof. vm_refl. Qed.
Lemma D_1de08 : decode_any W_1de08 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de0c : bv 32 := 0x0ff77793.
Lemma F_1de0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x478)%Z) : word) = Some W_1de0c.
Proof. vm_refl. Qed.
Lemma D_1de0c : decode_any W_1de0c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de10 : bv 32 := 0x00279793.
Lemma F_1de10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x47c)%Z) : word) = Some W_1de10.
Proof. vm_refl. Qed.
Lemma D_1de10 : decode_any W_1de10 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de14 : bv 32 := 0x00f507b3.
Lemma F_1de14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x480)%Z) : word) = Some W_1de14.
Proof. vm_refl. Qed.
Lemma D_1de14 : decode_any W_1de14 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de18 : bv 32 := 0x0007a783.
Lemma F_1de18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x484)%Z) : word) = Some W_1de18.
Proof. vm_refl. Qed.
Lemma D_1de18 : decode_any W_1de18 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de1c : bv 32 := 0x0087571b.
Lemma F_1de1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x488)%Z) : word) = Some W_1de1c.
Proof. vm_refl. Qed.
Lemma D_1de1c : decode_any W_1de1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de20 : bv 32 := 0x00f74733.
Lemma F_1de20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x48c)%Z) : word) = Some W_1de20.
Proof. vm_refl. Qed.
Lemma D_1de20 : decode_any W_1de20 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de24 : bv 32 := 0x0ff77793.
Lemma F_1de24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x490)%Z) : word) = Some W_1de24.
Proof. vm_refl. Qed.
Lemma D_1de24 : decode_any W_1de24 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de28 : bv 32 := 0x00279793.
Lemma F_1de28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x494)%Z) : word) = Some W_1de28.
Proof. vm_refl. Qed.
Lemma D_1de28 : decode_any W_1de28 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de2c : bv 32 := 0x00f507b3.
Lemma F_1de2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x498)%Z) : word) = Some W_1de2c.
Proof. vm_refl. Qed.
Lemma D_1de2c : decode_any W_1de2c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de30 : bv 32 := 0x0007a783.
Lemma F_1de30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x49c)%Z) : word) = Some W_1de30.
Proof. vm_refl. Qed.
Lemma D_1de30 : decode_any W_1de30 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de34 : bv 32 := 0x0087571b.
Lemma F_1de34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a0)%Z) : word) = Some W_1de34.
Proof. vm_refl. Qed.
Lemma D_1de34 : decode_any W_1de34 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de38 : bv 32 := 0x00f74733.
Lemma F_1de38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a4)%Z) : word) = Some W_1de38.
Proof. vm_refl. Qed.
Lemma D_1de38 : decode_any W_1de38 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de3c : bv 32 := 0x0ff77793.
Lemma F_1de3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a8)%Z) : word) = Some W_1de3c.
Proof. vm_refl. Qed.
Lemma D_1de3c : decode_any W_1de3c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de40 : bv 32 := 0x00279793.
Lemma F_1de40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4ac)%Z) : word) = Some W_1de40.
Proof. vm_refl. Qed.
Lemma D_1de40 : decode_any W_1de40 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de44 : bv 32 := 0x00f507b3.
Lemma F_1de44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b0)%Z) : word) = Some W_1de44.
Proof. vm_refl. Qed.
Lemma D_1de44 : decode_any W_1de44 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de48 : bv 32 := 0x0007a783.
Lemma F_1de48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b4)%Z) : word) = Some W_1de48.
Proof. vm_refl. Qed.
Lemma D_1de48 : decode_any W_1de48 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de4c : bv 32 := 0x0087571b.
Lemma F_1de4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b8)%Z) : word) = Some W_1de4c.
Proof. vm_refl. Qed.
Lemma D_1de4c : decode_any W_1de4c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de50 : bv 32 := 0x00f74733.
Lemma F_1de50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4bc)%Z) : word) = Some W_1de50.
Proof. vm_refl. Qed.
Lemma D_1de50 : decode_any W_1de50 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de54 : bv 32 := 0x0ff77793.
Lemma F_1de54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c0)%Z) : word) = Some W_1de54.
Proof. vm_refl. Qed.
Lemma D_1de54 : decode_any W_1de54 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de58 : bv 32 := 0x00279793.
Lemma F_1de58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c4)%Z) : word) = Some W_1de58.
Proof. vm_refl. Qed.
Lemma D_1de58 : decode_any W_1de58 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de5c : bv 32 := 0x00f507b3.
Lemma F_1de5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c8)%Z) : word) = Some W_1de5c.
Proof. vm_refl. Qed.
Lemma D_1de5c : decode_any W_1de5c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de60 : bv 32 := 0x0007e783.
Lemma F_1de60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4cc)%Z) : word) = Some W_1de60.
Proof. vm_refl. Qed.
Lemma D_1de60 : decode_any W_1de60 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de64 : bv 32 := 0x00c68633.
Lemma F_1de64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d0)%Z) : word) = Some W_1de64.
Proof. vm_refl. Qed.
Lemma D_1de64 : decode_any W_1de64 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de68 : bv 32 := 0x0087571b.
Lemma F_1de68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d4)%Z) : word) = Some W_1de68.
Proof. vm_refl. Qed.
Lemma D_1de68 : decode_any W_1de68 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de6c : bv 32 := 0x00f74733.
Lemma F_1de6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d8)%Z) : word) = Some W_1de6c.
Proof. vm_refl. Qed.
Lemma D_1de6c : decode_any W_1de6c = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de70 : bv 32 := 0x01458593.
Lemma F_1de70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4dc)%Z) : word) = Some W_1de70.
Proof. vm_refl. Qed.
Lemma D_1de70 : decode_any W_1de70 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de74 : bv 32 := 0x00800793.
Lemma F_1de74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e0)%Z) : word) = Some W_1de74.
Proof. vm_refl. Qed.
Lemma D_1de74 : decode_any W_1de74 = Some (OpImm ALU_ADD 15 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de78 : bv 32 := 0xfff00693.
Lemma F_1de78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e4)%Z) : word) = Some W_1de78.
Proof. vm_refl. Qed.
Lemma D_1de78 : decode_any W_1de78 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de7c : bv 32 := 0x10f66a63.
Lemma F_1de7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e8)%Z) : word) = Some W_1de7c.
Proof. vm_refl. Qed.
Lemma D_1de7c : decode_any W_1de7c = Some (Branch BC_LTU 12 15 276, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de80 : bv 32 := 0x00700793.
Lemma F_1de80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4ec)%Z) : word) = Some W_1de80.
Proof. vm_refl. Qed.
Lemma D_1de80 : decode_any W_1de80 = Some (OpImm ALU_ADD 15 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de84 : bv 32 := 0x0005c803.
Lemma F_1de84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) = Some W_1de84.
Proof. vm_refl. Qed.
Lemma D_1de84 : decode_any W_1de84 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de88 : bv 32 := 0x0015c883.
Lemma F_1de88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f4)%Z) : word) = Some W_1de88.
Proof. vm_refl. Qed.
Lemma D_1de88 : decode_any W_1de88 = Some (Load SZ1 false 17 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de8c : bv 32 := 0x0025c283.
Lemma F_1de8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f8)%Z) : word) = Some W_1de8c.
Proof. vm_refl. Qed.
Lemma D_1de8c : decode_any W_1de8c = Some (Load SZ1 false 5 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de90 : bv 32 := 0x0035c303.
Lemma F_1de90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4fc)%Z) : word) = Some W_1de90.
Proof. vm_refl. Qed.
Lemma D_1de90 : decode_any W_1de90 = Some (Load SZ1 false 6 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de94 : bv 32 := 0x00e84833.
Lemma F_1de94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x500)%Z) : word) = Some W_1de94.
Proof. vm_refl. Qed.
Lemma D_1de94 : decode_any W_1de94 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de98 : bv 32 := 0x0ff87813.
Lemma F_1de98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x504)%Z) : word) = Some W_1de98.
Proof. vm_refl. Qed.
Lemma D_1de98 : decode_any W_1de98 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de9c : bv 32 := 0x00281813.
Lemma F_1de9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x508)%Z) : word) = Some W_1de9c.
Proof. vm_refl. Qed.
Lemma D_1de9c : decode_any W_1de9c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea0 : bv 32 := 0x01050833.
Lemma F_1dea0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x50c)%Z) : word) = Some W_1dea0.
Proof. vm_refl. Qed.
Lemma D_1dea0 : decode_any W_1dea0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea4 : bv 32 := 0x00086803.
Lemma F_1dea4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x510)%Z) : word) = Some W_1dea4.
Proof. vm_refl. Qed.
Lemma D_1dea4 : decode_any W_1dea4 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea8 : bv 32 := 0x00875713.
Lemma F_1dea8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x514)%Z) : word) = Some W_1dea8.
Proof. vm_refl. Qed.
Lemma D_1dea8 : decode_any W_1dea8 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deac : bv 32 := 0x01074733.
Lemma F_1deac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x518)%Z) : word) = Some W_1deac.
Proof. vm_refl. Qed.
Lemma D_1deac : decode_any W_1deac = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb0 : bv 32 := 0x00e8c833.
Lemma F_1deb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x51c)%Z) : word) = Some W_1deb0.
Proof. vm_refl. Qed.
Lemma D_1deb0 : decode_any W_1deb0 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb4 : bv 32 := 0x0ff87813.
Lemma F_1deb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x520)%Z) : word) = Some W_1deb4.
Proof. vm_refl. Qed.
Lemma D_1deb4 : decode_any W_1deb4 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb8 : bv 32 := 0x00281813.
Lemma F_1deb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x524)%Z) : word) = Some W_1deb8.
Proof. vm_refl. Qed.
Lemma D_1deb8 : decode_any W_1deb8 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1debc : bv 32 := 0x01050833.
Lemma F_1debc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x528)%Z) : word) = Some W_1debc.
Proof. vm_refl. Qed.
Lemma D_1debc : decode_any W_1debc = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec0 : bv 32 := 0x00086803.
Lemma F_1dec0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x52c)%Z) : word) = Some W_1dec0.
Proof. vm_refl. Qed.
Lemma D_1dec0 : decode_any W_1dec0 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec4 : bv 32 := 0x00875713.
Lemma F_1dec4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x530)%Z) : word) = Some W_1dec4.
Proof. vm_refl. Qed.
Lemma D_1dec4 : decode_any W_1dec4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec8 : bv 32 := 0x01074733.
Lemma F_1dec8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x534)%Z) : word) = Some W_1dec8.
Proof. vm_refl. Qed.
Lemma D_1dec8 : decode_any W_1dec8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1decc : bv 32 := 0x00e2c833.
Lemma F_1decc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x538)%Z) : word) = Some W_1decc.
Proof. vm_refl. Qed.
Lemma D_1decc : decode_any W_1decc = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded0 : bv 32 := 0x0ff87813.
Lemma F_1ded0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x53c)%Z) : word) = Some W_1ded0.
Proof. vm_refl. Qed.
Lemma D_1ded0 : decode_any W_1ded0 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded4 : bv 32 := 0x00281813.
Lemma F_1ded4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x540)%Z) : word) = Some W_1ded4.
Proof. vm_refl. Qed.
Lemma D_1ded4 : decode_any W_1ded4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded8 : bv 32 := 0x01050833.
Lemma F_1ded8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x544)%Z) : word) = Some W_1ded8.
Proof. vm_refl. Qed.
Lemma D_1ded8 : decode_any W_1ded8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dedc : bv 32 := 0x00086803.
Lemma F_1dedc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x548)%Z) : word) = Some W_1dedc.
Proof. vm_refl. Qed.
Lemma D_1dedc : decode_any W_1dedc = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee0 : bv 32 := 0x00875713.
Lemma F_1dee0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x54c)%Z) : word) = Some W_1dee0.
Proof. vm_refl. Qed.
Lemma D_1dee0 : decode_any W_1dee0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee4 : bv 32 := 0x01074733.
Lemma F_1dee4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x550)%Z) : word) = Some W_1dee4.
Proof. vm_refl. Qed.
Lemma D_1dee4 : decode_any W_1dee4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee8 : bv 32 := 0x00e34833.
Lemma F_1dee8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x554)%Z) : word) = Some W_1dee8.
Proof. vm_refl. Qed.
Lemma D_1dee8 : decode_any W_1dee8 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deec : bv 32 := 0x0ff87813.
Lemma F_1deec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x558)%Z) : word) = Some W_1deec.
Proof. vm_refl. Qed.
Lemma D_1deec : decode_any W_1deec = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def0 : bv 32 := 0x00281813.
Lemma F_1def0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x55c)%Z) : word) = Some W_1def0.
Proof. vm_refl. Qed.
Lemma D_1def0 : decode_any W_1def0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def4 : bv 32 := 0x01050833.
Lemma F_1def4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x560)%Z) : word) = Some W_1def4.
Proof. vm_refl. Qed.
Lemma D_1def4 : decode_any W_1def4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def8 : bv 32 := 0x00086803.
Lemma F_1def8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x564)%Z) : word) = Some W_1def8.
Proof. vm_refl. Qed.
Lemma D_1def8 : decode_any W_1def8 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1defc : bv 32 := 0x00875713.
Lemma F_1defc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x568)%Z) : word) = Some W_1defc.
Proof. vm_refl. Qed.
Lemma D_1defc : decode_any W_1defc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df00 : bv 32 := 0x01074733.
Lemma F_1df00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x56c)%Z) : word) = Some W_1df00.
Proof. vm_refl. Qed.
Lemma D_1df00 : decode_any W_1df00 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df04 : bv 32 := 0x0045c803.
Lemma F_1df04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x570)%Z) : word) = Some W_1df04.
Proof. vm_refl. Qed.
Lemma D_1df04 : decode_any W_1df04 = Some (Load SZ1 false 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df08 : bv 32 := 0x0055c883.
Lemma F_1df08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x574)%Z) : word) = Some W_1df08.
Proof. vm_refl. Qed.
Lemma D_1df08 : decode_any W_1df08 = Some (Load SZ1 false 17 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df0c : bv 32 := 0x0065c283.
Lemma F_1df0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x578)%Z) : word) = Some W_1df0c.
Proof. vm_refl. Qed.
Lemma D_1df0c : decode_any W_1df0c = Some (Load SZ1 false 5 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df10 : bv 32 := 0x0075c303.
Lemma F_1df10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x57c)%Z) : word) = Some W_1df10.
Proof. vm_refl. Qed.
Lemma D_1df10 : decode_any W_1df10 = Some (Load SZ1 false 6 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df14 : bv 32 := 0x00e84833.
Lemma F_1df14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x580)%Z) : word) = Some W_1df14.
Proof. vm_refl. Qed.
Lemma D_1df14 : decode_any W_1df14 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df18 : bv 32 := 0x0ff87813.
Lemma F_1df18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x584)%Z) : word) = Some W_1df18.
Proof. vm_refl. Qed.
Lemma D_1df18 : decode_any W_1df18 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df1c : bv 32 := 0x00281813.
Lemma F_1df1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x588)%Z) : word) = Some W_1df1c.
Proof. vm_refl. Qed.
Lemma D_1df1c : decode_any W_1df1c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df20 : bv 32 := 0x01050833.
Lemma F_1df20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x58c)%Z) : word) = Some W_1df20.
Proof. vm_refl. Qed.
Lemma D_1df20 : decode_any W_1df20 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df24 : bv 32 := 0x00086803.
Lemma F_1df24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x590)%Z) : word) = Some W_1df24.
Proof. vm_refl. Qed.
Lemma D_1df24 : decode_any W_1df24 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df28 : bv 32 := 0x00875713.
Lemma F_1df28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x594)%Z) : word) = Some W_1df28.
Proof. vm_refl. Qed.
Lemma D_1df28 : decode_any W_1df28 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df2c : bv 32 := 0x01074733.
Lemma F_1df2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x598)%Z) : word) = Some W_1df2c.
Proof. vm_refl. Qed.
Lemma D_1df2c : decode_any W_1df2c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df30 : bv 32 := 0x00e8c833.
Lemma F_1df30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x59c)%Z) : word) = Some W_1df30.
Proof. vm_refl. Qed.
Lemma D_1df30 : decode_any W_1df30 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df34 : bv 32 := 0x0ff87813.
Lemma F_1df34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a0)%Z) : word) = Some W_1df34.
Proof. vm_refl. Qed.
Lemma D_1df34 : decode_any W_1df34 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df38 : bv 32 := 0x00281813.
Lemma F_1df38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a4)%Z) : word) = Some W_1df38.
Proof. vm_refl. Qed.
Lemma D_1df38 : decode_any W_1df38 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df3c : bv 32 := 0x01050833.
Lemma F_1df3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a8)%Z) : word) = Some W_1df3c.
Proof. vm_refl. Qed.
Lemma D_1df3c : decode_any W_1df3c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df40 : bv 32 := 0x00086803.
Lemma F_1df40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5ac)%Z) : word) = Some W_1df40.
Proof. vm_refl. Qed.
Lemma D_1df40 : decode_any W_1df40 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df44 : bv 32 := 0x00875713.
Lemma F_1df44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b0)%Z) : word) = Some W_1df44.
Proof. vm_refl. Qed.
Lemma D_1df44 : decode_any W_1df44 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df48 : bv 32 := 0x01074733.
Lemma F_1df48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b4)%Z) : word) = Some W_1df48.
Proof. vm_refl. Qed.
Lemma D_1df48 : decode_any W_1df48 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df4c : bv 32 := 0x00e2c833.
Lemma F_1df4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b8)%Z) : word) = Some W_1df4c.
Proof. vm_refl. Qed.
Lemma D_1df4c : decode_any W_1df4c = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df50 : bv 32 := 0x0ff87813.
Lemma F_1df50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5bc)%Z) : word) = Some W_1df50.
Proof. vm_refl. Qed.
Lemma D_1df50 : decode_any W_1df50 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df54 : bv 32 := 0x00281813.
Lemma F_1df54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c0)%Z) : word) = Some W_1df54.
Proof. vm_refl. Qed.
Lemma D_1df54 : decode_any W_1df54 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df58 : bv 32 := 0x01050833.
Lemma F_1df58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c4)%Z) : word) = Some W_1df58.
Proof. vm_refl. Qed.
Lemma D_1df58 : decode_any W_1df58 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df5c : bv 32 := 0x00086803.
Lemma F_1df5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c8)%Z) : word) = Some W_1df5c.
Proof. vm_refl. Qed.
Lemma D_1df5c : decode_any W_1df5c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df60 : bv 32 := 0x00875713.
Lemma F_1df60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5cc)%Z) : word) = Some W_1df60.
Proof. vm_refl. Qed.
Lemma D_1df60 : decode_any W_1df60 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df64 : bv 32 := 0x01074733.
Lemma F_1df64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d0)%Z) : word) = Some W_1df64.
Proof. vm_refl. Qed.
Lemma D_1df64 : decode_any W_1df64 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df68 : bv 32 := 0x00e34833.
Lemma F_1df68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d4)%Z) : word) = Some W_1df68.
Proof. vm_refl. Qed.
Lemma D_1df68 : decode_any W_1df68 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df6c : bv 32 := 0x0ff87813.
Lemma F_1df6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d8)%Z) : word) = Some W_1df6c.
Proof. vm_refl. Qed.
Lemma D_1df6c : decode_any W_1df6c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df70 : bv 32 := 0x00281813.
Lemma F_1df70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5dc)%Z) : word) = Some W_1df70.
Proof. vm_refl. Qed.
Lemma D_1df70 : decode_any W_1df70 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df74 : bv 32 := 0x01050833.
Lemma F_1df74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e0)%Z) : word) = Some W_1df74.
Proof. vm_refl. Qed.
Lemma D_1df74 : decode_any W_1df74 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df78 : bv 32 := 0x00086803.
Lemma F_1df78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e4)%Z) : word) = Some W_1df78.
Proof. vm_refl. Qed.
Lemma D_1df78 : decode_any W_1df78 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df7c : bv 32 := 0xff860613.
Lemma F_1df7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e8)%Z) : word) = Some W_1df7c.
Proof. vm_refl. Qed.
Lemma D_1df7c : decode_any W_1df7c = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df80 : bv 32 := 0x00875713.
Lemma F_1df80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5ec)%Z) : word) = Some W_1df80.
Proof. vm_refl. Qed.
Lemma D_1df80 : decode_any W_1df80 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df84 : bv 32 := 0x00858593.
Lemma F_1df84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f0)%Z) : word) = Some W_1df84.
Proof. vm_refl. Qed.
Lemma D_1df84 : decode_any W_1df84 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df88 : bv 32 := 0x01074733.
Lemma F_1df88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f4)%Z) : word) = Some W_1df88.
Proof. vm_refl. Qed.
Lemma D_1df88 : decode_any W_1df88 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df8c : bv 32 := 0xeec7ece3.
Lemma F_1df8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f8)%Z) : word) = Some W_1df8c.
Proof. vm_refl. Qed.
Lemma D_1df8c : decode_any W_1df8c = Some (Branch BC_LTU 15 12 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df90 : bv 32 := 0x0206d693.
Lemma F_1df90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5fc)%Z) : word) = Some W_1df90.
Proof. vm_refl. Qed.
Lemma D_1df90 : decode_any W_1df90 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df94 : bv 32 := 0x02060a63.
Lemma F_1df94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x600)%Z) : word) = Some W_1df94.
Proof. vm_refl. Qed.
Lemma D_1df94 : decode_any W_1df94 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df98 : bv 32 := 0x00c58633.
Lemma F_1df98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x604)%Z) : word) = Some W_1df98.
Proof. vm_refl. Qed.
Lemma D_1df98 : decode_any W_1df98 = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df9c : bv 32 := 0x0005c783.
Lemma F_1df9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x608)%Z) : word) = Some W_1df9c.
Proof. vm_refl. Qed.
Lemma D_1df9c : decode_any W_1df9c = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa0 : bv 32 := 0x00e7c7b3.
Lemma F_1dfa0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x60c)%Z) : word) = Some W_1dfa0.
Proof. vm_refl. Qed.
Lemma D_1dfa0 : decode_any W_1dfa0 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa4 : bv 32 := 0x0ff7f793.
Lemma F_1dfa4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x610)%Z) : word) = Some W_1dfa4.
Proof. vm_refl. Qed.
Lemma D_1dfa4 : decode_any W_1dfa4 = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa8 : bv 32 := 0x00279793.
Lemma F_1dfa8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x614)%Z) : word) = Some W_1dfa8.
Proof. vm_refl. Qed.
Lemma D_1dfa8 : decode_any W_1dfa8 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfac : bv 32 := 0x00f507b3.
Lemma F_1dfac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x618)%Z) : word) = Some W_1dfac.
Proof. vm_refl. Qed.
Lemma D_1dfac : decode_any W_1dfac = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb0 : bv 32 := 0x0007e783.
Lemma F_1dfb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x61c)%Z) : word) = Some W_1dfb0.
Proof. vm_refl. Qed.
Lemma D_1dfb0 : decode_any W_1dfb0 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb4 : bv 32 := 0x00875713.
Lemma F_1dfb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x620)%Z) : word) = Some W_1dfb4.
Proof. vm_refl. Qed.
Lemma D_1dfb4 : decode_any W_1dfb4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb8 : bv 32 := 0x00158813.
Lemma F_1dfb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x624)%Z) : word) = Some W_1dfb8.
Proof. vm_refl. Qed.
Lemma D_1dfb8 : decode_any W_1dfb8 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfbc : bv 32 := 0x00f74733.
Lemma F_1dfbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x628)%Z) : word) = Some W_1dfbc.
Proof. vm_refl. Qed.
Lemma D_1dfbc : decode_any W_1dfbc = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc0 : bv 32 := 0x00080593.
Lemma F_1dfc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x62c)%Z) : word) = Some W_1dfc0.
Proof. vm_refl. Qed.
Lemma D_1dfc0 : decode_any W_1dfc0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc4 : bv 32 := 0xfcc81ce3.
Lemma F_1dfc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x630)%Z) : word) = Some W_1dfc4.
Proof. vm_refl. Qed.
Lemma D_1dfc4 : decode_any W_1dfc4 = Some (Branch BC_NE 16 12 8152, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc8 : bv 32 := 0x00d74533.
Lemma F_1dfc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x634)%Z) : word) = Some W_1dfc8.
Proof. vm_refl. Qed.
Lemma D_1dfc8 : decode_any W_1dfc8 = Some (Op ALU_XOR 10 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfcc : bv 32 := 0x04813403.
Lemma F_1dfcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x638)%Z) : word) = Some W_1dfcc.
Proof. vm_refl. Qed.
Lemma D_1dfcc : decode_any W_1dfcc = Some (Load SZ8 true 8 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd0 : bv 32 := 0x04013483.
Lemma F_1dfd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x63c)%Z) : word) = Some W_1dfd0.
Proof. vm_refl. Qed.
Lemma D_1dfd0 : decode_any W_1dfd0 = Some (Load SZ8 true 9 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd4 : bv 32 := 0x03813903.
Lemma F_1dfd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x640)%Z) : word) = Some W_1dfd4.
Proof. vm_refl. Qed.
Lemma D_1dfd4 : decode_any W_1dfd4 = Some (Load SZ8 true 18 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd8 : bv 32 := 0x03013983.
Lemma F_1dfd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x644)%Z) : word) = Some W_1dfd8.
Proof. vm_refl. Qed.
Lemma D_1dfd8 : decode_any W_1dfd8 = Some (Load SZ8 true 19 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfdc : bv 32 := 0x02813a03.
Lemma F_1dfdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x648)%Z) : word) = Some W_1dfdc.
Proof. vm_refl. Qed.
Lemma D_1dfdc : decode_any W_1dfdc = Some (Load SZ8 true 20 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe0 : bv 32 := 0x02013a83.
Lemma F_1dfe0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x64c)%Z) : word) = Some W_1dfe0.
Proof. vm_refl. Qed.
Lemma D_1dfe0 : decode_any W_1dfe0 = Some (Load SZ8 true 21 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe4 : bv 32 := 0x01813b03.
Lemma F_1dfe4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x650)%Z) : word) = Some W_1dfe4.
Proof. vm_refl. Qed.
Lemma D_1dfe4 : decode_any W_1dfe4 = Some (Load SZ8 true 22 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe8 : bv 32 := 0x01013b83.
Lemma F_1dfe8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x654)%Z) : word) = Some W_1dfe8.
Proof. vm_refl. Qed.
Lemma D_1dfe8 : decode_any W_1dfe8 = Some (Load SZ8 true 23 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfec : bv 32 := 0x00813c03.
Lemma F_1dfec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x658)%Z) : word) = Some W_1dfec.
Proof. vm_refl. Qed.
Lemma D_1dfec : decode_any W_1dfec = Some (Load SZ8 true 24 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff0 : bv 32 := 0x05010113.
Lemma F_1dff0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x65c)%Z) : word) = Some W_1dff0.
Proof. vm_refl. Qed.
Lemma D_1dff0 : decode_any W_1dff0 = Some (OpImm ALU_ADD 2 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff4 : bv 32 := 0x00008067.
Lemma F_1dff4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x660)%Z) : word) = Some W_1dff4.
Proof. vm_refl. Qed.
Lemma D_1dff4 : decode_any W_1dff4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff8 : bv 32 := 0x02061613.
Lemma F_1dff8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr Symbols.Plain.s_crc32) : word) = Some W_1dff8.
Proof. vm_refl. Qed.
Lemma D_1dff8 : decode_any W_1dff8 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dffc : bv 32 := 0x02065613.
Lemma F_1dffc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32 + 0x4)%Z) : word) = Some W_1dffc.
Proof. vm_refl. Qed.
Lemma D_1dffc : decode_any W_1dffc = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1e000 : bv 32 := 0x995ff06f.
Lemma F_1e000 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32 + 0x8)%Z) : word) = Some W_1e000.
Proof. vm_refl. Qed.
Lemma D_1e000 : decode_any W_1e000 = Some (Jal 0 2095508, 4%Z).
Proof. vm_refl. Qed.
