(* mmap-port CkWCode (CK_P): checksum_fuzzer's S0Fuzz_code moved to the dsl's plain image by                  , then to set 17 by                    ; do not edit by hand. *)
(* wordcache_fix: moved to the new link (          ): fact pcs by the MAP, words re-read from the new ELF *)
(*                      (      G10, r2): the words are the r2 image's (       rs2); the decoded instructions are now Rocq's own
   decode_any of each r2 word (vm_compute over all 722 words): 10 differed from the 11-15 text, all pc-relative data references
   (auipc / addi / ld immediates): D_1d9d4, D_1da64, D_1da6c, D_1d2d8, D_1d2e4, D_1d33c, D_1d350, D_1d594, D_1d604, D_1d61c.
   The zlib-1.4 family (NW_ / NF_ / ND_) still had 11-15 words at 4 pcs: their words are now re-read from the r2 image at
   the fact's symbol plus offset (Rocq's fetch_word over all 859 fetch facts) and their decodes re-derived: NW/ND_1d840,
   NW/ND_1d848, NW/ND_1d984, NW/ND_1d988 (auipc + addi pairs). Every other word and decode matched the r2 image.
   symaddr arguments carry %Z (the bv_scope rule, the     's        word).
         all 859 words W_ / NW_ equal the words          's generator takes at the same symbol plus offset from the pinned
   r2 plain twin (           md5                                 , its fn_halves / word over these (fn, off) pairs; check
   tool                              859 same, 0 differ). The words stay in hex (    ); their lines are listed in
                           as RISC-V instruction words, not addresses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_1d994 : bv 32 := 0x2a058463.
Lemma F_1d994 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x0)%Z)) : word) = Some W_1d994.
Proof. vm_refl. Qed.
Lemma D_1d994 : decode_any W_1d994 = Some (Branch BC_EQ 11 0 680, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d998 : bv 32 := 0xfb010113.
Lemma F_1d998 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4)%Z)) : word) = Some W_1d998.
Proof. vm_refl. Qed.
Lemma D_1d998 : decode_any W_1d998 = Some (OpImm ALU_ADD 2 2 4016, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d99c : bv 32 := 0x04813423.
Lemma F_1d99c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x8)%Z)) : word) = Some W_1d99c.
Proof. vm_refl. Qed.
Lemma D_1d99c : decode_any W_1d99c = Some (Store SZ8 2 8 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a0 : bv 32 := 0x04913023.
Lemma F_1d9a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xc)%Z)) : word) = Some W_1d9a0.
Proof. vm_refl. Qed.
Lemma D_1d9a0 : decode_any W_1d9a0 = Some (Store SZ8 2 9 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a4 : bv 32 := 0x03213c23.
Lemma F_1d9a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x10)%Z)) : word) = Some W_1d9a4.
Proof. vm_refl. Qed.
Lemma D_1d9a4 : decode_any W_1d9a4 = Some (Store SZ8 2 18 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9a8 : bv 32 := 0x03313823.
Lemma F_1d9a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x14)%Z)) : word) = Some W_1d9a8.
Proof. vm_refl. Qed.
Lemma D_1d9a8 : decode_any W_1d9a8 = Some (Store SZ8 2 19 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9ac : bv 32 := 0x03413423.
Lemma F_1d9ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x18)%Z)) : word) = Some W_1d9ac.
Proof. vm_refl. Qed.
Lemma D_1d9ac : decode_any W_1d9ac = Some (Store SZ8 2 20 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b0 : bv 32 := 0x03513023.
Lemma F_1d9b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1c)%Z)) : word) = Some W_1d9b0.
Proof. vm_refl. Qed.
Lemma D_1d9b0 : decode_any W_1d9b0 = Some (Store SZ8 2 21 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b4 : bv 32 := 0x01613c23.
Lemma F_1d9b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x20)%Z)) : word) = Some W_1d9b4.
Proof. vm_refl. Qed.
Lemma D_1d9b4 : decode_any W_1d9b4 = Some (Store SZ8 2 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9b8 : bv 32 := 0x01713823.
Lemma F_1d9b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x24)%Z)) : word) = Some W_1d9b8.
Proof. vm_refl. Qed.
Lemma D_1d9b8 : decode_any W_1d9b8 = Some (Store SZ8 2 23 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9bc : bv 32 := 0x01813423.
Lemma F_1d9bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x28)%Z)) : word) = Some W_1d9bc.
Proof. vm_refl. Qed.
Lemma D_1d9bc : decode_any W_1d9bc = Some (Store SZ8 2 24 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c0 : bv 32 := 0xfff54513.
Lemma F_1d9c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2c)%Z)) : word) = Some W_1d9c0.
Proof. vm_refl. Qed.
Lemma D_1d9c0 : decode_any W_1d9c0 = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c4 : bv 32 := 0x01700693.
Lemma F_1d9c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x30)%Z)) : word) = Some W_1d9c4.
Proof. vm_refl. Qed.
Lemma D_1d9c4 : decode_any W_1d9c4 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9c8 : bv 32 := 0xffff4797.
Lemma F_1d9c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x34)%Z)) : word) = Some W_1d9c8.
Proof. vm_refl. Qed.
Lemma D_1d9c8 : decode_any W_1d9c8 = Some (Auipc 15 1048564, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9cc : bv 32 := 0x02051513.
Lemma F_1d9cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x38)%Z)) : word) = Some W_1d9cc.
Proof. vm_refl. Qed.
Lemma D_1d9cc : decode_any W_1d9cc = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d0 : bv 32 := 0x02055713.
Lemma F_1d9d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3c)%Z)) : word) = Some W_1d9d0.
Proof. vm_refl. Qed.
Lemma D_1d9d0 : decode_any W_1d9d0 = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d4 : bv 32 := 0x68078513.
Lemma F_1d9d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x40)%Z)) : word) = Some W_1d9d4.
Proof. vm_refl. Qed.
Lemma D_1d9d4 : decode_any W_1d9d4 = Some (OpImm ALU_ADD 10 15 1664, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9d8 : bv 32 := 0x48d66e63.
Lemma F_1d9d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x44)%Z)) : word) = Some W_1d9d8.
Proof. vm_refl. Qed.
Lemma D_1d9d8 : decode_any W_1d9d8 = Some (Branch BC_LTU 12 13 1180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9dc : bv 32 := 0x0035f693.
Lemma F_1d9dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x48)%Z)) : word) = Some W_1d9dc.
Proof. vm_refl. Qed.
Lemma D_1d9dc : decode_any W_1d9dc = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e0 : bv 32 := 0x04068463.
Lemma F_1d9e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4c)%Z)) : word) = Some W_1d9e0.
Proof. vm_refl. Qed.
Lemma D_1d9e0 : decode_any W_1d9e0 = Some (Branch BC_EQ 13 0 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e4 : bv 32 := 0x00158693.
Lemma F_1d9e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x50)%Z)) : word) = Some W_1d9e4.
Proof. vm_refl. Qed.
Lemma D_1d9e4 : decode_any W_1d9e4 = Some (OpImm ALU_ADD 13 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9e8 : bv 32 := 0x00100793.
Lemma F_1d9e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x54)%Z)) : word) = Some W_1d9e8.
Proof. vm_refl. Qed.
Lemma D_1d9e8 : decode_any W_1d9e8 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9ec : bv 32 := 0x0005c803.
Lemma F_1d9ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x58)%Z)) : word) = Some W_1d9ec.
Proof. vm_refl. Qed.
Lemma D_1d9ec : decode_any W_1d9ec = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f0 : bv 32 := 0x00060893.
Lemma F_1d9f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5c)%Z)) : word) = Some W_1d9f0.
Proof. vm_refl. Qed.
Lemma D_1d9f0 : decode_any W_1d9f0 = Some (OpImm ALU_ADD 17 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f4 : bv 32 := 0x00e84633.
Lemma F_1d9f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x60)%Z)) : word) = Some W_1d9f4.
Proof. vm_refl. Qed.
Lemma D_1d9f4 : decode_any W_1d9f4 = Some (Op ALU_XOR 12 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9f8 : bv 32 := 0x0ff67613.
Lemma F_1d9f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x64)%Z)) : word) = Some W_1d9f8.
Proof. vm_refl. Qed.
Lemma D_1d9f8 : decode_any W_1d9f8 = Some (OpImm ALU_AND 12 12 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d9fc : bv 32 := 0x00261613.
Lemma F_1d9fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x68)%Z)) : word) = Some W_1d9fc.
Proof. vm_refl. Qed.
Lemma D_1d9fc : decode_any W_1d9fc = Some (ShiftImm ALU_SLL 12 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da00 : bv 32 := 0x00c50633.
Lemma F_1da00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x6c)%Z)) : word) = Some W_1da00.
Proof. vm_refl. Qed.
Lemma D_1da00 : decode_any W_1da00 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da04 : bv 32 := 0x00066803.
Lemma F_1da04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x70)%Z)) : word) = Some W_1da04.
Proof. vm_refl. Qed.
Lemma D_1da04 : decode_any W_1da04 = Some (Load SZ4 false 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da08 : bv 32 := 0xfff88613.
Lemma F_1da08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x74)%Z)) : word) = Some W_1da08.
Proof. vm_refl. Qed.
Lemma D_1da08 : decode_any W_1da08 = Some (OpImm ALU_ADD 12 17 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da0c : bv 32 := 0x00875713.
Lemma F_1da0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x78)%Z)) : word) = Some W_1da0c.
Proof. vm_refl. Qed.
Lemma D_1da0c : decode_any W_1da0c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da10 : bv 32 := 0x00158593.
Lemma F_1da10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x7c)%Z)) : word) = Some W_1da10.
Proof. vm_refl. Qed.
Lemma D_1da10 : decode_any W_1da10 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da14 : bv 32 := 0x01074733.
Lemma F_1da14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x80)%Z)) : word) = Some W_1da14.
Proof. vm_refl. Qed.
Lemma D_1da14 : decode_any W_1da14 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da18 : bv 32 := 0x00f88863.
Lemma F_1da18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x84)%Z)) : word) = Some W_1da18.
Proof. vm_refl. Qed.
Lemma D_1da18 : decode_any W_1da18 = Some (Branch BC_EQ 17 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da1c : bv 32 := 0x0036f813.
Lemma F_1da1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x88)%Z)) : word) = Some W_1da1c.
Proof. vm_refl. Qed.
Lemma D_1da1c : decode_any W_1da1c = Some (OpImm ALU_AND 16 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da20 : bv 32 := 0x00168693.
Lemma F_1da20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x8c)%Z)) : word) = Some W_1da20.
Proof. vm_refl. Qed.
Lemma D_1da20 : decode_any W_1da20 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da24 : bv 32 := 0xfc0814e3.
Lemma F_1da24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x90)%Z)) : word) = Some W_1da24.
Proof. vm_refl. Qed.
Lemma D_1da24 : decode_any W_1da24 = Some (Branch BC_NE 16 0 8136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da28 : bv 32 := 0xccccd6b7.
Lemma F_1da28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x94)%Z)) : word) = Some W_1da28.
Proof. vm_refl. Qed.
Lemma D_1da28 : decode_any W_1da28 = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da2c : bv 32 := 0xfec00793.
Lemma F_1da2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x98)%Z)) : word) = Some W_1da2c.
Proof. vm_refl. Qed.
Lemma D_1da2c : decode_any W_1da2c = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da30 : bv 32 := 0xccd6869b.
Lemma F_1da30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x9c)%Z)) : word) = Some W_1da30.
Proof. vm_refl. Qed.
Lemma D_1da30 : decode_any W_1da30 = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da34 : bv 32 := 0x02069813.
Lemma F_1da34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xa0)%Z)) : word) = Some W_1da34.
Proof. vm_refl. Qed.
Lemma D_1da34 : decode_any W_1da34 = Some (ShiftImm ALU_SLL 16 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da38 : bv 32 := 0x010686b3.
Lemma F_1da38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xa4)%Z)) : word) = Some W_1da38.
Proof. vm_refl. Qed.
Lemma D_1da38 : decode_any W_1da38 = Some (Op ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da3c : bv 32 := 0x02d636b3.
Lemma F_1da3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xa8)%Z)) : word) = Some W_1da3c.
Proof. vm_refl. Qed.
Lemma D_1da3c : decode_any W_1da3c = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da40 : bv 32 := 0x0046d313.
Lemma F_1da40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xac)%Z)) : word) = Some W_1da40.
Proof. vm_refl. Qed.
Lemma D_1da40 : decode_any W_1da40 = Some (ShiftImm ALU_SRL 6 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da44 : bv 32 := 0x00100813.
Lemma F_1da44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xb0)%Z)) : word) = Some W_1da44.
Proof. vm_refl. Qed.
Lemma D_1da44 : decode_any W_1da44 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da48 : bv 32 := 0x02f306b3.
Lemma F_1da48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xb4)%Z)) : word) = Some W_1da48.
Proof. vm_refl. Qed.
Lemma D_1da48 : decode_any W_1da48 = Some (Mul M_MUL 13 6 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da4c : bv 32 := 0x1f030c63.
Lemma F_1da4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xb8)%Z)) : word) = Some W_1da4c.
Proof. vm_refl. Qed.
Lemma D_1da4c : decode_any W_1da4c = Some (Branch BC_EQ 6 16 504, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da50 : bv 32 := 0x00000793.
Lemma F_1da50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xbc)%Z)) : word) = Some W_1da50.
Proof. vm_refl. Qed.
Lemma D_1da50 : decode_any W_1da50 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da54 : bv 32 := 0x00000813.
Lemma F_1da54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xc0)%Z)) : word) = Some W_1da54.
Proof. vm_refl. Qed.
Lemma D_1da54 : decode_any W_1da54 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da58 : bv 32 := 0x00000293.
Lemma F_1da58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xc4)%Z)) : word) = Some W_1da58.
Proof. vm_refl. Qed.
Lemma D_1da58 : decode_any W_1da58 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da5c : bv 32 := 0x00000893.
Lemma F_1da5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xc8)%Z)) : word) = Some W_1da5c.
Proof. vm_refl. Qed.
Lemma D_1da5c : decode_any W_1da5c = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da60 : bv 32 := 0x01400393.
Lemma F_1da60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xcc)%Z)) : word) = Some W_1da60.
Proof. vm_refl. Qed.
Lemma D_1da60 : decode_any W_1da60 = Some (OpImm ALU_ADD 7 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da64 : bv 32 := 0xffff5e17.
Lemma F_1da64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xd0)%Z)) : word) = Some W_1da64.
Proof. vm_refl. Qed.
Lemma D_1da64 : decode_any W_1da64 = Some (Auipc 28 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da68 : bv 32 := 0x02730333.
Lemma F_1da68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xd4)%Z)) : word) = Some W_1da68.
Proof. vm_refl. Qed.
Lemma D_1da68 : decode_any W_1da68 = Some (Mul M_MUL 6 6 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da6c : bv 32 := 0x9e4e0393.
Lemma F_1da6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xd8)%Z)) : word) = Some W_1da6c.
Proof. vm_refl. Qed.
Lemma D_1da6c : decode_any W_1da6c = Some (OpImm ALU_ADD 7 28 2532, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da70 : bv 32 := 0x00b30333.
Lemma F_1da70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xdc)%Z)) : word) = Some W_1da70.
Proof. vm_refl. Qed.
Lemma D_1da70 : decode_any W_1da70 = Some (Op ALU_ADD 6 6 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da74 : bv 32 := 0x40038e13.
Lemma F_1da74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xe0)%Z)) : word) = Some W_1da74.
Proof. vm_refl. Qed.
Lemma D_1da74 : decode_any W_1da74 = Some (OpImm ALU_ADD 28 7 1024, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da78 : bv 32 := 0x7ff38f13.
Lemma F_1da78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xe4)%Z)) : word) = Some W_1da78.
Proof. vm_refl. Qed.
Lemma D_1da78 : decode_any W_1da78 = Some (OpImm ALU_ADD 30 7 2047, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da7c : bv 32 := 0xfec30313.
Lemma F_1da7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xe8)%Z)) : word) = Some W_1da7c.
Proof. vm_refl. Qed.
Lemma D_1da7c : decode_any W_1da7c = Some (OpImm ALU_ADD 6 6 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da80 : bv 32 := 0x001f0e93.
Lemma F_1da80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xec)%Z)) : word) = Some W_1da80.
Proof. vm_refl. Qed.
Lemma D_1da80 : decode_any W_1da80 = Some (OpImm ALU_ADD 29 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da84 : bv 32 := 0x401f0f13.
Lemma F_1da84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xf0)%Z)) : word) = Some W_1da84.
Proof. vm_refl. Qed.
Lemma D_1da84 : decode_any W_1da84 = Some (OpImm ALU_ADD 30 30 1025, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da88 : bv 32 := 0x0005af83.
Lemma F_1da88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xf4)%Z)) : word) = Some W_1da88.
Proof. vm_refl. Qed.
Lemma D_1da88 : decode_any W_1da88 = Some (Load SZ4 true 31 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da8c : bv 32 := 0x0045a403.
Lemma F_1da8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xf8)%Z)) : word) = Some W_1da8c.
Proof. vm_refl. Qed.
Lemma D_1da8c : decode_any W_1da8c = Some (Load SZ4 true 8 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da90 : bv 32 := 0x0085a483.
Lemma F_1da90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0xfc)%Z)) : word) = Some W_1da90.
Proof. vm_refl. Qed.
Lemma D_1da90 : decode_any W_1da90 = Some (Load SZ4 true 9 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da94 : bv 32 := 0x00c5a903.
Lemma F_1da94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x100)%Z)) : word) = Some W_1da94.
Proof. vm_refl. Qed.
Lemma D_1da94 : decode_any W_1da94 = Some (Load SZ4 true 18 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da98 : bv 32 := 0x0105a983.
Lemma F_1da98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x104)%Z)) : word) = Some W_1da98.
Proof. vm_refl. Qed.
Lemma D_1da98 : decode_any W_1da98 = Some (Load SZ4 true 19 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1da9c : bv 32 := 0x01458593.
Lemma F_1da9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x108)%Z)) : word) = Some W_1da9c.
Proof. vm_refl. Qed.
Lemma D_1da9c : decode_any W_1da9c = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa0 : bv 32 := 0x00efc733.
Lemma F_1daa0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x10c)%Z)) : word) = Some W_1daa0.
Proof. vm_refl. Qed.
Lemma D_1daa0 : decode_any W_1daa0 = Some (Op ALU_XOR 14 31 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa4 : bv 32 := 0x005442b3.
Lemma F_1daa4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x110)%Z)) : word) = Some W_1daa4.
Proof. vm_refl. Qed.
Lemma D_1daa4 : decode_any W_1daa4 = Some (Op ALU_XOR 5 8 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daa8 : bv 32 := 0x0114c8b3.
Lemma F_1daa8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x114)%Z)) : word) = Some W_1daa8.
Proof. vm_refl. Qed.
Lemma D_1daa8 : decode_any W_1daa8 = Some (Op ALU_XOR 17 9 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daac : bv 32 := 0x01094833.
Lemma F_1daac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x118)%Z)) : word) = Some W_1daac.
Proof. vm_refl. Qed.
Lemma D_1daac : decode_any W_1daac = Some (Op ALU_XOR 16 18 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab0 : bv 32 := 0x00f9c7b3.
Lemma F_1dab0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x11c)%Z)) : word) = Some W_1dab0.
Proof. vm_refl. Qed.
Lemma D_1dab0 : decode_any W_1dab0 = Some (Op ALU_XOR 15 19 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab4 : bv 32 := 0x0ff77f93.
Lemma F_1dab4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x120)%Z)) : word) = Some W_1dab4.
Proof. vm_refl. Qed.
Lemma D_1dab4 : decode_any W_1dab4 = Some (OpImm ALU_AND 31 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dab8 : bv 32 := 0x0ff2f413.
Lemma F_1dab8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x124)%Z)) : word) = Some W_1dab8.
Proof. vm_refl. Qed.
Lemma D_1dab8 : decode_any W_1dab8 = Some (OpImm ALU_AND 8 5 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dabc : bv 32 := 0x0ff8f493.
Lemma F_1dabc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x128)%Z)) : word) = Some W_1dabc.
Proof. vm_refl. Qed.
Lemma D_1dabc : decode_any W_1dabc = Some (OpImm ALU_AND 9 17 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac0 : bv 32 := 0x0ff87913.
Lemma F_1dac0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x12c)%Z)) : word) = Some W_1dac0.
Proof. vm_refl. Qed.
Lemma D_1dac0 : decode_any W_1dac0 = Some (OpImm ALU_AND 18 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac4 : bv 32 := 0x0ff7f993.
Lemma F_1dac4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x130)%Z)) : word) = Some W_1dac4.
Proof. vm_refl. Qed.
Lemma D_1dac4 : decode_any W_1dac4 = Some (OpImm ALU_AND 19 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dac8 : bv 32 := 0x00675a13.
Lemma F_1dac8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x134)%Z)) : word) = Some W_1dac8.
Proof. vm_refl. Qed.
Lemma D_1dac8 : decode_any W_1dac8 = Some (ShiftImm ALU_SRL 20 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dacc : bv 32 := 0x0062da93.
Lemma F_1dacc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x138)%Z)) : word) = Some W_1dacc.
Proof. vm_refl. Qed.
Lemma D_1dacc : decode_any W_1dacc = Some (ShiftImm ALU_SRL 21 5 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad0 : bv 32 := 0x0068db13.
Lemma F_1dad0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x13c)%Z)) : word) = Some W_1dad0.
Proof. vm_refl. Qed.
Lemma D_1dad0 : decode_any W_1dad0 = Some (ShiftImm ALU_SRL 22 17 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad4 : bv 32 := 0x00685b93.
Lemma F_1dad4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x140)%Z)) : word) = Some W_1dad4.
Proof. vm_refl. Qed.
Lemma D_1dad4 : decode_any W_1dad4 = Some (ShiftImm ALU_SRL 23 16 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dad8 : bv 32 := 0x0067dc13.
Lemma F_1dad8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x144)%Z)) : word) = Some W_1dad8.
Proof. vm_refl. Qed.
Lemma D_1dad8 : decode_any W_1dad8 = Some (ShiftImm ALU_SRL 24 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dadc : bv 32 := 0x002f9f93.
Lemma F_1dadc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x148)%Z)) : word) = Some W_1dadc.
Proof. vm_refl. Qed.
Lemma D_1dadc : decode_any W_1dadc = Some (ShiftImm ALU_SLL 31 31 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae0 : bv 32 := 0x00241413.
Lemma F_1dae0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x14c)%Z)) : word) = Some W_1dae0.
Proof. vm_refl. Qed.
Lemma D_1dae0 : decode_any W_1dae0 = Some (ShiftImm ALU_SLL 8 8 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae4 : bv 32 := 0x00249493.
Lemma F_1dae4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x150)%Z)) : word) = Some W_1dae4.
Proof. vm_refl. Qed.
Lemma D_1dae4 : decode_any W_1dae4 = Some (ShiftImm ALU_SLL 9 9 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dae8 : bv 32 := 0x00291913.
Lemma F_1dae8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x154)%Z)) : word) = Some W_1dae8.
Proof. vm_refl. Qed.
Lemma D_1dae8 : decode_any W_1dae8 = Some (ShiftImm ALU_SLL 18 18 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daec : bv 32 := 0x00299993.
Lemma F_1daec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x158)%Z)) : word) = Some W_1daec.
Proof. vm_refl. Qed.
Lemma D_1daec : decode_any W_1daec = Some (ShiftImm ALU_SLL 19 19 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf0 : bv 32 := 0x3fca7a13.
Lemma F_1daf0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x15c)%Z)) : word) = Some W_1daf0.
Proof. vm_refl. Qed.
Lemma D_1daf0 : decode_any W_1daf0 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf4 : bv 32 := 0x3fcafa93.
Lemma F_1daf4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x160)%Z)) : word) = Some W_1daf4.
Proof. vm_refl. Qed.
Lemma D_1daf4 : decode_any W_1daf4 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1daf8 : bv 32 := 0x3fcb7b13.
Lemma F_1daf8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x164)%Z)) : word) = Some W_1daf8.
Proof. vm_refl. Qed.
Lemma D_1daf8 : decode_any W_1daf8 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dafc : bv 32 := 0x01f38fb3.
Lemma F_1dafc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x168)%Z)) : word) = Some W_1dafc.
Proof. vm_refl. Qed.
Lemma D_1dafc : decode_any W_1dafc = Some (Op ALU_ADD 31 7 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db00 : bv 32 := 0x00838433.
Lemma F_1db00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x16c)%Z)) : word) = Some W_1db00.
Proof. vm_refl. Qed.
Lemma D_1db00 : decode_any W_1db00 = Some (Op ALU_ADD 8 7 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db04 : bv 32 := 0x009384b3.
Lemma F_1db04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x170)%Z)) : word) = Some W_1db04.
Proof. vm_refl. Qed.
Lemma D_1db04 : decode_any W_1db04 = Some (Op ALU_ADD 9 7 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db08 : bv 32 := 0x01238933.
Lemma F_1db08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x174)%Z)) : word) = Some W_1db08.
Proof. vm_refl. Qed.
Lemma D_1db08 : decode_any W_1db08 = Some (Op ALU_ADD 18 7 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db0c : bv 32 := 0x013389b3.
Lemma F_1db0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x178)%Z)) : word) = Some W_1db0c.
Proof. vm_refl. Qed.
Lemma D_1db0c : decode_any W_1db0c = Some (Op ALU_ADD 19 7 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db10 : bv 32 := 0x014e0a33.
Lemma F_1db10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x17c)%Z)) : word) = Some W_1db10.
Proof. vm_refl. Qed.
Lemma D_1db10 : decode_any W_1db10 = Some (Op ALU_ADD 20 28 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db14 : bv 32 := 0x015e0ab3.
Lemma F_1db14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x180)%Z)) : word) = Some W_1db14.
Proof. vm_refl. Qed.
Lemma D_1db14 : decode_any W_1db14 = Some (Op ALU_ADD 21 28 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db18 : bv 32 := 0x016e0b33.
Lemma F_1db18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x184)%Z)) : word) = Some W_1db18.
Proof. vm_refl. Qed.
Lemma D_1db18 : decode_any W_1db18 = Some (Op ALU_ADD 22 28 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db1c : bv 32 := 0x0009a983.
Lemma F_1db1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x188)%Z)) : word) = Some W_1db1c.
Proof. vm_refl. Qed.
Lemma D_1db1c : decode_any W_1db1c = Some (Load SZ4 true 19 19 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db20 : bv 32 := 0x000a2a03.
Lemma F_1db20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x18c)%Z)) : word) = Some W_1db20.
Proof. vm_refl. Qed.
Lemma D_1db20 : decode_any W_1db20 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db24 : bv 32 := 0x000faf83.
Lemma F_1db24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x190)%Z)) : word) = Some W_1db24.
Proof. vm_refl. Qed.
Lemma D_1db24 : decode_any W_1db24 = Some (Load SZ4 true 31 31 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db28 : bv 32 := 0x00042403.
Lemma F_1db28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x194)%Z)) : word) = Some W_1db28.
Proof. vm_refl. Qed.
Lemma D_1db28 : decode_any W_1db28 = Some (Load SZ4 true 8 8 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db2c : bv 32 := 0x0004a483.
Lemma F_1db2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x198)%Z)) : word) = Some W_1db2c.
Proof. vm_refl. Qed.
Lemma D_1db2c : decode_any W_1db2c = Some (Load SZ4 true 9 9 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db30 : bv 32 := 0x00092903.
Lemma F_1db30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x19c)%Z)) : word) = Some W_1db30.
Proof. vm_refl. Qed.
Lemma D_1db30 : decode_any W_1db30 = Some (Load SZ4 true 18 18 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db34 : bv 32 := 0x000aaa83.
Lemma F_1db34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1a0)%Z)) : word) = Some W_1db34.
Proof. vm_refl. Qed.
Lemma D_1db34 : decode_any W_1db34 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db38 : bv 32 := 0x000b2b03.
Lemma F_1db38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1a4)%Z)) : word) = Some W_1db38.
Proof. vm_refl. Qed.
Lemma D_1db38 : decode_any W_1db38 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db3c : bv 32 := 0x01fa4fb3.
Lemma F_1db3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1a8)%Z)) : word) = Some W_1db3c.
Proof. vm_refl. Qed.
Lemma D_1db3c : decode_any W_1db3c = Some (Op ALU_XOR 31 20 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db40 : bv 32 := 0x00e75a13.
Lemma F_1db40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1ac)%Z)) : word) = Some W_1db40.
Proof. vm_refl. Qed.
Lemma D_1db40 : decode_any W_1db40 = Some (ShiftImm ALU_SRL 20 14 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db44 : bv 32 := 0x008ac433.
Lemma F_1db44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1b0)%Z)) : word) = Some W_1db44.
Proof. vm_refl. Qed.
Lemma D_1db44 : decode_any W_1db44 = Some (Op ALU_XOR 8 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db48 : bv 32 := 0x00e2da93.
Lemma F_1db48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1b4)%Z)) : word) = Some W_1db48.
Proof. vm_refl. Qed.
Lemma D_1db48 : decode_any W_1db48 = Some (ShiftImm ALU_SRL 21 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db4c : bv 32 := 0x009b44b3.
Lemma F_1db4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1b8)%Z)) : word) = Some W_1db4c.
Proof. vm_refl. Qed.
Lemma D_1db4c : decode_any W_1db4c = Some (Op ALU_XOR 9 22 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db50 : bv 32 := 0x00e8db13.
Lemma F_1db50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1bc)%Z)) : word) = Some W_1db50.
Proof. vm_refl. Qed.
Lemma D_1db50 : decode_any W_1db50 = Some (ShiftImm ALU_SRL 22 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db54 : bv 32 := 0x3fcbfb93.
Lemma F_1db54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1c0)%Z)) : word) = Some W_1db54.
Proof. vm_refl. Qed.
Lemma D_1db54 : decode_any W_1db54 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db58 : bv 32 := 0x3fcc7c13.
Lemma F_1db58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1c4)%Z)) : word) = Some W_1db58.
Proof. vm_refl. Qed.
Lemma D_1db58 : decode_any W_1db58 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db5c : bv 32 := 0x3fca7a13.
Lemma F_1db5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1c8)%Z)) : word) = Some W_1db5c.
Proof. vm_refl. Qed.
Lemma D_1db5c : decode_any W_1db5c = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db60 : bv 32 := 0x3fcafa93.
Lemma F_1db60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1cc)%Z)) : word) = Some W_1db60.
Proof. vm_refl. Qed.
Lemma D_1db60 : decode_any W_1db60 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db64 : bv 32 := 0x017e0bb3.
Lemma F_1db64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1d0)%Z)) : word) = Some W_1db64.
Proof. vm_refl. Qed.
Lemma D_1db64 : decode_any W_1db64 = Some (Op ALU_ADD 23 28 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db68 : bv 32 := 0x018e0c33.
Lemma F_1db68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1d4)%Z)) : word) = Some W_1db68.
Proof. vm_refl. Qed.
Lemma D_1db68 : decode_any W_1db68 = Some (Op ALU_ADD 24 28 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db6c : bv 32 := 0x014e8a33.
Lemma F_1db6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1d8)%Z)) : word) = Some W_1db6c.
Proof. vm_refl. Qed.
Lemma D_1db6c : decode_any W_1db6c = Some (Op ALU_ADD 20 29 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db70 : bv 32 := 0x015e8ab3.
Lemma F_1db70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1dc)%Z)) : word) = Some W_1db70.
Proof. vm_refl. Qed.
Lemma D_1db70 : decode_any W_1db70 = Some (Op ALU_ADD 21 29 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db74 : bv 32 := 0x000bab83.
Lemma F_1db74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1e0)%Z)) : word) = Some W_1db74.
Proof. vm_refl. Qed.
Lemma D_1db74 : decode_any W_1db74 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db78 : bv 32 := 0x000c2c03.
Lemma F_1db78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1e4)%Z)) : word) = Some W_1db78.
Proof. vm_refl. Qed.
Lemma D_1db78 : decode_any W_1db78 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db7c : bv 32 := 0x000a2a03.
Lemma F_1db7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1e8)%Z)) : word) = Some W_1db7c.
Proof. vm_refl. Qed.
Lemma D_1db7c : decode_any W_1db7c = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db80 : bv 32 := 0x000aaa83.
Lemma F_1db80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1ec)%Z)) : word) = Some W_1db80.
Proof. vm_refl. Qed.
Lemma D_1db80 : decode_any W_1db80 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db84 : bv 32 := 0x012bc933.
Lemma F_1db84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1f0)%Z)) : word) = Some W_1db84.
Proof. vm_refl. Qed.
Lemma D_1db84 : decode_any W_1db84 = Some (Op ALU_XOR 18 23 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db88 : bv 32 := 0x00e85b93.
Lemma F_1db88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1f4)%Z)) : word) = Some W_1db88.
Proof. vm_refl. Qed.
Lemma D_1db88 : decode_any W_1db88 = Some (ShiftImm ALU_SRL 23 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db8c : bv 32 := 0x013c49b3.
Lemma F_1db8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1f8)%Z)) : word) = Some W_1db8c.
Proof. vm_refl. Qed.
Lemma D_1db8c : decode_any W_1db8c = Some (Op ALU_XOR 19 24 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db90 : bv 32 := 0x00e7dc13.
Lemma F_1db90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x1fc)%Z)) : word) = Some W_1db90.
Proof. vm_refl. Qed.
Lemma D_1db90 : decode_any W_1db90 = Some (ShiftImm ALU_SRL 24 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db94 : bv 32 := 0x0187571b.
Lemma F_1db94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x200)%Z)) : word) = Some W_1db94.
Proof. vm_refl. Qed.
Lemma D_1db94 : decode_any W_1db94 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db98 : bv 32 := 0x0182d29b.
Lemma F_1db98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x204)%Z)) : word) = Some W_1db98.
Proof. vm_refl. Qed.
Lemma D_1db98 : decode_any W_1db98 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1db9c : bv 32 := 0x0188d89b.
Lemma F_1db9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x208)%Z)) : word) = Some W_1db9c.
Proof. vm_refl. Qed.
Lemma D_1db9c : decode_any W_1db9c = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba0 : bv 32 := 0x0188581b.
Lemma F_1dba0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x20c)%Z)) : word) = Some W_1dba0.
Proof. vm_refl. Qed.
Lemma D_1dba0 : decode_any W_1dba0 = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba4 : bv 32 := 0x0187d79b.
Lemma F_1dba4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x210)%Z)) : word) = Some W_1dba4.
Proof. vm_refl. Qed.
Lemma D_1dba4 : decode_any W_1dba4 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dba8 : bv 32 := 0x3fcb7b13.
Lemma F_1dba8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x214)%Z)) : word) = Some W_1dba8.
Proof. vm_refl. Qed.
Lemma D_1dba8 : decode_any W_1dba8 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbac : bv 32 := 0x3fcbfb93.
Lemma F_1dbac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x218)%Z)) : word) = Some W_1dbac.
Proof. vm_refl. Qed.
Lemma D_1dbac : decode_any W_1dbac = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb0 : bv 32 := 0x3fcc7c13.
Lemma F_1dbb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x21c)%Z)) : word) = Some W_1dbb0.
Proof. vm_refl. Qed.
Lemma D_1dbb0 : decode_any W_1dbb0 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb4 : bv 32 := 0x00271713.
Lemma F_1dbb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x220)%Z)) : word) = Some W_1dbb4.
Proof. vm_refl. Qed.
Lemma D_1dbb4 : decode_any W_1dbb4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbb8 : bv 32 := 0x00229293.
Lemma F_1dbb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x224)%Z)) : word) = Some W_1dbb8.
Proof. vm_refl. Qed.
Lemma D_1dbb8 : decode_any W_1dbb8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbbc : bv 32 := 0x00289893.
Lemma F_1dbbc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x228)%Z)) : word) = Some W_1dbbc.
Proof. vm_refl. Qed.
Lemma D_1dbbc : decode_any W_1dbbc = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc0 : bv 32 := 0x00281813.
Lemma F_1dbc0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x22c)%Z)) : word) = Some W_1dbc0.
Proof. vm_refl. Qed.
Lemma D_1dbc0 : decode_any W_1dbc0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc4 : bv 32 := 0x00279793.
Lemma F_1dbc4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x230)%Z)) : word) = Some W_1dbc4.
Proof. vm_refl. Qed.
Lemma D_1dbc4 : decode_any W_1dbc4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbc8 : bv 32 := 0x016e8b33.
Lemma F_1dbc8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x234)%Z)) : word) = Some W_1dbc8.
Proof. vm_refl. Qed.
Lemma D_1dbc8 : decode_any W_1dbc8 = Some (Op ALU_ADD 22 29 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbcc : bv 32 := 0x017e8bb3.
Lemma F_1dbcc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x238)%Z)) : word) = Some W_1dbcc.
Proof. vm_refl. Qed.
Lemma D_1dbcc : decode_any W_1dbcc = Some (Op ALU_ADD 23 29 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd0 : bv 32 := 0x018e8c33.
Lemma F_1dbd0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x23c)%Z)) : word) = Some W_1dbd0.
Proof. vm_refl. Qed.
Lemma D_1dbd0 : decode_any W_1dbd0 = Some (Op ALU_ADD 24 29 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd4 : bv 32 := 0x00ef0733.
Lemma F_1dbd4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x240)%Z)) : word) = Some W_1dbd4.
Proof. vm_refl. Qed.
Lemma D_1dbd4 : decode_any W_1dbd4 = Some (Op ALU_ADD 14 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbd8 : bv 32 := 0x005f02b3.
Lemma F_1dbd8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x244)%Z)) : word) = Some W_1dbd8.
Proof. vm_refl. Qed.
Lemma D_1dbd8 : decode_any W_1dbd8 = Some (Op ALU_ADD 5 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbdc : bv 32 := 0x011f08b3.
Lemma F_1dbdc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x248)%Z)) : word) = Some W_1dbdc.
Proof. vm_refl. Qed.
Lemma D_1dbdc : decode_any W_1dbdc = Some (Op ALU_ADD 17 30 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe0 : bv 32 := 0x010f0833.
Lemma F_1dbe0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x24c)%Z)) : word) = Some W_1dbe0.
Proof. vm_refl. Qed.
Lemma D_1dbe0 : decode_any W_1dbe0 = Some (Op ALU_ADD 16 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe4 : bv 32 := 0x00ff07b3.
Lemma F_1dbe4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x250)%Z)) : word) = Some W_1dbe4.
Proof. vm_refl. Qed.
Lemma D_1dbe4 : decode_any W_1dbe4 = Some (Op ALU_ADD 15 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbe8 : bv 32 := 0x000b2b03.
Lemma F_1dbe8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x254)%Z)) : word) = Some W_1dbe8.
Proof. vm_refl. Qed.
Lemma D_1dbe8 : decode_any W_1dbe8 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbec : bv 32 := 0x000bab83.
Lemma F_1dbec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x258)%Z)) : word) = Some W_1dbec.
Proof. vm_refl. Qed.
Lemma D_1dbec : decode_any W_1dbec = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf0 : bv 32 := 0x000c2c03.
Lemma F_1dbf0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x25c)%Z)) : word) = Some W_1dbf0.
Proof. vm_refl. Qed.
Lemma D_1dbf0 : decode_any W_1dbf0 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf4 : bv 32 := 0x00072703.
Lemma F_1dbf4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x260)%Z)) : word) = Some W_1dbf4.
Proof. vm_refl. Qed.
Lemma D_1dbf4 : decode_any W_1dbf4 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbf8 : bv 32 := 0x0002a283.
Lemma F_1dbf8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x264)%Z)) : word) = Some W_1dbf8.
Proof. vm_refl. Qed.
Lemma D_1dbf8 : decode_any W_1dbf8 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dbfc : bv 32 := 0x0008a883.
Lemma F_1dbfc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x268)%Z)) : word) = Some W_1dbfc.
Proof. vm_refl. Qed.
Lemma D_1dbfc : decode_any W_1dbfc = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc00 : bv 32 := 0x00082803.
Lemma F_1dc00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x26c)%Z)) : word) = Some W_1dc00.
Proof. vm_refl. Qed.
Lemma D_1dc00 : decode_any W_1dc00 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc04 : bv 32 := 0x0007a783.
Lemma F_1dc04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x270)%Z)) : word) = Some W_1dc04.
Proof. vm_refl. Qed.
Lemma D_1dc04 : decode_any W_1dc04 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc08 : bv 32 := 0x01474733.
Lemma F_1dc08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x274)%Z)) : word) = Some W_1dc08.
Proof. vm_refl. Qed.
Lemma D_1dc08 : decode_any W_1dc08 = Some (Op ALU_XOR 14 14 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc0c : bv 32 := 0x0152c2b3.
Lemma F_1dc0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x278)%Z)) : word) = Some W_1dc0c.
Proof. vm_refl. Qed.
Lemma D_1dc0c : decode_any W_1dc0c = Some (Op ALU_XOR 5 5 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc10 : bv 32 := 0x0168c8b3.
Lemma F_1dc10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x27c)%Z)) : word) = Some W_1dc10.
Proof. vm_refl. Qed.
Lemma D_1dc10 : decode_any W_1dc10 = Some (Op ALU_XOR 17 17 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc14 : bv 32 := 0x01784833.
Lemma F_1dc14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x280)%Z)) : word) = Some W_1dc14.
Proof. vm_refl. Qed.
Lemma D_1dc14 : decode_any W_1dc14 = Some (Op ALU_XOR 16 16 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc18 : bv 32 := 0x0187c7b3.
Lemma F_1dc18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x284)%Z)) : word) = Some W_1dc18.
Proof. vm_refl. Qed.
Lemma D_1dc18 : decode_any W_1dc18 = Some (Op ALU_XOR 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc1c : bv 32 := 0x01f74733.
Lemma F_1dc1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x288)%Z)) : word) = Some W_1dc1c.
Proof. vm_refl. Qed.
Lemma D_1dc1c : decode_any W_1dc1c = Some (Op ALU_XOR 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc20 : bv 32 := 0x0082c2b3.
Lemma F_1dc20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x28c)%Z)) : word) = Some W_1dc20.
Proof. vm_refl. Qed.
Lemma D_1dc20 : decode_any W_1dc20 = Some (Op ALU_XOR 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc24 : bv 32 := 0x0098c8b3.
Lemma F_1dc24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x290)%Z)) : word) = Some W_1dc24.
Proof. vm_refl. Qed.
Lemma D_1dc24 : decode_any W_1dc24 = Some (Op ALU_XOR 17 17 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc28 : bv 32 := 0x01284833.
Lemma F_1dc28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x294)%Z)) : word) = Some W_1dc28.
Proof. vm_refl. Qed.
Lemma D_1dc28 : decode_any W_1dc28 = Some (Op ALU_XOR 16 16 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc2c : bv 32 := 0x0137c7b3.
Lemma F_1dc2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x298)%Z)) : word) = Some W_1dc2c.
Proof. vm_refl. Qed.
Lemma D_1dc2c : decode_any W_1dc2c = Some (Op ALU_XOR 15 15 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc30 : bv 32 := 0xe4659ce3.
Lemma F_1dc30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x29c)%Z)) : word) = Some W_1dc30.
Proof. vm_refl. Qed.
Lemma D_1dc30 : decode_any W_1dc30 = Some (Branch BC_NE 11 6 7768, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc34 : bv 32 := 0x00030593.
Lemma F_1dc34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2a0)%Z)) : word) = Some W_1dc34.
Proof. vm_refl. Qed.
Lemma D_1dc34 : decode_any W_1dc34 = Some (OpImm ALU_ADD 11 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc38 : bv 32 := 0x01c0006f.
Lemma F_1dc38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2a4)%Z)) : word) = Some W_1dc38.
Proof. vm_refl. Qed.
Lemma D_1dc38 : decode_any W_1dc38 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc3c : bv 32 := 0x00000513.
Lemma F_1dc3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2a8)%Z)) : word) = Some W_1dc3c.
Proof. vm_refl. Qed.
Lemma D_1dc3c : decode_any W_1dc3c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc40 : bv 32 := 0x00008067.
Lemma F_1dc40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2ac)%Z)) : word) = Some W_1dc40.
Proof. vm_refl. Qed.
Lemma D_1dc40 : decode_any W_1dc40 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc44 : bv 32 := 0x00000893.
Lemma F_1dc44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2b0)%Z)) : word) = Some W_1dc44.
Proof. vm_refl. Qed.
Lemma D_1dc44 : decode_any W_1dc44 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc48 : bv 32 := 0x00000293.
Lemma F_1dc48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2b4)%Z)) : word) = Some W_1dc48.
Proof. vm_refl. Qed.
Lemma D_1dc48 : decode_any W_1dc48 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc4c : bv 32 := 0x00000813.
Lemma F_1dc4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2b8)%Z)) : word) = Some W_1dc4c.
Proof. vm_refl. Qed.
Lemma D_1dc4c : decode_any W_1dc4c = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc50 : bv 32 := 0x00000793.
Lemma F_1dc50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2bc)%Z)) : word) = Some W_1dc50.
Proof. vm_refl. Qed.
Lemma D_1dc50 : decode_any W_1dc50 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc54 : bv 32 := 0x0005a303.
Lemma F_1dc54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2c0)%Z)) : word) = Some W_1dc54.
Proof. vm_refl. Qed.
Lemma D_1dc54 : decode_any W_1dc54 = Some (Load SZ4 true 6 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc58 : bv 32 := 0x0045a383.
Lemma F_1dc58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2c4)%Z)) : word) = Some W_1dc58.
Proof. vm_refl. Qed.
Lemma D_1dc58 : decode_any W_1dc58 = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc5c : bv 32 := 0x0085ae03.
Lemma F_1dc5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2c8)%Z)) : word) = Some W_1dc5c.
Proof. vm_refl. Qed.
Lemma D_1dc5c : decode_any W_1dc5c = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc60 : bv 32 := 0x00c5ae83.
Lemma F_1dc60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2cc)%Z)) : word) = Some W_1dc60.
Proof. vm_refl. Qed.
Lemma D_1dc60 : decode_any W_1dc60 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc64 : bv 32 := 0x00e34733.
Lemma F_1dc64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2d0)%Z)) : word) = Some W_1dc64.
Proof. vm_refl. Qed.
Lemma D_1dc64 : decode_any W_1dc64 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc68 : bv 32 := 0x0ff77313.
Lemma F_1dc68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2d4)%Z)) : word) = Some W_1dc68.
Proof. vm_refl. Qed.
Lemma D_1dc68 : decode_any W_1dc68 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc6c : bv 32 := 0x00231313.
Lemma F_1dc6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2d8)%Z)) : word) = Some W_1dc6c.
Proof. vm_refl. Qed.
Lemma D_1dc6c : decode_any W_1dc6c = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc70 : bv 32 := 0x00650333.
Lemma F_1dc70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2dc)%Z)) : word) = Some W_1dc70.
Proof. vm_refl. Qed.
Lemma D_1dc70 : decode_any W_1dc70 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc74 : bv 32 := 0x00032303.
Lemma F_1dc74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2e0)%Z)) : word) = Some W_1dc74.
Proof. vm_refl. Qed.
Lemma D_1dc74 : decode_any W_1dc74 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc78 : bv 32 := 0x0087571b.
Lemma F_1dc78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2e4)%Z)) : word) = Some W_1dc78.
Proof. vm_refl. Qed.
Lemma D_1dc78 : decode_any W_1dc78 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc7c : bv 32 := 0x00674733.
Lemma F_1dc7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2e8)%Z)) : word) = Some W_1dc7c.
Proof. vm_refl. Qed.
Lemma D_1dc7c : decode_any W_1dc7c = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc80 : bv 32 := 0x0ff77313.
Lemma F_1dc80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2ec)%Z)) : word) = Some W_1dc80.
Proof. vm_refl. Qed.
Lemma D_1dc80 : decode_any W_1dc80 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc84 : bv 32 := 0x00231313.
Lemma F_1dc84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2f0)%Z)) : word) = Some W_1dc84.
Proof. vm_refl. Qed.
Lemma D_1dc84 : decode_any W_1dc84 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc88 : bv 32 := 0x00650333.
Lemma F_1dc88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2f4)%Z)) : word) = Some W_1dc88.
Proof. vm_refl. Qed.
Lemma D_1dc88 : decode_any W_1dc88 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc8c : bv 32 := 0x00032303.
Lemma F_1dc8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2f8)%Z)) : word) = Some W_1dc8c.
Proof. vm_refl. Qed.
Lemma D_1dc8c : decode_any W_1dc8c = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc90 : bv 32 := 0x0087571b.
Lemma F_1dc90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x2fc)%Z)) : word) = Some W_1dc90.
Proof. vm_refl. Qed.
Lemma D_1dc90 : decode_any W_1dc90 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc94 : bv 32 := 0x00674733.
Lemma F_1dc94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x300)%Z)) : word) = Some W_1dc94.
Proof. vm_refl. Qed.
Lemma D_1dc94 : decode_any W_1dc94 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc98 : bv 32 := 0x0ff77313.
Lemma F_1dc98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x304)%Z)) : word) = Some W_1dc98.
Proof. vm_refl. Qed.
Lemma D_1dc98 : decode_any W_1dc98 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dc9c : bv 32 := 0x00231313.
Lemma F_1dc9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x308)%Z)) : word) = Some W_1dc9c.
Proof. vm_refl. Qed.
Lemma D_1dc9c : decode_any W_1dc9c = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca0 : bv 32 := 0x00650333.
Lemma F_1dca0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x30c)%Z)) : word) = Some W_1dca0.
Proof. vm_refl. Qed.
Lemma D_1dca0 : decode_any W_1dca0 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca4 : bv 32 := 0x00032303.
Lemma F_1dca4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x310)%Z)) : word) = Some W_1dca4.
Proof. vm_refl. Qed.
Lemma D_1dca4 : decode_any W_1dca4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dca8 : bv 32 := 0x0087571b.
Lemma F_1dca8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x314)%Z)) : word) = Some W_1dca8.
Proof. vm_refl. Qed.
Lemma D_1dca8 : decode_any W_1dca8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcac : bv 32 := 0x00674733.
Lemma F_1dcac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x318)%Z)) : word) = Some W_1dcac.
Proof. vm_refl. Qed.
Lemma D_1dcac : decode_any W_1dcac = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb0 : bv 32 := 0x0ff77313.
Lemma F_1dcb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x31c)%Z)) : word) = Some W_1dcb0.
Proof. vm_refl. Qed.
Lemma D_1dcb0 : decode_any W_1dcb0 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb4 : bv 32 := 0x00231313.
Lemma F_1dcb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x320)%Z)) : word) = Some W_1dcb4.
Proof. vm_refl. Qed.
Lemma D_1dcb4 : decode_any W_1dcb4 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcb8 : bv 32 := 0x00650333.
Lemma F_1dcb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x324)%Z)) : word) = Some W_1dcb8.
Proof. vm_refl. Qed.
Lemma D_1dcb8 : decode_any W_1dcb8 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcbc : bv 32 := 0x00032303.
Lemma F_1dcbc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x328)%Z)) : word) = Some W_1dcbc.
Proof. vm_refl. Qed.
Lemma D_1dcbc : decode_any W_1dcbc = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc0 : bv 32 := 0x0072c2b3.
Lemma F_1dcc0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x32c)%Z)) : word) = Some W_1dcc0.
Proof. vm_refl. Qed.
Lemma D_1dcc0 : decode_any W_1dcc0 = Some (Op ALU_XOR 5 5 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc4 : bv 32 := 0x0087571b.
Lemma F_1dcc4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x330)%Z)) : word) = Some W_1dcc4.
Proof. vm_refl. Qed.
Lemma D_1dcc4 : decode_any W_1dcc4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcc8 : bv 32 := 0x00e2c733.
Lemma F_1dcc8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x334)%Z)) : word) = Some W_1dcc8.
Proof. vm_refl. Qed.
Lemma D_1dcc8 : decode_any W_1dcc8 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dccc : bv 32 := 0x00e34733.
Lemma F_1dccc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x338)%Z)) : word) = Some W_1dccc.
Proof. vm_refl. Qed.
Lemma D_1dccc : decode_any W_1dccc = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd0 : bv 32 := 0x0ff77293.
Lemma F_1dcd0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x33c)%Z)) : word) = Some W_1dcd0.
Proof. vm_refl. Qed.
Lemma D_1dcd0 : decode_any W_1dcd0 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd4 : bv 32 := 0x00229293.
Lemma F_1dcd4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x340)%Z)) : word) = Some W_1dcd4.
Proof. vm_refl. Qed.
Lemma D_1dcd4 : decode_any W_1dcd4 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcd8 : bv 32 := 0x005502b3.
Lemma F_1dcd8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x344)%Z)) : word) = Some W_1dcd8.
Proof. vm_refl. Qed.
Lemma D_1dcd8 : decode_any W_1dcd8 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcdc : bv 32 := 0x0002a283.
Lemma F_1dcdc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x348)%Z)) : word) = Some W_1dcdc.
Proof. vm_refl. Qed.
Lemma D_1dcdc : decode_any W_1dcdc = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce0 : bv 32 := 0x0087571b.
Lemma F_1dce0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x34c)%Z)) : word) = Some W_1dce0.
Proof. vm_refl. Qed.
Lemma D_1dce0 : decode_any W_1dce0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce4 : bv 32 := 0x00574733.
Lemma F_1dce4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x350)%Z)) : word) = Some W_1dce4.
Proof. vm_refl. Qed.
Lemma D_1dce4 : decode_any W_1dce4 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dce8 : bv 32 := 0x0ff77293.
Lemma F_1dce8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x354)%Z)) : word) = Some W_1dce8.
Proof. vm_refl. Qed.
Lemma D_1dce8 : decode_any W_1dce8 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcec : bv 32 := 0x00229293.
Lemma F_1dcec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x358)%Z)) : word) = Some W_1dcec.
Proof. vm_refl. Qed.
Lemma D_1dcec : decode_any W_1dcec = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf0 : bv 32 := 0x005502b3.
Lemma F_1dcf0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x35c)%Z)) : word) = Some W_1dcf0.
Proof. vm_refl. Qed.
Lemma D_1dcf0 : decode_any W_1dcf0 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf4 : bv 32 := 0x0002a283.
Lemma F_1dcf4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x360)%Z)) : word) = Some W_1dcf4.
Proof. vm_refl. Qed.
Lemma D_1dcf4 : decode_any W_1dcf4 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcf8 : bv 32 := 0x0087571b.
Lemma F_1dcf8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x364)%Z)) : word) = Some W_1dcf8.
Proof. vm_refl. Qed.
Lemma D_1dcf8 : decode_any W_1dcf8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dcfc : bv 32 := 0x00574733.
Lemma F_1dcfc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x368)%Z)) : word) = Some W_1dcfc.
Proof. vm_refl. Qed.
Lemma D_1dcfc : decode_any W_1dcfc = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd00 : bv 32 := 0x0ff77293.
Lemma F_1dd00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x36c)%Z)) : word) = Some W_1dd00.
Proof. vm_refl. Qed.
Lemma D_1dd00 : decode_any W_1dd00 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd04 : bv 32 := 0x00229293.
Lemma F_1dd04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x370)%Z)) : word) = Some W_1dd04.
Proof. vm_refl. Qed.
Lemma D_1dd04 : decode_any W_1dd04 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd08 : bv 32 := 0x005502b3.
Lemma F_1dd08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x374)%Z)) : word) = Some W_1dd08.
Proof. vm_refl. Qed.
Lemma D_1dd08 : decode_any W_1dd08 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd0c : bv 32 := 0x0002a283.
Lemma F_1dd0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x378)%Z)) : word) = Some W_1dd0c.
Proof. vm_refl. Qed.
Lemma D_1dd0c : decode_any W_1dd0c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd10 : bv 32 := 0x0087571b.
Lemma F_1dd10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x37c)%Z)) : word) = Some W_1dd10.
Proof. vm_refl. Qed.
Lemma D_1dd10 : decode_any W_1dd10 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd14 : bv 32 := 0x00574733.
Lemma F_1dd14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x380)%Z)) : word) = Some W_1dd14.
Proof. vm_refl. Qed.
Lemma D_1dd14 : decode_any W_1dd14 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd18 : bv 32 := 0x0ff77293.
Lemma F_1dd18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x384)%Z)) : word) = Some W_1dd18.
Proof. vm_refl. Qed.
Lemma D_1dd18 : decode_any W_1dd18 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd1c : bv 32 := 0x00229293.
Lemma F_1dd1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x388)%Z)) : word) = Some W_1dd1c.
Proof. vm_refl. Qed.
Lemma D_1dd1c : decode_any W_1dd1c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd20 : bv 32 := 0x005502b3.
Lemma F_1dd20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x38c)%Z)) : word) = Some W_1dd20.
Proof. vm_refl. Qed.
Lemma D_1dd20 : decode_any W_1dd20 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd24 : bv 32 := 0x0002a283.
Lemma F_1dd24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x390)%Z)) : word) = Some W_1dd24.
Proof. vm_refl. Qed.
Lemma D_1dd24 : decode_any W_1dd24 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd28 : bv 32 := 0x01c8c8b3.
Lemma F_1dd28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x394)%Z)) : word) = Some W_1dd28.
Proof. vm_refl. Qed.
Lemma D_1dd28 : decode_any W_1dd28 = Some (Op ALU_XOR 17 17 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd2c : bv 32 := 0x0087571b.
Lemma F_1dd2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x398)%Z)) : word) = Some W_1dd2c.
Proof. vm_refl. Qed.
Lemma D_1dd2c : decode_any W_1dd2c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd30 : bv 32 := 0x00e8c733.
Lemma F_1dd30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x39c)%Z)) : word) = Some W_1dd30.
Proof. vm_refl. Qed.
Lemma D_1dd30 : decode_any W_1dd30 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd34 : bv 32 := 0x00e2c733.
Lemma F_1dd34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3a0)%Z)) : word) = Some W_1dd34.
Proof. vm_refl. Qed.
Lemma D_1dd34 : decode_any W_1dd34 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd38 : bv 32 := 0x0ff77893.
Lemma F_1dd38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3a4)%Z)) : word) = Some W_1dd38.
Proof. vm_refl. Qed.
Lemma D_1dd38 : decode_any W_1dd38 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd3c : bv 32 := 0x00289893.
Lemma F_1dd3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3a8)%Z)) : word) = Some W_1dd3c.
Proof. vm_refl. Qed.
Lemma D_1dd3c : decode_any W_1dd3c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd40 : bv 32 := 0x011508b3.
Lemma F_1dd40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3ac)%Z)) : word) = Some W_1dd40.
Proof. vm_refl. Qed.
Lemma D_1dd40 : decode_any W_1dd40 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd44 : bv 32 := 0x0008a883.
Lemma F_1dd44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3b0)%Z)) : word) = Some W_1dd44.
Proof. vm_refl. Qed.
Lemma D_1dd44 : decode_any W_1dd44 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd48 : bv 32 := 0x0087571b.
Lemma F_1dd48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3b4)%Z)) : word) = Some W_1dd48.
Proof. vm_refl. Qed.
Lemma D_1dd48 : decode_any W_1dd48 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd4c : bv 32 := 0x01174733.
Lemma F_1dd4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3b8)%Z)) : word) = Some W_1dd4c.
Proof. vm_refl. Qed.
Lemma D_1dd4c : decode_any W_1dd4c = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd50 : bv 32 := 0x0ff77893.
Lemma F_1dd50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3bc)%Z)) : word) = Some W_1dd50.
Proof. vm_refl. Qed.
Lemma D_1dd50 : decode_any W_1dd50 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd54 : bv 32 := 0x00289893.
Lemma F_1dd54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3c0)%Z)) : word) = Some W_1dd54.
Proof. vm_refl. Qed.
Lemma D_1dd54 : decode_any W_1dd54 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd58 : bv 32 := 0x011508b3.
Lemma F_1dd58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3c4)%Z)) : word) = Some W_1dd58.
Proof. vm_refl. Qed.
Lemma D_1dd58 : decode_any W_1dd58 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd5c : bv 32 := 0x0008a883.
Lemma F_1dd5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3c8)%Z)) : word) = Some W_1dd5c.
Proof. vm_refl. Qed.
Lemma D_1dd5c : decode_any W_1dd5c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd60 : bv 32 := 0x0087571b.
Lemma F_1dd60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3cc)%Z)) : word) = Some W_1dd60.
Proof. vm_refl. Qed.
Lemma D_1dd60 : decode_any W_1dd60 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd64 : bv 32 := 0x01174733.
Lemma F_1dd64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3d0)%Z)) : word) = Some W_1dd64.
Proof. vm_refl. Qed.
Lemma D_1dd64 : decode_any W_1dd64 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd68 : bv 32 := 0x0ff77893.
Lemma F_1dd68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3d4)%Z)) : word) = Some W_1dd68.
Proof. vm_refl. Qed.
Lemma D_1dd68 : decode_any W_1dd68 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd6c : bv 32 := 0x00289893.
Lemma F_1dd6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3d8)%Z)) : word) = Some W_1dd6c.
Proof. vm_refl. Qed.
Lemma D_1dd6c : decode_any W_1dd6c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd70 : bv 32 := 0x011508b3.
Lemma F_1dd70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3dc)%Z)) : word) = Some W_1dd70.
Proof. vm_refl. Qed.
Lemma D_1dd70 : decode_any W_1dd70 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd74 : bv 32 := 0x0008a883.
Lemma F_1dd74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3e0)%Z)) : word) = Some W_1dd74.
Proof. vm_refl. Qed.
Lemma D_1dd74 : decode_any W_1dd74 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd78 : bv 32 := 0x0087571b.
Lemma F_1dd78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3e4)%Z)) : word) = Some W_1dd78.
Proof. vm_refl. Qed.
Lemma D_1dd78 : decode_any W_1dd78 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd7c : bv 32 := 0x01174733.
Lemma F_1dd7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3e8)%Z)) : word) = Some W_1dd7c.
Proof. vm_refl. Qed.
Lemma D_1dd7c : decode_any W_1dd7c = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd80 : bv 32 := 0x0ff77893.
Lemma F_1dd80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3ec)%Z)) : word) = Some W_1dd80.
Proof. vm_refl. Qed.
Lemma D_1dd80 : decode_any W_1dd80 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd84 : bv 32 := 0x00289893.
Lemma F_1dd84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3f0)%Z)) : word) = Some W_1dd84.
Proof. vm_refl. Qed.
Lemma D_1dd84 : decode_any W_1dd84 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd88 : bv 32 := 0x011508b3.
Lemma F_1dd88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3f4)%Z)) : word) = Some W_1dd88.
Proof. vm_refl. Qed.
Lemma D_1dd88 : decode_any W_1dd88 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd8c : bv 32 := 0x0008a883.
Lemma F_1dd8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3f8)%Z)) : word) = Some W_1dd8c.
Proof. vm_refl. Qed.
Lemma D_1dd8c : decode_any W_1dd8c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd90 : bv 32 := 0x01d84833.
Lemma F_1dd90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x3fc)%Z)) : word) = Some W_1dd90.
Proof. vm_refl. Qed.
Lemma D_1dd90 : decode_any W_1dd90 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd94 : bv 32 := 0x0087571b.
Lemma F_1dd94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x400)%Z)) : word) = Some W_1dd94.
Proof. vm_refl. Qed.
Lemma D_1dd94 : decode_any W_1dd94 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd98 : bv 32 := 0x00e84733.
Lemma F_1dd98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x404)%Z)) : word) = Some W_1dd98.
Proof. vm_refl. Qed.
Lemma D_1dd98 : decode_any W_1dd98 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dd9c : bv 32 := 0x00e8c733.
Lemma F_1dd9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x408)%Z)) : word) = Some W_1dd9c.
Proof. vm_refl. Qed.
Lemma D_1dd9c : decode_any W_1dd9c = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda0 : bv 32 := 0x0ff77813.
Lemma F_1dda0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x40c)%Z)) : word) = Some W_1dda0.
Proof. vm_refl. Qed.
Lemma D_1dda0 : decode_any W_1dda0 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda4 : bv 32 := 0x00281813.
Lemma F_1dda4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x410)%Z)) : word) = Some W_1dda4.
Proof. vm_refl. Qed.
Lemma D_1dda4 : decode_any W_1dda4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dda8 : bv 32 := 0x01050833.
Lemma F_1dda8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x414)%Z)) : word) = Some W_1dda8.
Proof. vm_refl. Qed.
Lemma D_1dda8 : decode_any W_1dda8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddac : bv 32 := 0x00082803.
Lemma F_1ddac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x418)%Z)) : word) = Some W_1ddac.
Proof. vm_refl. Qed.
Lemma D_1ddac : decode_any W_1ddac = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb0 : bv 32 := 0x0087571b.
Lemma F_1ddb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x41c)%Z)) : word) = Some W_1ddb0.
Proof. vm_refl. Qed.
Lemma D_1ddb0 : decode_any W_1ddb0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb4 : bv 32 := 0x01074733.
Lemma F_1ddb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x420)%Z)) : word) = Some W_1ddb4.
Proof. vm_refl. Qed.
Lemma D_1ddb4 : decode_any W_1ddb4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddb8 : bv 32 := 0x0ff77813.
Lemma F_1ddb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x424)%Z)) : word) = Some W_1ddb8.
Proof. vm_refl. Qed.
Lemma D_1ddb8 : decode_any W_1ddb8 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddbc : bv 32 := 0x00281813.
Lemma F_1ddbc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x428)%Z)) : word) = Some W_1ddbc.
Proof. vm_refl. Qed.
Lemma D_1ddbc : decode_any W_1ddbc = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc0 : bv 32 := 0x01050833.
Lemma F_1ddc0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x42c)%Z)) : word) = Some W_1ddc0.
Proof. vm_refl. Qed.
Lemma D_1ddc0 : decode_any W_1ddc0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc4 : bv 32 := 0x00082803.
Lemma F_1ddc4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x430)%Z)) : word) = Some W_1ddc4.
Proof. vm_refl. Qed.
Lemma D_1ddc4 : decode_any W_1ddc4 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddc8 : bv 32 := 0x0087571b.
Lemma F_1ddc8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x434)%Z)) : word) = Some W_1ddc8.
Proof. vm_refl. Qed.
Lemma D_1ddc8 : decode_any W_1ddc8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddcc : bv 32 := 0x01074733.
Lemma F_1ddcc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x438)%Z)) : word) = Some W_1ddcc.
Proof. vm_refl. Qed.
Lemma D_1ddcc : decode_any W_1ddcc = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd0 : bv 32 := 0x0ff77813.
Lemma F_1ddd0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x43c)%Z)) : word) = Some W_1ddd0.
Proof. vm_refl. Qed.
Lemma D_1ddd0 : decode_any W_1ddd0 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd4 : bv 32 := 0x00281813.
Lemma F_1ddd4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x440)%Z)) : word) = Some W_1ddd4.
Proof. vm_refl. Qed.
Lemma D_1ddd4 : decode_any W_1ddd4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddd8 : bv 32 := 0x01050833.
Lemma F_1ddd8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x444)%Z)) : word) = Some W_1ddd8.
Proof. vm_refl. Qed.
Lemma D_1ddd8 : decode_any W_1ddd8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dddc : bv 32 := 0x00082803.
Lemma F_1dddc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x448)%Z)) : word) = Some W_1dddc.
Proof. vm_refl. Qed.
Lemma D_1dddc : decode_any W_1dddc = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde0 : bv 32 := 0x0105a883.
Lemma F_1dde0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x44c)%Z)) : word) = Some W_1dde0.
Proof. vm_refl. Qed.
Lemma D_1dde0 : decode_any W_1dde0 = Some (Load SZ4 true 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde4 : bv 32 := 0x0087571b.
Lemma F_1dde4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x450)%Z)) : word) = Some W_1dde4.
Proof. vm_refl. Qed.
Lemma D_1dde4 : decode_any W_1dde4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dde8 : bv 32 := 0x01074733.
Lemma F_1dde8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x454)%Z)) : word) = Some W_1dde8.
Proof. vm_refl. Qed.
Lemma D_1dde8 : decode_any W_1dde8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddec : bv 32 := 0x0ff77813.
Lemma F_1ddec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x458)%Z)) : word) = Some W_1ddec.
Proof. vm_refl. Qed.
Lemma D_1ddec : decode_any W_1ddec = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf0 : bv 32 := 0x00281813.
Lemma F_1ddf0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x45c)%Z)) : word) = Some W_1ddf0.
Proof. vm_refl. Qed.
Lemma D_1ddf0 : decode_any W_1ddf0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf4 : bv 32 := 0x01050833.
Lemma F_1ddf4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x460)%Z)) : word) = Some W_1ddf4.
Proof. vm_refl. Qed.
Lemma D_1ddf4 : decode_any W_1ddf4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddf8 : bv 32 := 0x00082803.
Lemma F_1ddf8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x464)%Z)) : word) = Some W_1ddf8.
Proof. vm_refl. Qed.
Lemma D_1ddf8 : decode_any W_1ddf8 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ddfc : bv 32 := 0x0117c7b3.
Lemma F_1ddfc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x468)%Z)) : word) = Some W_1ddfc.
Proof. vm_refl. Qed.
Lemma D_1ddfc : decode_any W_1ddfc = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de00 : bv 32 := 0x0087571b.
Lemma F_1de00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x46c)%Z)) : word) = Some W_1de00.
Proof. vm_refl. Qed.
Lemma D_1de00 : decode_any W_1de00 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de04 : bv 32 := 0x00e7c733.
Lemma F_1de04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x470)%Z)) : word) = Some W_1de04.
Proof. vm_refl. Qed.
Lemma D_1de04 : decode_any W_1de04 = Some (Op ALU_XOR 14 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de08 : bv 32 := 0x00e84733.
Lemma F_1de08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x474)%Z)) : word) = Some W_1de08.
Proof. vm_refl. Qed.
Lemma D_1de08 : decode_any W_1de08 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de0c : bv 32 := 0x0ff77793.
Lemma F_1de0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x478)%Z)) : word) = Some W_1de0c.
Proof. vm_refl. Qed.
Lemma D_1de0c : decode_any W_1de0c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de10 : bv 32 := 0x00279793.
Lemma F_1de10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x47c)%Z)) : word) = Some W_1de10.
Proof. vm_refl. Qed.
Lemma D_1de10 : decode_any W_1de10 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de14 : bv 32 := 0x00f507b3.
Lemma F_1de14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x480)%Z)) : word) = Some W_1de14.
Proof. vm_refl. Qed.
Lemma D_1de14 : decode_any W_1de14 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de18 : bv 32 := 0x0007a783.
Lemma F_1de18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x484)%Z)) : word) = Some W_1de18.
Proof. vm_refl. Qed.
Lemma D_1de18 : decode_any W_1de18 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de1c : bv 32 := 0x0087571b.
Lemma F_1de1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x488)%Z)) : word) = Some W_1de1c.
Proof. vm_refl. Qed.
Lemma D_1de1c : decode_any W_1de1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de20 : bv 32 := 0x00f74733.
Lemma F_1de20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x48c)%Z)) : word) = Some W_1de20.
Proof. vm_refl. Qed.
Lemma D_1de20 : decode_any W_1de20 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de24 : bv 32 := 0x0ff77793.
Lemma F_1de24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x490)%Z)) : word) = Some W_1de24.
Proof. vm_refl. Qed.
Lemma D_1de24 : decode_any W_1de24 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de28 : bv 32 := 0x00279793.
Lemma F_1de28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x494)%Z)) : word) = Some W_1de28.
Proof. vm_refl. Qed.
Lemma D_1de28 : decode_any W_1de28 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de2c : bv 32 := 0x00f507b3.
Lemma F_1de2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x498)%Z)) : word) = Some W_1de2c.
Proof. vm_refl. Qed.
Lemma D_1de2c : decode_any W_1de2c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de30 : bv 32 := 0x0007a783.
Lemma F_1de30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x49c)%Z)) : word) = Some W_1de30.
Proof. vm_refl. Qed.
Lemma D_1de30 : decode_any W_1de30 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de34 : bv 32 := 0x0087571b.
Lemma F_1de34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4a0)%Z)) : word) = Some W_1de34.
Proof. vm_refl. Qed.
Lemma D_1de34 : decode_any W_1de34 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de38 : bv 32 := 0x00f74733.
Lemma F_1de38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4a4)%Z)) : word) = Some W_1de38.
Proof. vm_refl. Qed.
Lemma D_1de38 : decode_any W_1de38 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de3c : bv 32 := 0x0ff77793.
Lemma F_1de3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4a8)%Z)) : word) = Some W_1de3c.
Proof. vm_refl. Qed.
Lemma D_1de3c : decode_any W_1de3c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de40 : bv 32 := 0x00279793.
Lemma F_1de40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4ac)%Z)) : word) = Some W_1de40.
Proof. vm_refl. Qed.
Lemma D_1de40 : decode_any W_1de40 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de44 : bv 32 := 0x00f507b3.
Lemma F_1de44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4b0)%Z)) : word) = Some W_1de44.
Proof. vm_refl. Qed.
Lemma D_1de44 : decode_any W_1de44 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de48 : bv 32 := 0x0007a783.
Lemma F_1de48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4b4)%Z)) : word) = Some W_1de48.
Proof. vm_refl. Qed.
Lemma D_1de48 : decode_any W_1de48 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de4c : bv 32 := 0x0087571b.
Lemma F_1de4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4b8)%Z)) : word) = Some W_1de4c.
Proof. vm_refl. Qed.
Lemma D_1de4c : decode_any W_1de4c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de50 : bv 32 := 0x00f74733.
Lemma F_1de50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4bc)%Z)) : word) = Some W_1de50.
Proof. vm_refl. Qed.
Lemma D_1de50 : decode_any W_1de50 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de54 : bv 32 := 0x0ff77793.
Lemma F_1de54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4c0)%Z)) : word) = Some W_1de54.
Proof. vm_refl. Qed.
Lemma D_1de54 : decode_any W_1de54 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de58 : bv 32 := 0x00279793.
Lemma F_1de58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4c4)%Z)) : word) = Some W_1de58.
Proof. vm_refl. Qed.
Lemma D_1de58 : decode_any W_1de58 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de5c : bv 32 := 0x00f507b3.
Lemma F_1de5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4c8)%Z)) : word) = Some W_1de5c.
Proof. vm_refl. Qed.
Lemma D_1de5c : decode_any W_1de5c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de60 : bv 32 := 0x0007e783.
Lemma F_1de60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4cc)%Z)) : word) = Some W_1de60.
Proof. vm_refl. Qed.
Lemma D_1de60 : decode_any W_1de60 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de64 : bv 32 := 0x00c68633.
Lemma F_1de64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4d0)%Z)) : word) = Some W_1de64.
Proof. vm_refl. Qed.
Lemma D_1de64 : decode_any W_1de64 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de68 : bv 32 := 0x0087571b.
Lemma F_1de68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4d4)%Z)) : word) = Some W_1de68.
Proof. vm_refl. Qed.
Lemma D_1de68 : decode_any W_1de68 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de6c : bv 32 := 0x00f74733.
Lemma F_1de6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4d8)%Z)) : word) = Some W_1de6c.
Proof. vm_refl. Qed.
Lemma D_1de6c : decode_any W_1de6c = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de70 : bv 32 := 0x01458593.
Lemma F_1de70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4dc)%Z)) : word) = Some W_1de70.
Proof. vm_refl. Qed.
Lemma D_1de70 : decode_any W_1de70 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de74 : bv 32 := 0x00800793.
Lemma F_1de74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4e0)%Z)) : word) = Some W_1de74.
Proof. vm_refl. Qed.
Lemma D_1de74 : decode_any W_1de74 = Some (OpImm ALU_ADD 15 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de78 : bv 32 := 0xfff00693.
Lemma F_1de78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4e4)%Z)) : word) = Some W_1de78.
Proof. vm_refl. Qed.
Lemma D_1de78 : decode_any W_1de78 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de7c : bv 32 := 0x10f66a63.
Lemma F_1de7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4e8)%Z)) : word) = Some W_1de7c.
Proof. vm_refl. Qed.
Lemma D_1de7c : decode_any W_1de7c = Some (Branch BC_LTU 12 15 276, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de80 : bv 32 := 0x00700793.
Lemma F_1de80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4ec)%Z)) : word) = Some W_1de80.
Proof. vm_refl. Qed.
Lemma D_1de80 : decode_any W_1de80 = Some (OpImm ALU_ADD 15 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de84 : bv 32 := 0x0005c803.
Lemma F_1de84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4f0)%Z)) : word) = Some W_1de84.
Proof. vm_refl. Qed.
Lemma D_1de84 : decode_any W_1de84 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de88 : bv 32 := 0x0015c883.
Lemma F_1de88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4f4)%Z)) : word) = Some W_1de88.
Proof. vm_refl. Qed.
Lemma D_1de88 : decode_any W_1de88 = Some (Load SZ1 false 17 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de8c : bv 32 := 0x0025c283.
Lemma F_1de8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4f8)%Z)) : word) = Some W_1de8c.
Proof. vm_refl. Qed.
Lemma D_1de8c : decode_any W_1de8c = Some (Load SZ1 false 5 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de90 : bv 32 := 0x0035c303.
Lemma F_1de90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x4fc)%Z)) : word) = Some W_1de90.
Proof. vm_refl. Qed.
Lemma D_1de90 : decode_any W_1de90 = Some (Load SZ1 false 6 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de94 : bv 32 := 0x00e84833.
Lemma F_1de94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x500)%Z)) : word) = Some W_1de94.
Proof. vm_refl. Qed.
Lemma D_1de94 : decode_any W_1de94 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de98 : bv 32 := 0x0ff87813.
Lemma F_1de98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x504)%Z)) : word) = Some W_1de98.
Proof. vm_refl. Qed.
Lemma D_1de98 : decode_any W_1de98 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1de9c : bv 32 := 0x00281813.
Lemma F_1de9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x508)%Z)) : word) = Some W_1de9c.
Proof. vm_refl. Qed.
Lemma D_1de9c : decode_any W_1de9c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea0 : bv 32 := 0x01050833.
Lemma F_1dea0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x50c)%Z)) : word) = Some W_1dea0.
Proof. vm_refl. Qed.
Lemma D_1dea0 : decode_any W_1dea0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea4 : bv 32 := 0x00086803.
Lemma F_1dea4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x510)%Z)) : word) = Some W_1dea4.
Proof. vm_refl. Qed.
Lemma D_1dea4 : decode_any W_1dea4 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dea8 : bv 32 := 0x00875713.
Lemma F_1dea8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x514)%Z)) : word) = Some W_1dea8.
Proof. vm_refl. Qed.
Lemma D_1dea8 : decode_any W_1dea8 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deac : bv 32 := 0x01074733.
Lemma F_1deac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x518)%Z)) : word) = Some W_1deac.
Proof. vm_refl. Qed.
Lemma D_1deac : decode_any W_1deac = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb0 : bv 32 := 0x00e8c833.
Lemma F_1deb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x51c)%Z)) : word) = Some W_1deb0.
Proof. vm_refl. Qed.
Lemma D_1deb0 : decode_any W_1deb0 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb4 : bv 32 := 0x0ff87813.
Lemma F_1deb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x520)%Z)) : word) = Some W_1deb4.
Proof. vm_refl. Qed.
Lemma D_1deb4 : decode_any W_1deb4 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deb8 : bv 32 := 0x00281813.
Lemma F_1deb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x524)%Z)) : word) = Some W_1deb8.
Proof. vm_refl. Qed.
Lemma D_1deb8 : decode_any W_1deb8 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1debc : bv 32 := 0x01050833.
Lemma F_1debc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x528)%Z)) : word) = Some W_1debc.
Proof. vm_refl. Qed.
Lemma D_1debc : decode_any W_1debc = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec0 : bv 32 := 0x00086803.
Lemma F_1dec0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x52c)%Z)) : word) = Some W_1dec0.
Proof. vm_refl. Qed.
Lemma D_1dec0 : decode_any W_1dec0 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec4 : bv 32 := 0x00875713.
Lemma F_1dec4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x530)%Z)) : word) = Some W_1dec4.
Proof. vm_refl. Qed.
Lemma D_1dec4 : decode_any W_1dec4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dec8 : bv 32 := 0x01074733.
Lemma F_1dec8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x534)%Z)) : word) = Some W_1dec8.
Proof. vm_refl. Qed.
Lemma D_1dec8 : decode_any W_1dec8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1decc : bv 32 := 0x00e2c833.
Lemma F_1decc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x538)%Z)) : word) = Some W_1decc.
Proof. vm_refl. Qed.
Lemma D_1decc : decode_any W_1decc = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded0 : bv 32 := 0x0ff87813.
Lemma F_1ded0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x53c)%Z)) : word) = Some W_1ded0.
Proof. vm_refl. Qed.
Lemma D_1ded0 : decode_any W_1ded0 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded4 : bv 32 := 0x00281813.
Lemma F_1ded4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x540)%Z)) : word) = Some W_1ded4.
Proof. vm_refl. Qed.
Lemma D_1ded4 : decode_any W_1ded4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ded8 : bv 32 := 0x01050833.
Lemma F_1ded8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x544)%Z)) : word) = Some W_1ded8.
Proof. vm_refl. Qed.
Lemma D_1ded8 : decode_any W_1ded8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dedc : bv 32 := 0x00086803.
Lemma F_1dedc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x548)%Z)) : word) = Some W_1dedc.
Proof. vm_refl. Qed.
Lemma D_1dedc : decode_any W_1dedc = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee0 : bv 32 := 0x00875713.
Lemma F_1dee0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x54c)%Z)) : word) = Some W_1dee0.
Proof. vm_refl. Qed.
Lemma D_1dee0 : decode_any W_1dee0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee4 : bv 32 := 0x01074733.
Lemma F_1dee4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x550)%Z)) : word) = Some W_1dee4.
Proof. vm_refl. Qed.
Lemma D_1dee4 : decode_any W_1dee4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dee8 : bv 32 := 0x00e34833.
Lemma F_1dee8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x554)%Z)) : word) = Some W_1dee8.
Proof. vm_refl. Qed.
Lemma D_1dee8 : decode_any W_1dee8 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1deec : bv 32 := 0x0ff87813.
Lemma F_1deec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x558)%Z)) : word) = Some W_1deec.
Proof. vm_refl. Qed.
Lemma D_1deec : decode_any W_1deec = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def0 : bv 32 := 0x00281813.
Lemma F_1def0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x55c)%Z)) : word) = Some W_1def0.
Proof. vm_refl. Qed.
Lemma D_1def0 : decode_any W_1def0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def4 : bv 32 := 0x01050833.
Lemma F_1def4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x560)%Z)) : word) = Some W_1def4.
Proof. vm_refl. Qed.
Lemma D_1def4 : decode_any W_1def4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1def8 : bv 32 := 0x00086803.
Lemma F_1def8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x564)%Z)) : word) = Some W_1def8.
Proof. vm_refl. Qed.
Lemma D_1def8 : decode_any W_1def8 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1defc : bv 32 := 0x00875713.
Lemma F_1defc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x568)%Z)) : word) = Some W_1defc.
Proof. vm_refl. Qed.
Lemma D_1defc : decode_any W_1defc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df00 : bv 32 := 0x01074733.
Lemma F_1df00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x56c)%Z)) : word) = Some W_1df00.
Proof. vm_refl. Qed.
Lemma D_1df00 : decode_any W_1df00 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df04 : bv 32 := 0x0045c803.
Lemma F_1df04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x570)%Z)) : word) = Some W_1df04.
Proof. vm_refl. Qed.
Lemma D_1df04 : decode_any W_1df04 = Some (Load SZ1 false 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df08 : bv 32 := 0x0055c883.
Lemma F_1df08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x574)%Z)) : word) = Some W_1df08.
Proof. vm_refl. Qed.
Lemma D_1df08 : decode_any W_1df08 = Some (Load SZ1 false 17 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df0c : bv 32 := 0x0065c283.
Lemma F_1df0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x578)%Z)) : word) = Some W_1df0c.
Proof. vm_refl. Qed.
Lemma D_1df0c : decode_any W_1df0c = Some (Load SZ1 false 5 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df10 : bv 32 := 0x0075c303.
Lemma F_1df10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x57c)%Z)) : word) = Some W_1df10.
Proof. vm_refl. Qed.
Lemma D_1df10 : decode_any W_1df10 = Some (Load SZ1 false 6 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df14 : bv 32 := 0x00e84833.
Lemma F_1df14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x580)%Z)) : word) = Some W_1df14.
Proof. vm_refl. Qed.
Lemma D_1df14 : decode_any W_1df14 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df18 : bv 32 := 0x0ff87813.
Lemma F_1df18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x584)%Z)) : word) = Some W_1df18.
Proof. vm_refl. Qed.
Lemma D_1df18 : decode_any W_1df18 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df1c : bv 32 := 0x00281813.
Lemma F_1df1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x588)%Z)) : word) = Some W_1df1c.
Proof. vm_refl. Qed.
Lemma D_1df1c : decode_any W_1df1c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df20 : bv 32 := 0x01050833.
Lemma F_1df20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x58c)%Z)) : word) = Some W_1df20.
Proof. vm_refl. Qed.
Lemma D_1df20 : decode_any W_1df20 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df24 : bv 32 := 0x00086803.
Lemma F_1df24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x590)%Z)) : word) = Some W_1df24.
Proof. vm_refl. Qed.
Lemma D_1df24 : decode_any W_1df24 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df28 : bv 32 := 0x00875713.
Lemma F_1df28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x594)%Z)) : word) = Some W_1df28.
Proof. vm_refl. Qed.
Lemma D_1df28 : decode_any W_1df28 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df2c : bv 32 := 0x01074733.
Lemma F_1df2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x598)%Z)) : word) = Some W_1df2c.
Proof. vm_refl. Qed.
Lemma D_1df2c : decode_any W_1df2c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df30 : bv 32 := 0x00e8c833.
Lemma F_1df30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x59c)%Z)) : word) = Some W_1df30.
Proof. vm_refl. Qed.
Lemma D_1df30 : decode_any W_1df30 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df34 : bv 32 := 0x0ff87813.
Lemma F_1df34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5a0)%Z)) : word) = Some W_1df34.
Proof. vm_refl. Qed.
Lemma D_1df34 : decode_any W_1df34 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df38 : bv 32 := 0x00281813.
Lemma F_1df38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5a4)%Z)) : word) = Some W_1df38.
Proof. vm_refl. Qed.
Lemma D_1df38 : decode_any W_1df38 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df3c : bv 32 := 0x01050833.
Lemma F_1df3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5a8)%Z)) : word) = Some W_1df3c.
Proof. vm_refl. Qed.
Lemma D_1df3c : decode_any W_1df3c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df40 : bv 32 := 0x00086803.
Lemma F_1df40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5ac)%Z)) : word) = Some W_1df40.
Proof. vm_refl. Qed.
Lemma D_1df40 : decode_any W_1df40 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df44 : bv 32 := 0x00875713.
Lemma F_1df44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5b0)%Z)) : word) = Some W_1df44.
Proof. vm_refl. Qed.
Lemma D_1df44 : decode_any W_1df44 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df48 : bv 32 := 0x01074733.
Lemma F_1df48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5b4)%Z)) : word) = Some W_1df48.
Proof. vm_refl. Qed.
Lemma D_1df48 : decode_any W_1df48 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df4c : bv 32 := 0x00e2c833.
Lemma F_1df4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5b8)%Z)) : word) = Some W_1df4c.
Proof. vm_refl. Qed.
Lemma D_1df4c : decode_any W_1df4c = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df50 : bv 32 := 0x0ff87813.
Lemma F_1df50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5bc)%Z)) : word) = Some W_1df50.
Proof. vm_refl. Qed.
Lemma D_1df50 : decode_any W_1df50 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df54 : bv 32 := 0x00281813.
Lemma F_1df54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5c0)%Z)) : word) = Some W_1df54.
Proof. vm_refl. Qed.
Lemma D_1df54 : decode_any W_1df54 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df58 : bv 32 := 0x01050833.
Lemma F_1df58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5c4)%Z)) : word) = Some W_1df58.
Proof. vm_refl. Qed.
Lemma D_1df58 : decode_any W_1df58 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df5c : bv 32 := 0x00086803.
Lemma F_1df5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5c8)%Z)) : word) = Some W_1df5c.
Proof. vm_refl. Qed.
Lemma D_1df5c : decode_any W_1df5c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df60 : bv 32 := 0x00875713.
Lemma F_1df60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5cc)%Z)) : word) = Some W_1df60.
Proof. vm_refl. Qed.
Lemma D_1df60 : decode_any W_1df60 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df64 : bv 32 := 0x01074733.
Lemma F_1df64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5d0)%Z)) : word) = Some W_1df64.
Proof. vm_refl. Qed.
Lemma D_1df64 : decode_any W_1df64 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df68 : bv 32 := 0x00e34833.
Lemma F_1df68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5d4)%Z)) : word) = Some W_1df68.
Proof. vm_refl. Qed.
Lemma D_1df68 : decode_any W_1df68 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df6c : bv 32 := 0x0ff87813.
Lemma F_1df6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5d8)%Z)) : word) = Some W_1df6c.
Proof. vm_refl. Qed.
Lemma D_1df6c : decode_any W_1df6c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df70 : bv 32 := 0x00281813.
Lemma F_1df70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5dc)%Z)) : word) = Some W_1df70.
Proof. vm_refl. Qed.
Lemma D_1df70 : decode_any W_1df70 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df74 : bv 32 := 0x01050833.
Lemma F_1df74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5e0)%Z)) : word) = Some W_1df74.
Proof. vm_refl. Qed.
Lemma D_1df74 : decode_any W_1df74 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df78 : bv 32 := 0x00086803.
Lemma F_1df78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5e4)%Z)) : word) = Some W_1df78.
Proof. vm_refl. Qed.
Lemma D_1df78 : decode_any W_1df78 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df7c : bv 32 := 0xff860613.
Lemma F_1df7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5e8)%Z)) : word) = Some W_1df7c.
Proof. vm_refl. Qed.
Lemma D_1df7c : decode_any W_1df7c = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df80 : bv 32 := 0x00875713.
Lemma F_1df80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5ec)%Z)) : word) = Some W_1df80.
Proof. vm_refl. Qed.
Lemma D_1df80 : decode_any W_1df80 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df84 : bv 32 := 0x00858593.
Lemma F_1df84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5f0)%Z)) : word) = Some W_1df84.
Proof. vm_refl. Qed.
Lemma D_1df84 : decode_any W_1df84 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df88 : bv 32 := 0x01074733.
Lemma F_1df88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5f4)%Z)) : word) = Some W_1df88.
Proof. vm_refl. Qed.
Lemma D_1df88 : decode_any W_1df88 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df8c : bv 32 := 0xeec7ece3.
Lemma F_1df8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5f8)%Z)) : word) = Some W_1df8c.
Proof. vm_refl. Qed.
Lemma D_1df8c : decode_any W_1df8c = Some (Branch BC_LTU 15 12 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df90 : bv 32 := 0x0206d693.
Lemma F_1df90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x5fc)%Z)) : word) = Some W_1df90.
Proof. vm_refl. Qed.
Lemma D_1df90 : decode_any W_1df90 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df94 : bv 32 := 0x02060a63.
Lemma F_1df94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x600)%Z)) : word) = Some W_1df94.
Proof. vm_refl. Qed.
Lemma D_1df94 : decode_any W_1df94 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df98 : bv 32 := 0x00c58633.
Lemma F_1df98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x604)%Z)) : word) = Some W_1df98.
Proof. vm_refl. Qed.
Lemma D_1df98 : decode_any W_1df98 = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1df9c : bv 32 := 0x0005c783.
Lemma F_1df9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x608)%Z)) : word) = Some W_1df9c.
Proof. vm_refl. Qed.
Lemma D_1df9c : decode_any W_1df9c = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa0 : bv 32 := 0x00e7c7b3.
Lemma F_1dfa0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x60c)%Z)) : word) = Some W_1dfa0.
Proof. vm_refl. Qed.
Lemma D_1dfa0 : decode_any W_1dfa0 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa4 : bv 32 := 0x0ff7f793.
Lemma F_1dfa4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x610)%Z)) : word) = Some W_1dfa4.
Proof. vm_refl. Qed.
Lemma D_1dfa4 : decode_any W_1dfa4 = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfa8 : bv 32 := 0x00279793.
Lemma F_1dfa8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x614)%Z)) : word) = Some W_1dfa8.
Proof. vm_refl. Qed.
Lemma D_1dfa8 : decode_any W_1dfa8 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfac : bv 32 := 0x00f507b3.
Lemma F_1dfac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x618)%Z)) : word) = Some W_1dfac.
Proof. vm_refl. Qed.
Lemma D_1dfac : decode_any W_1dfac = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb0 : bv 32 := 0x0007e783.
Lemma F_1dfb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x61c)%Z)) : word) = Some W_1dfb0.
Proof. vm_refl. Qed.
Lemma D_1dfb0 : decode_any W_1dfb0 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb4 : bv 32 := 0x00875713.
Lemma F_1dfb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x620)%Z)) : word) = Some W_1dfb4.
Proof. vm_refl. Qed.
Lemma D_1dfb4 : decode_any W_1dfb4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfb8 : bv 32 := 0x00158813.
Lemma F_1dfb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x624)%Z)) : word) = Some W_1dfb8.
Proof. vm_refl. Qed.
Lemma D_1dfb8 : decode_any W_1dfb8 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfbc : bv 32 := 0x00f74733.
Lemma F_1dfbc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x628)%Z)) : word) = Some W_1dfbc.
Proof. vm_refl. Qed.
Lemma D_1dfbc : decode_any W_1dfbc = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc0 : bv 32 := 0x00080593.
Lemma F_1dfc0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x62c)%Z)) : word) = Some W_1dfc0.
Proof. vm_refl. Qed.
Lemma D_1dfc0 : decode_any W_1dfc0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc4 : bv 32 := 0xfcc81ce3.
Lemma F_1dfc4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x630)%Z)) : word) = Some W_1dfc4.
Proof. vm_refl. Qed.
Lemma D_1dfc4 : decode_any W_1dfc4 = Some (Branch BC_NE 16 12 8152, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfc8 : bv 32 := 0x00d74533.
Lemma F_1dfc8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x634)%Z)) : word) = Some W_1dfc8.
Proof. vm_refl. Qed.
Lemma D_1dfc8 : decode_any W_1dfc8 = Some (Op ALU_XOR 10 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfcc : bv 32 := 0x04813403.
Lemma F_1dfcc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x638)%Z)) : word) = Some W_1dfcc.
Proof. vm_refl. Qed.
Lemma D_1dfcc : decode_any W_1dfcc = Some (Load SZ8 true 8 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd0 : bv 32 := 0x04013483.
Lemma F_1dfd0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x63c)%Z)) : word) = Some W_1dfd0.
Proof. vm_refl. Qed.
Lemma D_1dfd0 : decode_any W_1dfd0 = Some (Load SZ8 true 9 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd4 : bv 32 := 0x03813903.
Lemma F_1dfd4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x640)%Z)) : word) = Some W_1dfd4.
Proof. vm_refl. Qed.
Lemma D_1dfd4 : decode_any W_1dfd4 = Some (Load SZ8 true 18 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfd8 : bv 32 := 0x03013983.
Lemma F_1dfd8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x644)%Z)) : word) = Some W_1dfd8.
Proof. vm_refl. Qed.
Lemma D_1dfd8 : decode_any W_1dfd8 = Some (Load SZ8 true 19 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfdc : bv 32 := 0x02813a03.
Lemma F_1dfdc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x648)%Z)) : word) = Some W_1dfdc.
Proof. vm_refl. Qed.
Lemma D_1dfdc : decode_any W_1dfdc = Some (Load SZ8 true 20 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe0 : bv 32 := 0x02013a83.
Lemma F_1dfe0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x64c)%Z)) : word) = Some W_1dfe0.
Proof. vm_refl. Qed.
Lemma D_1dfe0 : decode_any W_1dfe0 = Some (Load SZ8 true 21 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe4 : bv 32 := 0x01813b03.
Lemma F_1dfe4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x650)%Z)) : word) = Some W_1dfe4.
Proof. vm_refl. Qed.
Lemma D_1dfe4 : decode_any W_1dfe4 = Some (Load SZ8 true 22 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfe8 : bv 32 := 0x01013b83.
Lemma F_1dfe8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x654)%Z)) : word) = Some W_1dfe8.
Proof. vm_refl. Qed.
Lemma D_1dfe8 : decode_any W_1dfe8 = Some (Load SZ8 true 23 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dfec : bv 32 := 0x00813c03.
Lemma F_1dfec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x658)%Z)) : word) = Some W_1dfec.
Proof. vm_refl. Qed.
Lemma D_1dfec : decode_any W_1dfec = Some (Load SZ8 true 24 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff0 : bv 32 := 0x05010113.
Lemma F_1dff0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x65c)%Z)) : word) = Some W_1dff0.
Proof. vm_refl. Qed.
Lemma D_1dff0 : decode_any W_1dff0 = Some (OpImm ALU_ADD 2 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff4 : bv 32 := 0x00008067.
Lemma F_1dff4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_z + 0x660)%Z)) : word) = Some W_1dff4.
Proof. vm_refl. Qed.
Lemma D_1dff4 : decode_any W_1dff4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dff8 : bv 32 := 0x02061613.
Lemma F_1dff8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32 + 0x0)%Z)) : word) = Some W_1dff8.
Proof. vm_refl. Qed.
Lemma D_1dff8 : decode_any W_1dff8 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1dffc : bv 32 := 0x02065613.
Lemma F_1dffc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32 + 0x4)%Z)) : word) = Some W_1dffc.
Proof. vm_refl. Qed.
Lemma D_1dffc : decode_any W_1dffc = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1e000 : bv 32 := 0x995ff06f.
Lemma F_1e000 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32 + 0x8)%Z)) : word) = Some W_1e000.
Proof. vm_refl. Qed.
Lemma D_1e000 : decode_any W_1e000 = Some (Jal 0 2095508, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d230 : bv 32 := 0x0105569b.
Lemma F_1d230 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x0)%Z)) : word) = Some W_1d230.
Proof. vm_refl. Qed.
Lemma D_1d230 : decode_any W_1d230 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d234 : bv 32 := 0x03051713.
Lemma F_1d234 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x4)%Z)) : word) = Some W_1d234.
Proof. vm_refl. Qed.
Lemma D_1d234 : decode_any W_1d234 = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d238 : bv 32 := 0x00100513.
Lemma F_1d238 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x8)%Z)) : word) = Some W_1d238.
Proof. vm_refl. Qed.
Lemma D_1d238 : decode_any W_1d238 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d23c : bv 32 := 0x03075713.
Lemma F_1d23c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xc)%Z)) : word) = Some W_1d23c.
Proof. vm_refl. Qed.
Lemma D_1d23c : decode_any W_1d23c = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d240 : bv 32 := 0x04a61a63.
Lemma F_1d240 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x10)%Z)) : word) = Some W_1d240.
Proof. vm_refl. Qed.
Lemma D_1d240 : decode_any W_1d240 = Some (Branch BC_NE 12 10 84, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d244 : bv 32 := 0x0005c503.
Lemma F_1d244 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x14)%Z)) : word) = Some W_1d244.
Proof. vm_refl. Qed.
Lemma D_1d244 : decode_any W_1d244 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d248 : bv 32 := 0x000105b7.
Lemma F_1d248 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x18)%Z)) : word) = Some W_1d248.
Proof. vm_refl. Qed.
Lemma D_1d248 : decode_any W_1d248 = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d24c : bv 32 := 0xffff0637.
Lemma F_1d24c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1c)%Z)) : word) = Some W_1d24c.
Proof. vm_refl. Qed.
Lemma D_1d24c : decode_any W_1d24c = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d250 : bv 32 := 0xff05859b.
Lemma F_1d250 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x20)%Z)) : word) = Some W_1d250.
Proof. vm_refl. Qed.
Lemma D_1d250 : decode_any W_1d250 = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d254 : bv 32 := 0x00f6061b.
Lemma F_1d254 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x24)%Z)) : word) = Some W_1d254.
Proof. vm_refl. Qed.
Lemma D_1d254 : decode_any W_1d254 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d258 : bv 32 := 0x00a70533.
Lemma F_1d258 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x28)%Z)) : word) = Some W_1d258.
Proof. vm_refl. Qed.
Lemma D_1d258 : decode_any W_1d258 = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d25c : bv 32 := 0x00a5b733.
Lemma F_1d25c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2c)%Z)) : word) = Some W_1d25c.
Proof. vm_refl. Qed.
Lemma D_1d25c : decode_any W_1d25c = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d260 : bv 32 := 0x40e00733.
Lemma F_1d260 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x30)%Z)) : word) = Some W_1d260.
Proof. vm_refl. Qed.
Lemma D_1d260 : decode_any W_1d260 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d264 : bv 32 := 0x00c77633.
Lemma F_1d264 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x34)%Z)) : word) = Some W_1d264.
Proof. vm_refl. Qed.
Lemma D_1d264 : decode_any W_1d264 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d268 : bv 32 := 0xf000f737.
Lemma F_1d268 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x38)%Z)) : word) = Some W_1d268.
Proof. vm_refl. Qed.
Lemma D_1d268 : decode_any W_1d268 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d26c : bv 32 := 0x00c50533.
Lemma F_1d26c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3c)%Z)) : word) = Some W_1d26c.
Proof. vm_refl. Qed.
Lemma D_1d26c : decode_any W_1d26c = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d270 : bv 32 := 0x00d506b3.
Lemma F_1d270 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x40)%Z)) : word) = Some W_1d270.
Proof. vm_refl. Qed.
Lemma D_1d270 : decode_any W_1d270 = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d274 : bv 32 := 0x00d5b5b3.
Lemma F_1d274 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x44)%Z)) : word) = Some W_1d274.
Proof. vm_refl. Qed.
Lemma D_1d274 : decode_any W_1d274 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d278 : bv 32 := 0x01069693.
Lemma F_1d278 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x48)%Z)) : word) = Some W_1d278.
Proof. vm_refl. Qed.
Lemma D_1d278 : decode_any W_1d278 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d27c : bv 32 := 0x40b005b3.
Lemma F_1d27c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x4c)%Z)) : word) = Some W_1d27c.
Proof. vm_refl. Qed.
Lemma D_1d27c : decode_any W_1d27c = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d280 : bv 32 := 0x00471713.
Lemma F_1d280 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x50)%Z)) : word) = Some W_1d280.
Proof. vm_refl. Qed.
Lemma D_1d280 : decode_any W_1d280 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d284 : bv 32 := 0x00e5f5b3.
Lemma F_1d284 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x54)%Z)) : word) = Some W_1d284.
Proof. vm_refl. Qed.
Lemma D_1d284 : decode_any W_1d284 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d288 : bv 32 := 0x00b685b3.
Lemma F_1d288 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x58)%Z)) : word) = Some W_1d288.
Proof. vm_refl. Qed.
Lemma D_1d288 : decode_any W_1d288 = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d28c : bv 32 := 0x00a5e533.
Lemma F_1d28c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x5c)%Z)) : word) = Some W_1d28c.
Proof. vm_refl. Qed.
Lemma D_1d28c : decode_any W_1d28c = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d290 : bv 32 := 0x00008067.
Lemma F_1d290 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x60)%Z)) : word) = Some W_1d290.
Proof. vm_refl. Qed.
Lemma D_1d290 : decode_any W_1d290 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d294 : bv 32 := 0xfe058ee3.
Lemma F_1d294 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x64)%Z)) : word) = Some W_1d294.
Proof. vm_refl. Qed.
Lemma D_1d294 : decode_any W_1d294 = Some (Branch BC_EQ 11 0 8188, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d298 : bv 32 := 0xfe010113.
Lemma F_1d298 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x68)%Z)) : word) = Some W_1d298.
Proof. vm_refl. Qed.
Lemma D_1d298 : decode_any W_1d298 = Some (OpImm ALU_ADD 2 2 4064, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d29c : bv 32 := 0x00813c23.
Lemma F_1d29c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x6c)%Z)) : word) = Some W_1d29c.
Proof. vm_refl. Qed.
Lemma D_1d29c : decode_any W_1d29c = Some (Store SZ8 2 8 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2a0 : bv 32 := 0x00913823.
Lemma F_1d2a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x70)%Z)) : word) = Some W_1d2a0.
Proof. vm_refl. Qed.
Lemma D_1d2a0 : decode_any W_1d2a0 = Some (Store SZ8 2 9 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2a4 : bv 32 := 0x01213423.
Lemma F_1d2a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x74)%Z)) : word) = Some W_1d2a4.
Proof. vm_refl. Qed.
Lemma D_1d2a4 : decode_any W_1d2a4 = Some (Store SZ8 2 18 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2a8 : bv 32 := 0x01000513.
Lemma F_1d2a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x78)%Z)) : word) = Some W_1d2a8.
Proof. vm_refl. Qed.
Lemma D_1d2a8 : decode_any W_1d2a8 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2ac : bv 32 := 0x08a67463.
Lemma F_1d2ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x7c)%Z)) : word) = Some W_1d2ac.
Proof. vm_refl. Qed.
Lemma D_1d2ac : decode_any W_1d2ac = Some (Branch BC_GEU 12 10 136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2b0 : bv 32 := 0x02060063.
Lemma F_1d2b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x80)%Z)) : word) = Some W_1d2b0.
Proof. vm_refl. Qed.
Lemma D_1d2b0 : decode_any W_1d2b0 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2b4 : bv 32 := 0x00c58633.
Lemma F_1d2b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x84)%Z)) : word) = Some W_1d2b4.
Proof. vm_refl. Qed.
Lemma D_1d2b4 : decode_any W_1d2b4 = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2b8 : bv 32 := 0x0005c503.
Lemma F_1d2b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x88)%Z)) : word) = Some W_1d2b8.
Proof. vm_refl. Qed.
Lemma D_1d2b8 : decode_any W_1d2b8 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2bc : bv 32 := 0x00158793.
Lemma F_1d2bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x8c)%Z)) : word) = Some W_1d2bc.
Proof. vm_refl. Qed.
Lemma D_1d2bc : decode_any W_1d2bc = Some (OpImm ALU_ADD 15 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2c0 : bv 32 := 0x00a70733.
Lemma F_1d2c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x90)%Z)) : word) = Some W_1d2c0.
Proof. vm_refl. Qed.
Lemma D_1d2c0 : decode_any W_1d2c0 = Some (Op ALU_ADD 14 14 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2c4 : bv 32 := 0x00d706b3.
Lemma F_1d2c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x94)%Z)) : word) = Some W_1d2c4.
Proof. vm_refl. Qed.
Lemma D_1d2c4 : decode_any W_1d2c4 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2c8 : bv 32 := 0x00078593.
Lemma F_1d2c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x98)%Z)) : word) = Some W_1d2c8.
Proof. vm_refl. Qed.
Lemma D_1d2c8 : decode_any W_1d2c8 = Some (OpImm ALU_ADD 11 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2cc : bv 32 := 0xfec796e3.
Lemma F_1d2cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x9c)%Z)) : word) = Some W_1d2cc.
Proof. vm_refl. Qed.
Lemma D_1d2cc : decode_any W_1d2cc = Some (Branch BC_NE 15 12 8172, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2d0 : bv 32 := 0x00010537.
Lemma F_1d2d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xa0)%Z)) : word) = Some W_1d2d0.
Proof. vm_refl. Qed.
Lemma D_1d2d0 : decode_any W_1d2d0 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2d4 : bv 32 := 0xffff05b7.
Lemma F_1d2d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xa4)%Z)) : word) = Some W_1d2d4.
Proof. vm_refl. Qed.
Lemma D_1d2d4 : decode_any W_1d2d4 = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2d8 : bv 32 := 0xffff5617.
Lemma F_1d2d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xa8)%Z)) : word) = Some W_1d2d8.
Proof. vm_refl. Qed.
Lemma D_1d2d8 : decode_any W_1d2d8 = Some (Auipc 12 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2dc : bv 32 := 0xff05079b.
Lemma F_1d2dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xac)%Z)) : word) = Some W_1d2dc.
Proof. vm_refl. Qed.
Lemma D_1d2dc : decode_any W_1d2dc = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2e0 : bv 32 := 0x00f5859b.
Lemma F_1d2e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xb0)%Z)) : word) = Some W_1d2e0.
Proof. vm_refl. Qed.
Lemma D_1d2e0 : decode_any W_1d2e0 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2e4 : bv 32 := 0xb7863603.
Lemma F_1d2e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xb4)%Z)) : word) = Some W_1d2e4.
Proof. vm_refl. Qed.
Lemma D_1d2e4 : decode_any W_1d2e4 = Some (Load SZ8 true 12 12 2936, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2e8 : bv 32 := 0x00e7b7b3.
Lemma F_1d2e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xb8)%Z)) : word) = Some W_1d2e8.
Proof. vm_refl. Qed.
Lemma D_1d2e8 : decode_any W_1d2e8 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2ec : bv 32 := 0x40f007b3.
Lemma F_1d2ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xbc)%Z)) : word) = Some W_1d2ec.
Proof. vm_refl. Qed.
Lemma D_1d2ec : decode_any W_1d2ec = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2f0 : bv 32 := 0x00b7f5b3.
Lemma F_1d2f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xc0)%Z)) : word) = Some W_1d2f0.
Proof. vm_refl. Qed.
Lemma D_1d2f0 : decode_any W_1d2f0 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2f4 : bv 32 := 0x00b705b3.
Lemma F_1d2f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xc4)%Z)) : word) = Some W_1d2f4.
Proof. vm_refl. Qed.
Lemma D_1d2f4 : decode_any W_1d2f4 = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2f8 : bv 32 := 0x02c6b633.
Lemma F_1d2f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xc8)%Z)) : word) = Some W_1d2f8.
Proof. vm_refl. Qed.
Lemma D_1d2f8 : decode_any W_1d2f8 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d2fc : bv 32 := 0x40c68733.
Lemma F_1d2fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xcc)%Z)) : word) = Some W_1d2fc.
Proof. vm_refl. Qed.
Lemma D_1d2fc : decode_any W_1d2fc = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d300 : bv 32 := 0x00175713.
Lemma F_1d300 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xd0)%Z)) : word) = Some W_1d300.
Proof. vm_refl. Qed.
Lemma D_1d300 : decode_any W_1d300 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d304 : bv 32 := 0x00c70633.
Lemma F_1d304 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xd4)%Z)) : word) = Some W_1d304.
Proof. vm_refl. Qed.
Lemma D_1d304 : decode_any W_1d304 = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d308 : bv 32 := 0x00f65613.
Lemma F_1d308 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xd8)%Z)) : word) = Some W_1d308.
Proof. vm_refl. Qed.
Lemma D_1d308 : decode_any W_1d308 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d30c : bv 32 := 0xff15051b.
Lemma F_1d30c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xdc)%Z)) : word) = Some W_1d30c.
Proof. vm_refl. Qed.
Lemma D_1d30c : decode_any W_1d30c = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d310 : bv 32 := 0x02a60533.
Lemma F_1d310 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xe0)%Z)) : word) = Some W_1d310.
Proof. vm_refl. Qed.
Lemma D_1d310 : decode_any W_1d310 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d314 : bv 32 := 0x40a686b3.
Lemma F_1d314 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xe4)%Z)) : word) = Some W_1d314.
Proof. vm_refl. Qed.
Lemma D_1d314 : decode_any W_1d314 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d318 : bv 32 := 0x01069513.
Lemma F_1d318 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xe8)%Z)) : word) = Some W_1d318.
Proof. vm_refl. Qed.
Lemma D_1d318 : decode_any W_1d318 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d31c : bv 32 := 0x00b56533.
Lemma F_1d31c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xec)%Z)) : word) = Some W_1d31c.
Proof. vm_refl. Qed.
Lemma D_1d31c : decode_any W_1d31c = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d320 : bv 32 := 0x01813403.
Lemma F_1d320 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xf0)%Z)) : word) = Some W_1d320.
Proof. vm_refl. Qed.
Lemma D_1d320 : decode_any W_1d320 = Some (Load SZ8 true 8 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d324 : bv 32 := 0x01013483.
Lemma F_1d324 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xf4)%Z)) : word) = Some W_1d324.
Proof. vm_refl. Qed.
Lemma D_1d324 : decode_any W_1d324 = Some (Load SZ8 true 9 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d328 : bv 32 := 0x00813903.
Lemma F_1d328 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xf8)%Z)) : word) = Some W_1d328.
Proof. vm_refl. Qed.
Lemma D_1d328 : decode_any W_1d328 = Some (Load SZ8 true 18 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d32c : bv 32 := 0x02010113.
Lemma F_1d32c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0xfc)%Z)) : word) = Some W_1d32c.
Proof. vm_refl. Qed.
Lemma D_1d32c : decode_any W_1d32c = Some (OpImm ALU_ADD 2 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d330 : bv 32 := 0x00008067.
Lemma F_1d330 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x100)%Z)) : word) = Some W_1d330.
Proof. vm_refl. Qed.
Lemma D_1d330 : decode_any W_1d330 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d334 : bv 32 := 0x00465793.
Lemma F_1d334 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x104)%Z)) : word) = Some W_1d334.
Proof. vm_refl. Qed.
Lemma D_1d334 : decode_any W_1d334 = Some (ShiftImm ALU_SRL 15 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d338 : bv 32 := 0x15b00813.
Lemma F_1d338 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x108)%Z)) : word) = Some W_1d338.
Proof. vm_refl. Qed.
Lemma D_1d338 : decode_any W_1d338 = Some (OpImm ALU_ADD 16 0 347, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d33c : bv 32 := 0xffff5517.
Lemma F_1d33c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x10c)%Z)) : word) = Some W_1d33c.
Proof. vm_refl. Qed.
Lemma D_1d33c : decode_any W_1d33c = Some (Auipc 10 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d340 : bv 32 := 0x1707e063.
Lemma F_1d340 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x110)%Z)) : word) = Some W_1d340.
Proof. vm_refl. Qed.
Lemma D_1d340 : decode_any W_1d340 = Some (Branch BC_LTU 15 16 352, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d344 : bv 32 := 0x00000813.
Lemma F_1d344 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x114)%Z)) : word) = Some W_1d344.
Proof. vm_refl. Qed.
Lemma D_1d344 : decode_any W_1d344 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d348 : bv 32 := 0x000017b7.
Lemma F_1d348 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x118)%Z)) : word) = Some W_1d348.
Proof. vm_refl. Qed.
Lemma D_1d348 : decode_any W_1d348 = Some (Lui 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d34c : bv 32 := 0xfffff337.
Lemma F_1d34c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x11c)%Z)) : word) = Some W_1d34c.
Proof. vm_refl. Qed.
Lemma D_1d34c : decode_any W_1d34c = Some (Lui 6 1048575, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d350 : bv 32 := 0xb1453883.
Lemma F_1d350 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x120)%Z)) : word) = Some W_1d350.
Proof. vm_refl. Qed.
Lemma D_1d350 : decode_any W_1d350 = Some (Load SZ8 true 17 10 2836, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d354 : bv 32 := 0x5b07829b.
Lemma F_1d354 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x124)%Z)) : word) = Some W_1d354.
Proof. vm_refl. Qed.
Lemma D_1d354 : decode_any W_1d354 = Some (OpImm32 5 15 1456, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d358 : bv 32 := 0xa503031b.
Lemma F_1d358 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x128)%Z)) : word) = Some W_1d358.
Proof. vm_refl. Qed.
Lemma D_1d358 : decode_any W_1d358 = Some (OpImm32 6 6 2640, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d35c : bv 32 := 0x000103b7.
Lemma F_1d35c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x12c)%Z)) : word) = Some W_1d35c.
Proof. vm_refl. Qed.
Lemma D_1d35c : decode_any W_1d35c = Some (Lui 7 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d360 : bv 32 := 0xff13839b.
Lemma F_1d360 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x130)%Z)) : word) = Some W_1d360.
Proof. vm_refl. Qed.
Lemma D_1d360 : decode_any W_1d360 = Some (OpImm32 7 7 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d364 : bv 32 := 0x15a00e13.
Lemma F_1d364 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x134)%Z)) : word) = Some W_1d364.
Proof. vm_refl. Qed.
Lemma D_1d364 : decode_any W_1d364 = Some (OpImm ALU_ADD 28 0 346, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d368 : bv 32 := 0x00058793.
Lemma F_1d368 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x138)%Z)) : word) = Some W_1d368.
Proof. vm_refl. Qed.
Lemma D_1d368 : decode_any W_1d368 = Some (OpImm ALU_ADD 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d36c : bv 32 := 0x02580eb3.
Lemma F_1d36c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x13c)%Z)) : word) = Some W_1d36c.
Proof. vm_refl. Qed.
Lemma D_1d36c : decode_any W_1d36c = Some (Mul M_MUL 29 16 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d370 : bv 32 := 0x005e8eb3.
Lemma F_1d370 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x140)%Z)) : word) = Some W_1d370.
Proof. vm_refl. Qed.
Lemma D_1d370 : decode_any W_1d370 = Some (Op ALU_ADD 29 29 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d374 : bv 32 := 0x01d58eb3.
Lemma F_1d374 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x144)%Z)) : word) = Some W_1d374.
Proof. vm_refl. Qed.
Lemma D_1d374 : decode_any W_1d374 = Some (Op ALU_ADD 29 11 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d378 : bv 32 := 0x00660633.
Lemma F_1d378 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x148)%Z)) : word) = Some W_1d378.
Proof. vm_refl. Qed.
Lemma D_1d378 : decode_any W_1d378 = Some (Op ALU_ADD 12 12 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d37c : bv 32 := 0x00078f13.
Lemma F_1d37c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x14c)%Z)) : word) = Some W_1d37c.
Proof. vm_refl. Qed.
Lemma D_1d37c : decode_any W_1d37c = Some (OpImm ALU_ADD 30 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d380 : bv 32 := 0x000f4f83.
Lemma F_1d380 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x150)%Z)) : word) = Some W_1d380.
Proof. vm_refl. Qed.
Lemma D_1d380 : decode_any W_1d380 = Some (Load SZ1 false 31 30 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d384 : bv 32 := 0x001f4403.
Lemma F_1d384 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x154)%Z)) : word) = Some W_1d384.
Proof. vm_refl. Qed.
Lemma D_1d384 : decode_any W_1d384 = Some (Load SZ1 false 8 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d388 : bv 32 := 0x002f4483.
Lemma F_1d388 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x158)%Z)) : word) = Some W_1d388.
Proof. vm_refl. Qed.
Lemma D_1d388 : decode_any W_1d388 = Some (Load SZ1 false 9 30 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d38c : bv 32 := 0x003f4903.
Lemma F_1d38c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x15c)%Z)) : word) = Some W_1d38c.
Proof. vm_refl. Qed.
Lemma D_1d38c : decode_any W_1d38c = Some (Load SZ1 false 18 30 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d390 : bv 32 := 0x01f70733.
Lemma F_1d390 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x160)%Z)) : word) = Some W_1d390.
Proof. vm_refl. Qed.
Lemma D_1d390 : decode_any W_1d390 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d394 : bv 32 := 0x00d706b3.
Lemma F_1d394 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x164)%Z)) : word) = Some W_1d394.
Proof. vm_refl. Qed.
Lemma D_1d394 : decode_any W_1d394 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d398 : bv 32 := 0x00870733.
Lemma F_1d398 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x168)%Z)) : word) = Some W_1d398.
Proof. vm_refl. Qed.
Lemma D_1d398 : decode_any W_1d398 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d39c : bv 32 := 0x00e686b3.
Lemma F_1d39c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x16c)%Z)) : word) = Some W_1d39c.
Proof. vm_refl. Qed.
Lemma D_1d39c : decode_any W_1d39c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3a0 : bv 32 := 0x00970733.
Lemma F_1d3a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x170)%Z)) : word) = Some W_1d3a0.
Proof. vm_refl. Qed.
Lemma D_1d3a0 : decode_any W_1d3a0 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3a4 : bv 32 := 0x00e686b3.
Lemma F_1d3a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x174)%Z)) : word) = Some W_1d3a4.
Proof. vm_refl. Qed.
Lemma D_1d3a4 : decode_any W_1d3a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3a8 : bv 32 := 0x01270733.
Lemma F_1d3a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x178)%Z)) : word) = Some W_1d3a8.
Proof. vm_refl. Qed.
Lemma D_1d3a8 : decode_any W_1d3a8 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3ac : bv 32 := 0x004f4f83.
Lemma F_1d3ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x17c)%Z)) : word) = Some W_1d3ac.
Proof. vm_refl. Qed.
Lemma D_1d3ac : decode_any W_1d3ac = Some (Load SZ1 false 31 30 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3b0 : bv 32 := 0x005f4403.
Lemma F_1d3b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x180)%Z)) : word) = Some W_1d3b0.
Proof. vm_refl. Qed.
Lemma D_1d3b0 : decode_any W_1d3b0 = Some (Load SZ1 false 8 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3b4 : bv 32 := 0x006f4483.
Lemma F_1d3b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x184)%Z)) : word) = Some W_1d3b4.
Proof. vm_refl. Qed.
Lemma D_1d3b4 : decode_any W_1d3b4 = Some (Load SZ1 false 9 30 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3b8 : bv 32 := 0x007f4903.
Lemma F_1d3b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x188)%Z)) : word) = Some W_1d3b8.
Proof. vm_refl. Qed.
Lemma D_1d3b8 : decode_any W_1d3b8 = Some (Load SZ1 false 18 30 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3bc : bv 32 := 0x00e686b3.
Lemma F_1d3bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x18c)%Z)) : word) = Some W_1d3bc.
Proof. vm_refl. Qed.
Lemma D_1d3bc : decode_any W_1d3bc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3c0 : bv 32 := 0x01f70733.
Lemma F_1d3c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x190)%Z)) : word) = Some W_1d3c0.
Proof. vm_refl. Qed.
Lemma D_1d3c0 : decode_any W_1d3c0 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3c4 : bv 32 := 0x00e686b3.
Lemma F_1d3c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x194)%Z)) : word) = Some W_1d3c4.
Proof. vm_refl. Qed.
Lemma D_1d3c4 : decode_any W_1d3c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3c8 : bv 32 := 0x00870733.
Lemma F_1d3c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x198)%Z)) : word) = Some W_1d3c8.
Proof. vm_refl. Qed.
Lemma D_1d3c8 : decode_any W_1d3c8 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3cc : bv 32 := 0x00e686b3.
Lemma F_1d3cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x19c)%Z)) : word) = Some W_1d3cc.
Proof. vm_refl. Qed.
Lemma D_1d3cc : decode_any W_1d3cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3d0 : bv 32 := 0x00970733.
Lemma F_1d3d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1a0)%Z)) : word) = Some W_1d3d0.
Proof. vm_refl. Qed.
Lemma D_1d3d0 : decode_any W_1d3d0 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3d4 : bv 32 := 0x00e686b3.
Lemma F_1d3d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1a4)%Z)) : word) = Some W_1d3d4.
Proof. vm_refl. Qed.
Lemma D_1d3d4 : decode_any W_1d3d4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3d8 : bv 32 := 0x01270733.
Lemma F_1d3d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1a8)%Z)) : word) = Some W_1d3d8.
Proof. vm_refl. Qed.
Lemma D_1d3d8 : decode_any W_1d3d8 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3dc : bv 32 := 0x008f4f83.
Lemma F_1d3dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1ac)%Z)) : word) = Some W_1d3dc.
Proof. vm_refl. Qed.
Lemma D_1d3dc : decode_any W_1d3dc = Some (Load SZ1 false 31 30 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3e0 : bv 32 := 0x009f4403.
Lemma F_1d3e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1b0)%Z)) : word) = Some W_1d3e0.
Proof. vm_refl. Qed.
Lemma D_1d3e0 : decode_any W_1d3e0 = Some (Load SZ1 false 8 30 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3e4 : bv 32 := 0x00af4483.
Lemma F_1d3e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1b4)%Z)) : word) = Some W_1d3e4.
Proof. vm_refl. Qed.
Lemma D_1d3e4 : decode_any W_1d3e4 = Some (Load SZ1 false 9 30 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3e8 : bv 32 := 0x00bf4903.
Lemma F_1d3e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1b8)%Z)) : word) = Some W_1d3e8.
Proof. vm_refl. Qed.
Lemma D_1d3e8 : decode_any W_1d3e8 = Some (Load SZ1 false 18 30 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3ec : bv 32 := 0x00e686b3.
Lemma F_1d3ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1bc)%Z)) : word) = Some W_1d3ec.
Proof. vm_refl. Qed.
Lemma D_1d3ec : decode_any W_1d3ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3f0 : bv 32 := 0x01f70733.
Lemma F_1d3f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1c0)%Z)) : word) = Some W_1d3f0.
Proof. vm_refl. Qed.
Lemma D_1d3f0 : decode_any W_1d3f0 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3f4 : bv 32 := 0x00e686b3.
Lemma F_1d3f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1c4)%Z)) : word) = Some W_1d3f4.
Proof. vm_refl. Qed.
Lemma D_1d3f4 : decode_any W_1d3f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3f8 : bv 32 := 0x00870733.
Lemma F_1d3f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1c8)%Z)) : word) = Some W_1d3f8.
Proof. vm_refl. Qed.
Lemma D_1d3f8 : decode_any W_1d3f8 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d3fc : bv 32 := 0x00e686b3.
Lemma F_1d3fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1cc)%Z)) : word) = Some W_1d3fc.
Proof. vm_refl. Qed.
Lemma D_1d3fc : decode_any W_1d3fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d400 : bv 32 := 0x00970733.
Lemma F_1d400 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1d0)%Z)) : word) = Some W_1d400.
Proof. vm_refl. Qed.
Lemma D_1d400 : decode_any W_1d400 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d404 : bv 32 := 0x00e686b3.
Lemma F_1d404 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1d4)%Z)) : word) = Some W_1d404.
Proof. vm_refl. Qed.
Lemma D_1d404 : decode_any W_1d404 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d408 : bv 32 := 0x01270733.
Lemma F_1d408 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1d8)%Z)) : word) = Some W_1d408.
Proof. vm_refl. Qed.
Lemma D_1d408 : decode_any W_1d408 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d40c : bv 32 := 0x00cf4f83.
Lemma F_1d40c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1dc)%Z)) : word) = Some W_1d40c.
Proof. vm_refl. Qed.
Lemma D_1d40c : decode_any W_1d40c = Some (Load SZ1 false 31 30 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d410 : bv 32 := 0x00df4403.
Lemma F_1d410 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1e0)%Z)) : word) = Some W_1d410.
Proof. vm_refl. Qed.
Lemma D_1d410 : decode_any W_1d410 = Some (Load SZ1 false 8 30 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d414 : bv 32 := 0x00ef4483.
Lemma F_1d414 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1e4)%Z)) : word) = Some W_1d414.
Proof. vm_refl. Qed.
Lemma D_1d414 : decode_any W_1d414 = Some (Load SZ1 false 9 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d418 : bv 32 := 0x00ff4903.
Lemma F_1d418 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1e8)%Z)) : word) = Some W_1d418.
Proof. vm_refl. Qed.
Lemma D_1d418 : decode_any W_1d418 = Some (Load SZ1 false 18 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d41c : bv 32 := 0x00e686b3.
Lemma F_1d41c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1ec)%Z)) : word) = Some W_1d41c.
Proof. vm_refl. Qed.
Lemma D_1d41c : decode_any W_1d41c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d420 : bv 32 := 0x01f70733.
Lemma F_1d420 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1f0)%Z)) : word) = Some W_1d420.
Proof. vm_refl. Qed.
Lemma D_1d420 : decode_any W_1d420 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d424 : bv 32 := 0x00e686b3.
Lemma F_1d424 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1f4)%Z)) : word) = Some W_1d424.
Proof. vm_refl. Qed.
Lemma D_1d424 : decode_any W_1d424 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d428 : bv 32 := 0x00870733.
Lemma F_1d428 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1f8)%Z)) : word) = Some W_1d428.
Proof. vm_refl. Qed.
Lemma D_1d428 : decode_any W_1d428 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d42c : bv 32 := 0x00e686b3.
Lemma F_1d42c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x1fc)%Z)) : word) = Some W_1d42c.
Proof. vm_refl. Qed.
Lemma D_1d42c : decode_any W_1d42c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d430 : bv 32 := 0x00970733.
Lemma F_1d430 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x200)%Z)) : word) = Some W_1d430.
Proof. vm_refl. Qed.
Lemma D_1d430 : decode_any W_1d430 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d434 : bv 32 := 0x00e686b3.
Lemma F_1d434 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x204)%Z)) : word) = Some W_1d434.
Proof. vm_refl. Qed.
Lemma D_1d434 : decode_any W_1d434 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d438 : bv 32 := 0x01270733.
Lemma F_1d438 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x208)%Z)) : word) = Some W_1d438.
Proof. vm_refl. Qed.
Lemma D_1d438 : decode_any W_1d438 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d43c : bv 32 := 0x010f0f13.
Lemma F_1d43c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x20c)%Z)) : word) = Some W_1d43c.
Proof. vm_refl. Qed.
Lemma D_1d43c : decode_any W_1d43c = Some (OpImm ALU_ADD 30 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d440 : bv 32 := 0x00e686b3.
Lemma F_1d440 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x210)%Z)) : word) = Some W_1d440.
Proof. vm_refl. Qed.
Lemma D_1d440 : decode_any W_1d440 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d444 : bv 32 := 0xf3df1ee3.
Lemma F_1d444 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x214)%Z)) : word) = Some W_1d444.
Proof. vm_refl. Qed.
Lemma D_1d444 : decode_any W_1d444 = Some (Branch BC_NE 30 29 7996, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d448 : bv 32 := 0x03173eb3.
Lemma F_1d448 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x218)%Z)) : word) = Some W_1d448.
Proof. vm_refl. Qed.
Lemma D_1d448 : decode_any W_1d448 = Some (Mul M_MULHU 29 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d44c : bv 32 := 0x0316bf33.
Lemma F_1d44c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x21c)%Z)) : word) = Some W_1d44c.
Proof. vm_refl. Qed.
Lemma D_1d44c : decode_any W_1d44c = Some (Mul M_MULHU 30 13 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d450 : bv 32 := 0x41d70fb3.
Lemma F_1d450 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x220)%Z)) : word) = Some W_1d450.
Proof. vm_refl. Qed.
Lemma D_1d450 : decode_any W_1d450 = Some (Op ALU_SUB 31 14 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d454 : bv 32 := 0x001fdf93.
Lemma F_1d454 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x224)%Z)) : word) = Some W_1d454.
Proof. vm_refl. Qed.
Lemma D_1d454 : decode_any W_1d454 = Some (ShiftImm ALU_SRL 31 31 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d458 : bv 32 := 0x01df8eb3.
Lemma F_1d458 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x228)%Z)) : word) = Some W_1d458.
Proof. vm_refl. Qed.
Lemma D_1d458 : decode_any W_1d458 = Some (Op ALU_ADD 29 31 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d45c : bv 32 := 0x41e68fb3.
Lemma F_1d45c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x22c)%Z)) : word) = Some W_1d45c.
Proof. vm_refl. Qed.
Lemma D_1d45c : decode_any W_1d45c = Some (Op ALU_SUB 31 13 30, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d460 : bv 32 := 0x001fdf93.
Lemma F_1d460 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x230)%Z)) : word) = Some W_1d460.
Proof. vm_refl. Qed.
Lemma D_1d460 : decode_any W_1d460 = Some (ShiftImm ALU_SRL 31 31 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d464 : bv 32 := 0x01ef8f33.
Lemma F_1d464 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x234)%Z)) : word) = Some W_1d464.
Proof. vm_refl. Qed.
Lemma D_1d464 : decode_any W_1d464 = Some (Op ALU_ADD 30 31 30, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d468 : bv 32 := 0x005787b3.
Lemma F_1d468 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x238)%Z)) : word) = Some W_1d468.
Proof. vm_refl. Qed.
Lemma D_1d468 : decode_any W_1d468 = Some (Op ALU_ADD 15 15 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d46c : bv 32 := 0x00fede93.
Lemma F_1d46c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x23c)%Z)) : word) = Some W_1d46c.
Proof. vm_refl. Qed.
Lemma D_1d46c : decode_any W_1d46c = Some (ShiftImm ALU_SRL 29 29 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d470 : bv 32 := 0x027e8eb3.
Lemma F_1d470 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x240)%Z)) : word) = Some W_1d470.
Proof. vm_refl. Qed.
Lemma D_1d470 : decode_any W_1d470 = Some (Mul M_MUL 29 29 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d474 : bv 32 := 0x41d70733.
Lemma F_1d474 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x244)%Z)) : word) = Some W_1d474.
Proof. vm_refl. Qed.
Lemma D_1d474 : decode_any W_1d474 = Some (Op ALU_SUB 14 14 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d478 : bv 32 := 0x00465e93.
Lemma F_1d478 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x248)%Z)) : word) = Some W_1d478.
Proof. vm_refl. Qed.
Lemma D_1d478 : decode_any W_1d478 = Some (ShiftImm ALU_SRL 29 12 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d47c : bv 32 := 0x00ff5f13.
Lemma F_1d47c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x24c)%Z)) : word) = Some W_1d47c.
Proof. vm_refl. Qed.
Lemma D_1d47c : decode_any W_1d47c = Some (ShiftImm ALU_SRL 30 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d480 : bv 32 := 0x027f0f33.
Lemma F_1d480 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x250)%Z)) : word) = Some W_1d480.
Proof. vm_refl. Qed.
Lemma D_1d480 : decode_any W_1d480 = Some (Mul M_MUL 30 30 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d484 : bv 32 := 0x41e686b3.
Lemma F_1d484 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x254)%Z)) : word) = Some W_1d484.
Proof. vm_refl. Qed.
Lemma D_1d484 : decode_any W_1d484 = Some (Op ALU_SUB 13 13 30, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d488 : bv 32 := 0x00180813.
Lemma F_1d488 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x258)%Z)) : word) = Some W_1d488.
Proof. vm_refl. Qed.
Lemma D_1d488 : decode_any W_1d488 = Some (OpImm ALU_ADD 16 16 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d48c : bv 32 := 0xefde60e3.
Lemma F_1d48c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x25c)%Z)) : word) = Some W_1d48c.
Proof. vm_refl. Qed.
Lemma D_1d48c : decode_any W_1d48c = Some (Branch BC_LTU 28 29 7904, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d490 : bv 32 := 0x14060463.
Lemma F_1d490 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x260)%Z)) : word) = Some W_1d490.
Proof. vm_refl. Qed.
Lemma D_1d490 : decode_any W_1d490 = Some (Branch BC_EQ 12 0 328, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d494 : bv 32 := 0x01000593.
Lemma F_1d494 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x264)%Z)) : word) = Some W_1d494.
Proof. vm_refl. Qed.
Lemma D_1d494 : decode_any W_1d494 = Some (OpImm ALU_ADD 11 0 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d498 : bv 32 := 0x00b67663.
Lemma F_1d498 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x268)%Z)) : word) = Some W_1d498.
Proof. vm_refl. Qed.
Lemma D_1d498 : decode_any W_1d498 = Some (Branch BC_GEU 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d49c : bv 32 := 0x0dc0006f.
Lemma F_1d49c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x26c)%Z)) : word) = Some W_1d49c.
Proof. vm_refl. Qed.
Lemma D_1d49c : decode_any W_1d49c = Some (Jal 0 220, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4a0 : bv 32 := 0x00058793.
Lemma F_1d4a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x270)%Z)) : word) = Some W_1d4a0.
Proof. vm_refl. Qed.
Lemma D_1d4a0 : decode_any W_1d4a0 = Some (OpImm ALU_ADD 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4a4 : bv 32 := 0x00f00593.
Lemma F_1d4a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x274)%Z)) : word) = Some W_1d4a4.
Proof. vm_refl. Qed.
Lemma D_1d4a4 : decode_any W_1d4a4 = Some (OpImm ALU_ADD 11 0 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4a8 : bv 32 := 0x0007c803.
Lemma F_1d4a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x278)%Z)) : word) = Some W_1d4a8.
Proof. vm_refl. Qed.
Lemma D_1d4a8 : decode_any W_1d4a8 = Some (Load SZ1 false 16 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4ac : bv 32 := 0x0017c883.
Lemma F_1d4ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x27c)%Z)) : word) = Some W_1d4ac.
Proof. vm_refl. Qed.
Lemma D_1d4ac : decode_any W_1d4ac = Some (Load SZ1 false 17 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4b0 : bv 32 := 0x0027c283.
Lemma F_1d4b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x280)%Z)) : word) = Some W_1d4b0.
Proof. vm_refl. Qed.
Lemma D_1d4b0 : decode_any W_1d4b0 = Some (Load SZ1 false 5 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4b4 : bv 32 := 0x0037c303.
Lemma F_1d4b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x284)%Z)) : word) = Some W_1d4b4.
Proof. vm_refl. Qed.
Lemma D_1d4b4 : decode_any W_1d4b4 = Some (Load SZ1 false 6 15 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4b8 : bv 32 := 0x01070733.
Lemma F_1d4b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x288)%Z)) : word) = Some W_1d4b8.
Proof. vm_refl. Qed.
Lemma D_1d4b8 : decode_any W_1d4b8 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4bc : bv 32 := 0x00d706b3.
Lemma F_1d4bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x28c)%Z)) : word) = Some W_1d4bc.
Proof. vm_refl. Qed.
Lemma D_1d4bc : decode_any W_1d4bc = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4c0 : bv 32 := 0x01170733.
Lemma F_1d4c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x290)%Z)) : word) = Some W_1d4c0.
Proof. vm_refl. Qed.
Lemma D_1d4c0 : decode_any W_1d4c0 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4c4 : bv 32 := 0x00e686b3.
Lemma F_1d4c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x294)%Z)) : word) = Some W_1d4c4.
Proof. vm_refl. Qed.
Lemma D_1d4c4 : decode_any W_1d4c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4c8 : bv 32 := 0x00570733.
Lemma F_1d4c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x298)%Z)) : word) = Some W_1d4c8.
Proof. vm_refl. Qed.
Lemma D_1d4c8 : decode_any W_1d4c8 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4cc : bv 32 := 0x00e686b3.
Lemma F_1d4cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x29c)%Z)) : word) = Some W_1d4cc.
Proof. vm_refl. Qed.
Lemma D_1d4cc : decode_any W_1d4cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4d0 : bv 32 := 0x00670733.
Lemma F_1d4d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2a0)%Z)) : word) = Some W_1d4d0.
Proof. vm_refl. Qed.
Lemma D_1d4d0 : decode_any W_1d4d0 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4d4 : bv 32 := 0x0047c803.
Lemma F_1d4d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2a4)%Z)) : word) = Some W_1d4d4.
Proof. vm_refl. Qed.
Lemma D_1d4d4 : decode_any W_1d4d4 = Some (Load SZ1 false 16 15 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4d8 : bv 32 := 0x0057c883.
Lemma F_1d4d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2a8)%Z)) : word) = Some W_1d4d8.
Proof. vm_refl. Qed.
Lemma D_1d4d8 : decode_any W_1d4d8 = Some (Load SZ1 false 17 15 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4dc : bv 32 := 0x0067c283.
Lemma F_1d4dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2ac)%Z)) : word) = Some W_1d4dc.
Proof. vm_refl. Qed.
Lemma D_1d4dc : decode_any W_1d4dc = Some (Load SZ1 false 5 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4e0 : bv 32 := 0x0077c303.
Lemma F_1d4e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2b0)%Z)) : word) = Some W_1d4e0.
Proof. vm_refl. Qed.
Lemma D_1d4e0 : decode_any W_1d4e0 = Some (Load SZ1 false 6 15 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4e4 : bv 32 := 0x00e686b3.
Lemma F_1d4e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2b4)%Z)) : word) = Some W_1d4e4.
Proof. vm_refl. Qed.
Lemma D_1d4e4 : decode_any W_1d4e4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4e8 : bv 32 := 0x01070733.
Lemma F_1d4e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2b8)%Z)) : word) = Some W_1d4e8.
Proof. vm_refl. Qed.
Lemma D_1d4e8 : decode_any W_1d4e8 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4ec : bv 32 := 0x00e686b3.
Lemma F_1d4ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2bc)%Z)) : word) = Some W_1d4ec.
Proof. vm_refl. Qed.
Lemma D_1d4ec : decode_any W_1d4ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4f0 : bv 32 := 0x01170733.
Lemma F_1d4f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2c0)%Z)) : word) = Some W_1d4f0.
Proof. vm_refl. Qed.
Lemma D_1d4f0 : decode_any W_1d4f0 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4f4 : bv 32 := 0x00e686b3.
Lemma F_1d4f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2c4)%Z)) : word) = Some W_1d4f4.
Proof. vm_refl. Qed.
Lemma D_1d4f4 : decode_any W_1d4f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4f8 : bv 32 := 0x00570733.
Lemma F_1d4f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2c8)%Z)) : word) = Some W_1d4f8.
Proof. vm_refl. Qed.
Lemma D_1d4f8 : decode_any W_1d4f8 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d4fc : bv 32 := 0x00e686b3.
Lemma F_1d4fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2cc)%Z)) : word) = Some W_1d4fc.
Proof. vm_refl. Qed.
Lemma D_1d4fc : decode_any W_1d4fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d500 : bv 32 := 0x00670733.
Lemma F_1d500 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2d0)%Z)) : word) = Some W_1d500.
Proof. vm_refl. Qed.
Lemma D_1d500 : decode_any W_1d500 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d504 : bv 32 := 0x0087c803.
Lemma F_1d504 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2d4)%Z)) : word) = Some W_1d504.
Proof. vm_refl. Qed.
Lemma D_1d504 : decode_any W_1d504 = Some (Load SZ1 false 16 15 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d508 : bv 32 := 0x0097c883.
Lemma F_1d508 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2d8)%Z)) : word) = Some W_1d508.
Proof. vm_refl. Qed.
Lemma D_1d508 : decode_any W_1d508 = Some (Load SZ1 false 17 15 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d50c : bv 32 := 0x00a7c283.
Lemma F_1d50c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2dc)%Z)) : word) = Some W_1d50c.
Proof. vm_refl. Qed.
Lemma D_1d50c : decode_any W_1d50c = Some (Load SZ1 false 5 15 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d510 : bv 32 := 0x00b7c303.
Lemma F_1d510 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2e0)%Z)) : word) = Some W_1d510.
Proof. vm_refl. Qed.
Lemma D_1d510 : decode_any W_1d510 = Some (Load SZ1 false 6 15 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d514 : bv 32 := 0x00e686b3.
Lemma F_1d514 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2e4)%Z)) : word) = Some W_1d514.
Proof. vm_refl. Qed.
Lemma D_1d514 : decode_any W_1d514 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d518 : bv 32 := 0x01070733.
Lemma F_1d518 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2e8)%Z)) : word) = Some W_1d518.
Proof. vm_refl. Qed.
Lemma D_1d518 : decode_any W_1d518 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d51c : bv 32 := 0x00e686b3.
Lemma F_1d51c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2ec)%Z)) : word) = Some W_1d51c.
Proof. vm_refl. Qed.
Lemma D_1d51c : decode_any W_1d51c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d520 : bv 32 := 0x01170733.
Lemma F_1d520 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2f0)%Z)) : word) = Some W_1d520.
Proof. vm_refl. Qed.
Lemma D_1d520 : decode_any W_1d520 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d524 : bv 32 := 0x00e686b3.
Lemma F_1d524 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2f4)%Z)) : word) = Some W_1d524.
Proof. vm_refl. Qed.
Lemma D_1d524 : decode_any W_1d524 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d528 : bv 32 := 0x00570733.
Lemma F_1d528 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2f8)%Z)) : word) = Some W_1d528.
Proof. vm_refl. Qed.
Lemma D_1d528 : decode_any W_1d528 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d52c : bv 32 := 0x00e686b3.
Lemma F_1d52c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x2fc)%Z)) : word) = Some W_1d52c.
Proof. vm_refl. Qed.
Lemma D_1d52c : decode_any W_1d52c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d530 : bv 32 := 0x00670733.
Lemma F_1d530 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x300)%Z)) : word) = Some W_1d530.
Proof. vm_refl. Qed.
Lemma D_1d530 : decode_any W_1d530 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d534 : bv 32 := 0x00c7c803.
Lemma F_1d534 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x304)%Z)) : word) = Some W_1d534.
Proof. vm_refl. Qed.
Lemma D_1d534 : decode_any W_1d534 = Some (Load SZ1 false 16 15 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d538 : bv 32 := 0x00d7c883.
Lemma F_1d538 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x308)%Z)) : word) = Some W_1d538.
Proof. vm_refl. Qed.
Lemma D_1d538 : decode_any W_1d538 = Some (Load SZ1 false 17 15 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d53c : bv 32 := 0x00e7c283.
Lemma F_1d53c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x30c)%Z)) : word) = Some W_1d53c.
Proof. vm_refl. Qed.
Lemma D_1d53c : decode_any W_1d53c = Some (Load SZ1 false 5 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d540 : bv 32 := 0x00f7c303.
Lemma F_1d540 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x310)%Z)) : word) = Some W_1d540.
Proof. vm_refl. Qed.
Lemma D_1d540 : decode_any W_1d540 = Some (Load SZ1 false 6 15 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d544 : bv 32 := 0x00e686b3.
Lemma F_1d544 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x314)%Z)) : word) = Some W_1d544.
Proof. vm_refl. Qed.
Lemma D_1d544 : decode_any W_1d544 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d548 : bv 32 := 0x01070733.
Lemma F_1d548 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x318)%Z)) : word) = Some W_1d548.
Proof. vm_refl. Qed.
Lemma D_1d548 : decode_any W_1d548 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d54c : bv 32 := 0x00e686b3.
Lemma F_1d54c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x31c)%Z)) : word) = Some W_1d54c.
Proof. vm_refl. Qed.
Lemma D_1d54c : decode_any W_1d54c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d550 : bv 32 := 0x01170733.
Lemma F_1d550 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x320)%Z)) : word) = Some W_1d550.
Proof. vm_refl. Qed.
Lemma D_1d550 : decode_any W_1d550 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d554 : bv 32 := 0x00e686b3.
Lemma F_1d554 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x324)%Z)) : word) = Some W_1d554.
Proof. vm_refl. Qed.
Lemma D_1d554 : decode_any W_1d554 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d558 : bv 32 := 0x00570733.
Lemma F_1d558 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x328)%Z)) : word) = Some W_1d558.
Proof. vm_refl. Qed.
Lemma D_1d558 : decode_any W_1d558 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d55c : bv 32 := 0xff060613.
Lemma F_1d55c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x32c)%Z)) : word) = Some W_1d55c.
Proof. vm_refl. Qed.
Lemma D_1d55c : decode_any W_1d55c = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d560 : bv 32 := 0x00e686b3.
Lemma F_1d560 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x330)%Z)) : word) = Some W_1d560.
Proof. vm_refl. Qed.
Lemma D_1d560 : decode_any W_1d560 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d564 : bv 32 := 0x00670733.
Lemma F_1d564 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x334)%Z)) : word) = Some W_1d564.
Proof. vm_refl. Qed.
Lemma D_1d564 : decode_any W_1d564 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d568 : bv 32 := 0x00e686b3.
Lemma F_1d568 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x338)%Z)) : word) = Some W_1d568.
Proof. vm_refl. Qed.
Lemma D_1d568 : decode_any W_1d568 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d56c : bv 32 := 0x01078793.
Lemma F_1d56c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x33c)%Z)) : word) = Some W_1d56c.
Proof. vm_refl. Qed.
Lemma D_1d56c : decode_any W_1d56c = Some (OpImm ALU_ADD 15 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d570 : bv 32 := 0xf2c5ece3.
Lemma F_1d570 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x340)%Z)) : word) = Some W_1d570.
Proof. vm_refl. Qed.
Lemma D_1d570 : decode_any W_1d570 = Some (Branch BC_LTU 11 12 7992, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d574 : bv 32 := 0x02060063.
Lemma F_1d574 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x344)%Z)) : word) = Some W_1d574.
Proof. vm_refl. Qed.
Lemma D_1d574 : decode_any W_1d574 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d578 : bv 32 := 0x00c78633.
Lemma F_1d578 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x348)%Z)) : word) = Some W_1d578.
Proof. vm_refl. Qed.
Lemma D_1d578 : decode_any W_1d578 = Some (Op ALU_ADD 12 15 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d57c : bv 32 := 0x0007c583.
Lemma F_1d57c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x34c)%Z)) : word) = Some W_1d57c.
Proof. vm_refl. Qed.
Lemma D_1d57c : decode_any W_1d57c = Some (Load SZ1 false 11 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d580 : bv 32 := 0x00178813.
Lemma F_1d580 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x350)%Z)) : word) = Some W_1d580.
Proof. vm_refl. Qed.
Lemma D_1d580 : decode_any W_1d580 = Some (OpImm ALU_ADD 16 15 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d584 : bv 32 := 0x00b70733.
Lemma F_1d584 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x354)%Z)) : word) = Some W_1d584.
Proof. vm_refl. Qed.
Lemma D_1d584 : decode_any W_1d584 = Some (Op ALU_ADD 14 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d588 : bv 32 := 0x00d706b3.
Lemma F_1d588 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x358)%Z)) : word) = Some W_1d588.
Proof. vm_refl. Qed.
Lemma D_1d588 : decode_any W_1d588 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d58c : bv 32 := 0x00080793.
Lemma F_1d58c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x35c)%Z)) : word) = Some W_1d58c.
Proof. vm_refl. Qed.
Lemma D_1d58c : decode_any W_1d58c = Some (OpImm ALU_ADD 15 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d590 : bv 32 := 0xfec816e3.
Lemma F_1d590 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x360)%Z)) : word) = Some W_1d590.
Proof. vm_refl. Qed.
Lemma D_1d590 : decode_any W_1d590 = Some (Branch BC_NE 16 12 8172, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d594 : bv 32 := 0xb1453503.
Lemma F_1d594 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x364)%Z)) : word) = Some W_1d594.
Proof. vm_refl. Qed.
Lemma D_1d594 : decode_any W_1d594 = Some (Load SZ8 true 10 10 2836, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d598 : bv 32 := 0x02a735b3.
Lemma F_1d598 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x368)%Z)) : word) = Some W_1d598.
Proof. vm_refl. Qed.
Lemma D_1d598 : decode_any W_1d598 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d59c : bv 32 := 0x02a6b533.
Lemma F_1d59c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x36c)%Z)) : word) = Some W_1d59c.
Proof. vm_refl. Qed.
Lemma D_1d59c : decode_any W_1d59c = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5a0 : bv 32 := 0x40b70633.
Lemma F_1d5a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x370)%Z)) : word) = Some W_1d5a0.
Proof. vm_refl. Qed.
Lemma D_1d5a0 : decode_any W_1d5a0 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5a4 : bv 32 := 0x00165613.
Lemma F_1d5a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x374)%Z)) : word) = Some W_1d5a4.
Proof. vm_refl. Qed.
Lemma D_1d5a4 : decode_any W_1d5a4 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5a8 : bv 32 := 0x00b605b3.
Lemma F_1d5a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x378)%Z)) : word) = Some W_1d5a8.
Proof. vm_refl. Qed.
Lemma D_1d5a8 : decode_any W_1d5a8 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5ac : bv 32 := 0x40a68633.
Lemma F_1d5ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x37c)%Z)) : word) = Some W_1d5ac.
Proof. vm_refl. Qed.
Lemma D_1d5ac : decode_any W_1d5ac = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5b0 : bv 32 := 0x00165613.
Lemma F_1d5b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x380)%Z)) : word) = Some W_1d5b0.
Proof. vm_refl. Qed.
Lemma D_1d5b0 : decode_any W_1d5b0 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5b4 : bv 32 := 0x00a60533.
Lemma F_1d5b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x384)%Z)) : word) = Some W_1d5b4.
Proof. vm_refl. Qed.
Lemma D_1d5b4 : decode_any W_1d5b4 = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5b8 : bv 32 := 0x00010637.
Lemma F_1d5b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x388)%Z)) : word) = Some W_1d5b8.
Proof. vm_refl. Qed.
Lemma D_1d5b8 : decode_any W_1d5b8 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5bc : bv 32 := 0xff16061b.
Lemma F_1d5bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x38c)%Z)) : word) = Some W_1d5bc.
Proof. vm_refl. Qed.
Lemma D_1d5bc : decode_any W_1d5bc = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5c0 : bv 32 := 0x00f5d593.
Lemma F_1d5c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x390)%Z)) : word) = Some W_1d5c0.
Proof. vm_refl. Qed.
Lemma D_1d5c0 : decode_any W_1d5c0 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5c4 : bv 32 := 0x00f55513.
Lemma F_1d5c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x394)%Z)) : word) = Some W_1d5c4.
Proof. vm_refl. Qed.
Lemma D_1d5c4 : decode_any W_1d5c4 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5c8 : bv 32 := 0x02c585b3.
Lemma F_1d5c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x398)%Z)) : word) = Some W_1d5c8.
Proof. vm_refl. Qed.
Lemma D_1d5c8 : decode_any W_1d5c8 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5cc : bv 32 := 0x02c50533.
Lemma F_1d5cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x39c)%Z)) : word) = Some W_1d5cc.
Proof. vm_refl. Qed.
Lemma D_1d5cc : decode_any W_1d5cc = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5d0 : bv 32 := 0x40b70733.
Lemma F_1d5d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3a0)%Z)) : word) = Some W_1d5d0.
Proof. vm_refl. Qed.
Lemma D_1d5d0 : decode_any W_1d5d0 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5d4 : bv 32 := 0x40a686b3.
Lemma F_1d5d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3a4)%Z)) : word) = Some W_1d5d4.
Proof. vm_refl. Qed.
Lemma D_1d5d4 : decode_any W_1d5d4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5d8 : bv 32 := 0x01069513.
Lemma F_1d5d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3a8)%Z)) : word) = Some W_1d5d8.
Proof. vm_refl. Qed.
Lemma D_1d5d8 : decode_any W_1d5d8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5dc : bv 32 := 0x00e56533.
Lemma F_1d5dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3ac)%Z)) : word) = Some W_1d5dc.
Proof. vm_refl. Qed.
Lemma D_1d5dc : decode_any W_1d5dc = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5e0 : bv 32 := 0x01813403.
Lemma F_1d5e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3b0)%Z)) : word) = Some W_1d5e0.
Proof. vm_refl. Qed.
Lemma D_1d5e0 : decode_any W_1d5e0 = Some (Load SZ8 true 8 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5e4 : bv 32 := 0x01013483.
Lemma F_1d5e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3b4)%Z)) : word) = Some W_1d5e4.
Proof. vm_refl. Qed.
Lemma D_1d5e4 : decode_any W_1d5e4 = Some (Load SZ8 true 9 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5e8 : bv 32 := 0x00813903.
Lemma F_1d5e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3b8)%Z)) : word) = Some W_1d5e8.
Proof. vm_refl. Qed.
Lemma D_1d5e8 : decode_any W_1d5e8 = Some (Load SZ8 true 18 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5ec : bv 32 := 0x02010113.
Lemma F_1d5ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3bc)%Z)) : word) = Some W_1d5ec.
Proof. vm_refl. Qed.
Lemma D_1d5ec : decode_any W_1d5ec = Some (OpImm ALU_ADD 2 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5f0 : bv 32 := 0x00008067.
Lemma F_1d5f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_z + 0x3c0)%Z)) : word) = Some W_1d5f0.
Proof. vm_refl. Qed.
Lemma D_1d5f0 : decode_any W_1d5f0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5f4 : bv 32 := 0x02061613.
Lemma F_1d5f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32 + 0x0)%Z)) : word) = Some W_1d5f4.
Proof. vm_refl. Qed.
Lemma D_1d5f4 : decode_any W_1d5f4 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5f8 : bv 32 := 0x02065613.
Lemma F_1d5f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32 + 0x4)%Z)) : word) = Some W_1d5f8.
Proof. vm_refl. Qed.
Lemma D_1d5f8 : decode_any W_1d5f8 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d5fc : bv 32 := 0xc35ff06f.
Lemma F_1d5fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32 + 0x8)%Z)) : word) = Some W_1d5fc.
Proof. vm_refl. Qed.
Lemma D_1d5fc : decode_any W_1d5fc = Some (Jal 0 2096180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d600 : bv 32 := 0x0a064263.
Lemma F_1d600 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x0)%Z)) : word) = Some W_1d600.
Proof. vm_refl. Qed.
Lemma D_1d600 : decode_any W_1d600 = Some (Branch BC_LT 12 0 164, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d604 : bv 32 := 0xffff5697.
Lemma F_1d604 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x4)%Z)) : word) = Some W_1d604.
Proof. vm_refl. Qed.
Lemma D_1d604 : decode_any W_1d604 = Some (Auipc 13 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d608 : bv 32 := 0x00010737.
Lemma F_1d608 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x8)%Z)) : word) = Some W_1d608.
Proof. vm_refl. Qed.
Lemma D_1d608 : decode_any W_1d608 = Some (Lui 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d60c : bv 32 := 0x1000f7b7.
Lemma F_1d60c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xc)%Z)) : word) = Some W_1d60c.
Proof. vm_refl. Qed.
Lemma D_1d60c : decode_any W_1d60c = Some (Lui 15 65551, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d610 : bv 32 := 0x0105581b.
Lemma F_1d610 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x10)%Z)) : word) = Some W_1d610.
Proof. vm_refl. Qed.
Lemma D_1d610 : decode_any W_1d610 = Some (ShiftImm32 ALU_SRL 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d614 : bv 32 := 0x0105d89b.
Lemma F_1d614 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x14)%Z)) : word) = Some W_1d614.
Proof. vm_refl. Qed.
Lemma D_1d614 : decode_any W_1d614 = Some (ShiftImm32 ALU_SRL 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d618 : bv 32 := 0xffff02b7.
Lemma F_1d618 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x18)%Z)) : word) = Some W_1d618.
Proof. vm_refl. Qed.
Lemma D_1d618 : decode_any W_1d618 = Some (Lui 5 1048560, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d61c : bv 32 := 0x84c6b683.
Lemma F_1d61c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x1c)%Z)) : word) = Some W_1d61c.
Proof. vm_refl. Qed.
Lemma D_1d61c : decode_any W_1d61c = Some (Load SZ8 true 13 13 2124, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d620 : bv 32 := 0x01180833.
Lemma F_1d620 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x20)%Z)) : word) = Some W_1d620.
Proof. vm_refl. Qed.
Lemma D_1d620 : decode_any W_1d620 = Some (Op ALU_ADD 16 16 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d624 : bv 32 := 0xfff7089b.
Lemma F_1d624 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x24)%Z)) : word) = Some W_1d624.
Proof. vm_refl. Qed.
Lemma D_1d624 : decode_any W_1d624 = Some (OpImm32 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d628 : bv 32 := 0x01157333.
Lemma F_1d628 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x28)%Z)) : word) = Some W_1d628.
Proof. vm_refl. Qed.
Lemma D_1d628 : decode_any W_1d628 = Some (Op ALU_AND 6 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d62c : bv 32 := 0x0115f533.
Lemma F_1d62c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x2c)%Z)) : word) = Some W_1d62c.
Proof. vm_refl. Qed.
Lemma D_1d62c : decode_any W_1d62c = Some (Op ALU_AND 10 11 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d630 : bv 32 := 0x01180833.
Lemma F_1d630 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x30)%Z)) : word) = Some W_1d630.
Proof. vm_refl. Qed.
Lemma D_1d630 : decode_any W_1d630 = Some (Op ALU_ADD 16 16 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d634 : bv 32 := 0x00a30533.
Lemma F_1d634 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x34)%Z)) : word) = Some W_1d634.
Proof. vm_refl. Qed.
Lemma D_1d634 : decode_any W_1d634 = Some (Op ALU_ADD 10 6 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d638 : bv 32 := 0x011508b3.
Lemma F_1d638 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x38)%Z)) : word) = Some W_1d638.
Proof. vm_refl. Qed.
Lemma D_1d638 : decode_any W_1d638 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d63c : bv 32 := 0x02d63533.
Lemma F_1d63c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x3c)%Z)) : word) = Some W_1d63c.
Proof. vm_refl. Qed.
Lemma D_1d63c : decode_any W_1d63c = Some (Mul M_MULHU 10 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d640 : bv 32 := 0x40a605b3.
Lemma F_1d640 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x40)%Z)) : word) = Some W_1d640.
Proof. vm_refl. Qed.
Lemma D_1d640 : decode_any W_1d640 = Some (Op ALU_SUB 11 12 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d644 : bv 32 := 0x0015d593.
Lemma F_1d644 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x44)%Z)) : word) = Some W_1d644.
Proof. vm_refl. Qed.
Lemma D_1d644 : decode_any W_1d644 = Some (ShiftImm ALU_SRL 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d648 : bv 32 := 0x00a585b3.
Lemma F_1d648 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x48)%Z)) : word) = Some W_1d648.
Proof. vm_refl. Qed.
Lemma D_1d648 : decode_any W_1d648 = Some (Op ALU_ADD 11 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d64c : bv 32 := 0xff17039b.
Lemma F_1d64c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x4c)%Z)) : word) = Some W_1d64c.
Proof. vm_refl. Qed.
Lemma D_1d64c : decode_any W_1d64c = Some (OpImm32 7 14 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d650 : bv 32 := 0x00379793.
Lemma F_1d650 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x50)%Z)) : word) = Some W_1d650.
Proof. vm_refl. Qed.
Lemma D_1d650 : decode_any W_1d650 = Some (ShiftImm ALU_SLL 15 15 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d654 : bv 32 := 0xff07051b.
Lemma F_1d654 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x54)%Z)) : word) = Some W_1d654.
Proof. vm_refl. Qed.
Lemma D_1d654 : decode_any W_1d654 = Some (OpImm32 10 14 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d658 : bv 32 := 0x07178713.
Lemma F_1d658 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x58)%Z)) : word) = Some W_1d658.
Proof. vm_refl. Qed.
Lemma D_1d658 : decode_any W_1d658 = Some (OpImm ALU_ADD 14 15 113, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d65c : bv 32 := 0xff188693.
Lemma F_1d65c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x5c)%Z)) : word) = Some W_1d65c.
Proof. vm_refl. Qed.
Lemma D_1d65c : decode_any W_1d65c = Some (OpImm ALU_ADD 13 17 4081, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d660 : bv 32 := 0x00f5d593.
Lemma F_1d660 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x60)%Z)) : word) = Some W_1d660.
Proof. vm_refl. Qed.
Lemma D_1d660 : decode_any W_1d660 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d664 : bv 32 := 0x027585b3.
Lemma F_1d664 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x64)%Z)) : word) = Some W_1d664.
Proof. vm_refl. Qed.
Lemma D_1d664 : decode_any W_1d664 = Some (Mul M_MUL 11 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d668 : bv 32 := 0x40b60633.
Lemma F_1d668 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x68)%Z)) : word) = Some W_1d668.
Proof. vm_refl. Qed.
Lemma D_1d668 : decode_any W_1d668 = Some (Op ALU_SUB 12 12 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d66c : bv 32 := 0x026605b3.
Lemma F_1d66c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x6c)%Z)) : word) = Some W_1d66c.
Proof. vm_refl. Qed.
Lemma D_1d66c : decode_any W_1d66c = Some (Mul M_MUL 11 12 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d670 : bv 32 := 0x40c80633.
Lemma F_1d670 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x70)%Z)) : word) = Some W_1d670.
Proof. vm_refl. Qed.
Lemma D_1d670 : decode_any W_1d670 = Some (Op ALU_SUB 12 16 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d674 : bv 32 := 0x02e58733.
Lemma F_1d674 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x74)%Z)) : word) = Some W_1d674.
Proof. vm_refl. Qed.
Lemma D_1d674 : decode_any W_1d674 = Some (Mul M_MUL 14 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d678 : bv 32 := 0x02f75713.
Lemma F_1d678 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x78)%Z)) : word) = Some W_1d678.
Proof. vm_refl. Qed.
Lemma D_1d678 : decode_any W_1d678 = Some (ShiftImm ALU_SRL 14 14 47, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d67c : bv 32 := 0x02770733.
Lemma F_1d67c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x7c)%Z)) : word) = Some W_1d67c.
Proof. vm_refl. Qed.
Lemma D_1d67c : decode_any W_1d67c = Some (Mul M_MUL 14 14 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d680 : bv 32 := 0x40e585bb.
Lemma F_1d680 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x80)%Z)) : word) = Some W_1d680.
Proof. vm_refl. Qed.
Lemma D_1d680 : decode_any W_1d680 = Some (Op32 ALU_SUB 11 11 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d684 : bv 32 := 0x02059593.
Lemma F_1d684 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x84)%Z)) : word) = Some W_1d684.
Proof. vm_refl. Qed.
Lemma D_1d684 : decode_any W_1d684 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d688 : bv 32 := 0x0205d593.
Lemma F_1d688 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x88)%Z)) : word) = Some W_1d688.
Proof. vm_refl. Qed.
Lemma D_1d688 : decode_any W_1d688 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d68c : bv 32 := 0x00b605b3.
Lemma F_1d68c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x8c)%Z)) : word) = Some W_1d68c.
Proof. vm_refl. Qed.
Lemma D_1d68c : decode_any W_1d68c = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d690 : bv 32 := 0xff258593.
Lemma F_1d690 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x90)%Z)) : word) = Some W_1d690.
Proof. vm_refl. Qed.
Lemma D_1d690 : decode_any W_1d690 = Some (OpImm ALU_ADD 11 11 4082, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d694 : bv 32 := 0x00f2861b.
Lemma F_1d694 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x94)%Z)) : word) = Some W_1d694.
Proof. vm_refl. Qed.
Lemma D_1d694 : decode_any W_1d694 = Some (OpImm32 12 5 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d698 : bv 32 := 0x00d56c63.
Lemma F_1d698 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x98)%Z)) : word) = Some W_1d698.
Proof. vm_refl. Qed.
Lemma D_1d698 : decode_any W_1d698 = Some (Branch BC_LTU 10 13 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d69c : bv 32 := 0x00050693.
Lemma F_1d69c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x9c)%Z)) : word) = Some W_1d69c.
Proof. vm_refl. Qed.
Lemma D_1d69c : decode_any W_1d69c = Some (OpImm ALU_ADD 13 10 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6a0 : bv 32 := 0x0140006f.
Lemma F_1d6a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xa0)%Z)) : word) = Some W_1d6a0.
Proof. vm_refl. Qed.
Lemma D_1d6a0 : decode_any W_1d6a0 = Some (Jal 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6a4 : bv 32 := 0xfff00513.
Lemma F_1d6a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xa4)%Z)) : word) = Some W_1d6a4.
Proof. vm_refl. Qed.
Lemma D_1d6a4 : decode_any W_1d6a4 = Some (OpImm ALU_ADD 10 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6a8 : bv 32 := 0x02055513.
Lemma F_1d6a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xa8)%Z)) : word) = Some W_1d6a8.
Proof. vm_refl. Qed.
Lemma D_1d6a8 : decode_any W_1d6a8 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6ac : bv 32 := 0x00008067.
Lemma F_1d6ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xac)%Z)) : word) = Some W_1d6ac.
Proof. vm_refl. Qed.
Lemma D_1d6ac : decode_any W_1d6ac = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6b0 : bv 32 := 0x00c686b3.
Lemma F_1d6b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xb0)%Z)) : word) = Some W_1d6b0.
Proof. vm_refl. Qed.
Lemma D_1d6b0 : decode_any W_1d6b0 = Some (Op ALU_ADD 13 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6b4 : bv 32 := 0x00d53733.
Lemma F_1d6b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xb4)%Z)) : word) = Some W_1d6b4.
Proof. vm_refl. Qed.
Lemma D_1d6b4 : decode_any W_1d6b4 = Some (Op ALU_SLTU 14 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6b8 : bv 32 := 0x40e00733.
Lemma F_1d6b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xb8)%Z)) : word) = Some W_1d6b8.
Proof. vm_refl. Qed.
Lemma D_1d6b8 : decode_any W_1d6b8 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6bc : bv 32 := 0x00c77633.
Lemma F_1d6bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xbc)%Z)) : word) = Some W_1d6bc.
Proof. vm_refl. Qed.
Lemma D_1d6bc : decode_any W_1d6bc = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6c0 : bv 32 := 0x00020737.
Lemma F_1d6c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xc0)%Z)) : word) = Some W_1d6c0.
Proof. vm_refl. Qed.
Lemma D_1d6c0 : decode_any W_1d6c0 = Some (Lui 14 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6c4 : bv 32 := 0x00c68633.
Lemma F_1d6c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xc4)%Z)) : word) = Some W_1d6c4.
Proof. vm_refl. Qed.
Lemma D_1d6c4 : decode_any W_1d6c4 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6c8 : bv 32 := 0xfffe06b7.
Lemma F_1d6c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xc8)%Z)) : word) = Some W_1d6c8.
Proof. vm_refl. Qed.
Lemma D_1d6c8 : decode_any W_1d6c8 = Some (Lui 13 1048544, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6cc : bv 32 := 0xfe17071b.
Lemma F_1d6cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xcc)%Z)) : word) = Some W_1d6cc.
Proof. vm_refl. Qed.
Lemma D_1d6cc : decode_any W_1d6cc = Some (OpImm32 14 14 4065, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6d0 : bv 32 := 0x01e6869b.
Lemma F_1d6d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xd0)%Z)) : word) = Some W_1d6d0.
Proof. vm_refl. Qed.
Lemma D_1d6d0 : decode_any W_1d6d0 = Some (OpImm32 13 13 30, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6d4 : bv 32 := 0x00b73733.
Lemma F_1d6d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xd4)%Z)) : word) = Some W_1d6d4.
Proof. vm_refl. Qed.
Lemma D_1d6d4 : decode_any W_1d6d4 = Some (Op ALU_SLTU 14 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6d8 : bv 32 := 0x40e00733.
Lemma F_1d6d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xd8)%Z)) : word) = Some W_1d6d8.
Proof. vm_refl. Qed.
Lemma D_1d6d8 : decode_any W_1d6d8 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6dc : bv 32 := 0x00d776b3.
Lemma F_1d6dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xdc)%Z)) : word) = Some W_1d6dc.
Proof. vm_refl. Qed.
Lemma D_1d6dc : decode_any W_1d6dc = Some (Op ALU_AND 13 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6e0 : bv 32 := 0xf000f737.
Lemma F_1d6e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xe0)%Z)) : word) = Some W_1d6e0.
Proof. vm_refl. Qed.
Lemma D_1d6e0 : decode_any W_1d6e0 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6e4 : bv 32 := 0x00d585b3.
Lemma F_1d6e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xe4)%Z)) : word) = Some W_1d6e4.
Proof. vm_refl. Qed.
Lemma D_1d6e4 : decode_any W_1d6e4 = Some (Op ALU_ADD 11 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6e8 : bv 32 := 0x00b53533.
Lemma F_1d6e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xe8)%Z)) : word) = Some W_1d6e8.
Proof. vm_refl. Qed.
Lemma D_1d6e8 : decode_any W_1d6e8 = Some (Op ALU_SLTU 10 10 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6ec : bv 32 := 0x01059593.
Lemma F_1d6ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xec)%Z)) : word) = Some W_1d6ec.
Proof. vm_refl. Qed.
Lemma D_1d6ec : decode_any W_1d6ec = Some (ShiftImm ALU_SLL 11 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6f0 : bv 32 := 0x40a00533.
Lemma F_1d6f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xf0)%Z)) : word) = Some W_1d6f0.
Proof. vm_refl. Qed.
Lemma D_1d6f0 : decode_any W_1d6f0 = Some (Op ALU_SUB 10 0 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6f4 : bv 32 := 0x00471713.
Lemma F_1d6f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xf4)%Z)) : word) = Some W_1d6f4.
Proof. vm_refl. Qed.
Lemma D_1d6f4 : decode_any W_1d6f4 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6f8 : bv 32 := 0x00e57533.
Lemma F_1d6f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xf8)%Z)) : word) = Some W_1d6f8.
Proof. vm_refl. Qed.
Lemma D_1d6f8 : decode_any W_1d6f8 = Some (Op ALU_AND 10 10 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d6fc : bv 32 := 0x00a58533.
Lemma F_1d6fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0xfc)%Z)) : word) = Some W_1d6fc.
Proof. vm_refl. Qed.
Lemma D_1d6fc : decode_any W_1d6fc = Some (Op ALU_ADD 10 11 10, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d700 : bv 32 := 0x00c56533.
Lemma F_1d700 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x100)%Z)) : word) = Some W_1d700.
Proof. vm_refl. Qed.
Lemma D_1d700 : decode_any W_1d700 = Some (Op ALU_OR 10 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d704 : bv 32 := 0x00008067.
Lemma F_1d704 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_adler32_combine + 0x104)%Z)) : word) = Some W_1d704.
Proof. vm_refl. Qed.
Lemma D_1d704 : decode_any W_1d704 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(*                   (1.4): code facts of crc32_combine_gen / crc32_combine_op / crc32_combine at the 1.4 plain image, N-prefixed (       's S0Fuzz_code14 carried by                       decodes copied word for word, the x2n_table auipc + addi pair rebuilt; every word read from the stripped 1.4 ELF) *)

(* crc32_combine_gen + 0x0 (1.4) *)
Definition NW_1d82c : bv 32 := 0x0a054263.
Lemma NF_1d82c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x0)%Z)) : word) = Some NW_1d82c.
Proof. vm_refl. Qed.
Lemma ND_1d82c : decode_any NW_1d82c = Some (Branch BC_LT 10 0 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x4 (1.4) *)
Definition NW_1d830 : bv 32 := 0x00100593.
Lemma NF_1d830 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x4)%Z)) : word) = Some NW_1d830.
Proof. vm_refl. Qed.
Lemma ND_1d830 : decode_any NW_1d830 = Some (OpImm ALU_ADD 11 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x8 (1.4) *)
Definition NW_1d834 : bv 32 := 0x0a050263.
Lemma NF_1d834 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x8)%Z)) : word) = Some NW_1d834.
Proof. vm_refl. Qed.
Lemma ND_1d834 : decode_any NW_1d834 = Some (Branch BC_EQ 10 0 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xc (1.4) *)
Definition NW_1d838 : bv 32 := 0x00300613.
Lemma NF_1d838 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xc)%Z)) : word) = Some NW_1d838.
Proof. vm_refl. Qed.
Lemma ND_1d838 : decode_any NW_1d838 = Some (OpImm ALU_ADD 12 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x10 (1.4) *)
Definition NW_1d83c : bv 32 := 0x01f59693.
Lemma NF_1d83c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x10)%Z)) : word) = Some NW_1d83c.
Proof. vm_refl. Qed.
Lemma ND_1d83c : decode_any NW_1d83c = Some (ShiftImm ALU_SLL 13 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x14 (1.4) *)
Definition NW_1d840 : bv 32 := 0xffff5597.
Lemma NF_1d840 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x14)%Z)) : word) = Some NW_1d840.
Proof. vm_refl. Qed.
Lemma ND_1d840 : decode_any NW_1d840 = Some (Auipc 11 1048565, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x18 (1.4) *)
Definition NW_1d844 : bv 32 := 0x1db717b7.
Lemma NF_1d844 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x18)%Z)) : word) = Some NW_1d844.
Proof. vm_refl. Qed.
Lemma ND_1d844 : decode_any NW_1d844 = Some (Lui 15 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x1c (1.4) *)
Definition NW_1d848 : bv 32 := 0x43058713.
Lemma NF_1d848 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x1c)%Z)) : word) = Some NW_1d848.
Proof. vm_refl. Qed.
Lemma ND_1d848 : decode_any NW_1d848 = Some (OpImm ALU_ADD 14 11 1072, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x20 (1.4) *)
Definition NW_1d84c : bv 32 := 0x00379793.
Lemma NF_1d84c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x20)%Z)) : word) = Some NW_1d84c.
Proof. vm_refl. Qed.
Lemma ND_1d84c : decode_any NW_1d84c = Some (ShiftImm ALU_SLL 15 15 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x24 (1.4) *)
Definition NW_1d850 : bv 32 := 0x32078793.
Lemma NF_1d850 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x24)%Z)) : word) = Some NW_1d850.
Proof. vm_refl. Qed.
Lemma ND_1d850 : decode_any NW_1d850 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x28 (1.4) *)
Definition NW_1d854 : bv 32 := 0x00068813.
Lemma NF_1d854 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x28)%Z)) : word) = Some NW_1d854.
Proof. vm_refl. Qed.
Lemma ND_1d854 : decode_any NW_1d854 = Some (OpImm ALU_ADD 16 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x2c (1.4) *)
Definition NW_1d858 : bv 32 := 0x0180006f.
Lemma NF_1d858 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x2c)%Z)) : word) = Some NW_1d858.
Proof. vm_refl. Qed.
Lemma ND_1d858 : decode_any NW_1d858 = Some (Jal 0 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x30 (1.4) *)
Definition NW_1d85c : bv 32 := 0x00080593.
Lemma NF_1d85c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x30)%Z)) : word) = Some NW_1d85c.
Proof. vm_refl. Qed.
Lemma ND_1d85c : decode_any NW_1d85c = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x34 (1.4) *)
Definition NW_1d860 : bv 32 := 0x00155513.
Lemma NF_1d860 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x34)%Z)) : word) = Some NW_1d860.
Proof. vm_refl. Qed.
Lemma ND_1d860 : decode_any NW_1d860 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x38 (1.4) *)
Definition NW_1d864 : bv 32 := 0x00160613.
Lemma NF_1d864 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x38)%Z)) : word) = Some NW_1d864.
Proof. vm_refl. Qed.
Lemma ND_1d864 : decode_any NW_1d864 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x3c (1.4) *)
Definition NW_1d868 : bv 32 := 0x00058813.
Lemma NF_1d868 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x3c)%Z)) : word) = Some NW_1d868.
Proof. vm_refl. Qed.
Lemma ND_1d868 : decode_any NW_1d868 = Some (OpImm ALU_ADD 16 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x40 (1.4) *)
Definition NW_1d86c : bv 32 := 0x04050e63.
Lemma NF_1d86c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x40)%Z)) : word) = Some NW_1d86c.
Proof. vm_refl. Qed.
Lemma ND_1d86c : decode_any NW_1d86c = Some (Branch BC_EQ 10 0 92, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x44 (1.4) *)
Definition NW_1d870 : bv 32 := 0x00157593.
Lemma NF_1d870 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x44)%Z)) : word) = Some NW_1d870.
Proof. vm_refl. Qed.
Lemma ND_1d870 : decode_any NW_1d870 = Some (OpImm ALU_AND 11 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x48 (1.4) *)
Definition NW_1d874 : bv 32 := 0xfe0584e3.
Lemma NF_1d874 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x48)%Z)) : word) = Some NW_1d874.
Proof. vm_refl. Qed.
Lemma ND_1d874 : decode_any NW_1d874 = Some (Branch BC_EQ 11 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x4c (1.4) *)
Definition NW_1d878 : bv 32 := 0x00000593.
Lemma NF_1d878 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x4c)%Z)) : word) = Some NW_1d878.
Proof. vm_refl. Qed.
Lemma ND_1d878 : decode_any NW_1d878 = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x50 (1.4) *)
Definition NW_1d87c : bv 32 := 0x01f67893.
Lemma NF_1d87c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x50)%Z)) : word) = Some NW_1d87c.
Proof. vm_refl. Qed.
Lemma ND_1d87c : decode_any NW_1d87c = Some (OpImm ALU_AND 17 12 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x54 (1.4) *)
Definition NW_1d880 : bv 32 := 0x00289893.
Lemma NF_1d880 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x54)%Z)) : word) = Some NW_1d880.
Proof. vm_refl. Qed.
Lemma ND_1d880 : decode_any NW_1d880 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x58 (1.4) *)
Definition NW_1d884 : bv 32 := 0x011708b3.
Lemma NF_1d884 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x58)%Z)) : word) = Some NW_1d884.
Proof. vm_refl. Qed.
Lemma ND_1d884 : decode_any NW_1d884 = Some (Op ALU_ADD 17 14 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x5c (1.4) *)
Definition NW_1d888 : bv 32 := 0x0008e883.
Lemma NF_1d888 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x5c)%Z)) : word) = Some NW_1d888.
Proof. vm_refl. Qed.
Lemma ND_1d888 : decode_any NW_1d888 = Some (Load SZ4 false 17 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x60 (1.4) *)
Definition NW_1d88c : bv 32 := 0x00068293.
Lemma NF_1d88c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x60)%Z)) : word) = Some NW_1d88c.
Proof. vm_refl. Qed.
Lemma ND_1d88c : decode_any NW_1d88c = Some (OpImm ALU_ADD 5 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x64 (1.4) *)
Definition NW_1d890 : bv 32 := 0x01c0006f.
Lemma NF_1d890 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x64)%Z)) : word) = Some NW_1d890.
Proof. vm_refl. Qed.
Lemma ND_1d890 : decode_any NW_1d890 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x68 (1.4) *)
Definition NW_1d894 : bv 32 := 0x0012d293.
Lemma NF_1d894 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x68)%Z)) : word) = Some NW_1d894.
Proof. vm_refl. Qed.
Lemma ND_1d894 : decode_any NW_1d894 = Some (ShiftImm ALU_SRL 5 5 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x6c (1.4) *)
Definition NW_1d898 : bv 32 := 0x03f81313.
Lemma NF_1d898 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x6c)%Z)) : word) = Some NW_1d898.
Proof. vm_refl. Qed.
Lemma ND_1d898 : decode_any NW_1d898 = Some (ShiftImm ALU_SLL 6 16 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x70 (1.4) *)
Definition NW_1d89c : bv 32 := 0x43f35313.
Lemma NF_1d89c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x70)%Z)) : word) = Some NW_1d89c.
Proof. vm_refl. Qed.
Lemma ND_1d89c : decode_any NW_1d89c = Some (ShiftImm ALU_SRA 6 6 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x74 (1.4) *)
Definition NW_1d8a0 : bv 32 := 0x00185813.
Lemma NF_1d8a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x74)%Z)) : word) = Some NW_1d8a0.
Proof. vm_refl. Qed.
Lemma ND_1d8a0 : decode_any NW_1d8a0 = Some (ShiftImm ALU_SRL 16 16 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x78 (1.4) *)
Definition NW_1d8a4 : bv 32 := 0x00f37333.
Lemma NF_1d8a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x78)%Z)) : word) = Some NW_1d8a4.
Proof. vm_refl. Qed.
Lemma ND_1d8a4 : decode_any NW_1d8a4 = Some (Op ALU_AND 6 6 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x7c (1.4) *)
Definition NW_1d8a8 : bv 32 := 0x00684833.
Lemma NF_1d8a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x7c)%Z)) : word) = Some NW_1d8a8.
Proof. vm_refl. Qed.
Lemma ND_1d8a8 : decode_any NW_1d8a8 = Some (Op ALU_XOR 16 16 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x80 (1.4) *)
Definition NW_1d8ac : bv 32 := 0x0112f333.
Lemma NF_1d8ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x80)%Z)) : word) = Some NW_1d8ac.
Proof. vm_refl. Qed.
Lemma ND_1d8ac : decode_any NW_1d8ac = Some (Op ALU_AND 6 5 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x84 (1.4) *)
Definition NW_1d8b0 : bv 32 := 0xfe0302e3.
Lemma NF_1d8b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x84)%Z)) : word) = Some NW_1d8b0.
Proof. vm_refl. Qed.
Lemma ND_1d8b0 : decode_any NW_1d8b0 = Some (Branch BC_EQ 6 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x88 (1.4) *)
Definition NW_1d8b4 : bv 32 := 0xfff28313.
Lemma NF_1d8b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x88)%Z)) : word) = Some NW_1d8b4.
Proof. vm_refl. Qed.
Lemma ND_1d8b4 : decode_any NW_1d8b4 = Some (OpImm ALU_ADD 6 5 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x8c (1.4) *)
Definition NW_1d8b8 : bv 32 := 0x01137333.
Lemma NF_1d8b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x8c)%Z)) : word) = Some NW_1d8b8.
Proof. vm_refl. Qed.
Lemma ND_1d8b8 : decode_any NW_1d8b8 = Some (Op ALU_AND 6 6 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x90 (1.4) *)
Definition NW_1d8bc : bv 32 := 0x0105c5b3.
Lemma NF_1d8bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x90)%Z)) : word) = Some NW_1d8bc.
Proof. vm_refl. Qed.
Lemma ND_1d8bc : decode_any NW_1d8bc = Some (Op ALU_XOR 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x94 (1.4) *)
Definition NW_1d8c0 : bv 32 := 0xfc031ae3.
Lemma NF_1d8c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x94)%Z)) : word) = Some NW_1d8c0.
Proof. vm_refl. Qed.
Lemma ND_1d8c0 : decode_any NW_1d8c0 = Some (Branch BC_NE 6 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x98 (1.4) *)
Definition NW_1d8c4 : bv 32 := 0xf9dff06f.
Lemma NF_1d8c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x98)%Z)) : word) = Some NW_1d8c4.
Proof. vm_refl. Qed.
Lemma ND_1d8c4 : decode_any NW_1d8c4 = Some (Jal 0 2097052, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0x9c (1.4) *)
Definition NW_1d8c8 : bv 32 := 0x00058513.
Lemma NF_1d8c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0x9c)%Z)) : word) = Some NW_1d8c8.
Proof. vm_refl. Qed.
Lemma ND_1d8c8 : decode_any NW_1d8c8 = Some (OpImm ALU_ADD 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa0 (1.4) *)
Definition NW_1d8cc : bv 32 := 0x00008067.
Lemma NF_1d8cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xa0)%Z)) : word) = Some NW_1d8cc.
Proof. vm_refl. Qed.
Lemma ND_1d8cc : decode_any NW_1d8cc = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa4 (1.4) *)
Definition NW_1d8d0 : bv 32 := 0x00000513.
Lemma NF_1d8d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xa4)%Z)) : word) = Some NW_1d8d0.
Proof. vm_refl. Qed.
Lemma ND_1d8d0 : decode_any NW_1d8d0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xa8 (1.4) *)
Definition NW_1d8d4 : bv 32 := 0x00008067.
Lemma NF_1d8d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xa8)%Z)) : word) = Some NW_1d8d4.
Proof. vm_refl. Qed.
Lemma ND_1d8d4 : decode_any NW_1d8d4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xac (1.4) *)
Definition NW_1d8d8 : bv 32 := 0x01f59513.
Lemma NF_1d8d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xac)%Z)) : word) = Some NW_1d8d8.
Proof. vm_refl. Qed.
Lemma ND_1d8d8 : decode_any NW_1d8d8 = Some (ShiftImm ALU_SLL 10 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen + 0xb0 (1.4) *)
Definition NW_1d8dc : bv 32 := 0x00008067.
Lemma NF_1d8dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_gen + 0xb0)%Z)) : word) = Some NW_1d8dc.
Proof. vm_refl. Qed.
Lemma ND_1d8dc : decode_any NW_1d8dc = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x0 (1.4) *)
Definition NW_1d8e0 : bv 32 := 0x06060663.
Lemma NF_1d8e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x0)%Z)) : word) = Some NW_1d8e0.
Proof. vm_refl. Qed.
Lemma ND_1d8e0 : decode_any NW_1d8e0 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x4 (1.4) *)
Definition NW_1d8e4 : bv 32 := 0x00000693.
Lemma NF_1d8e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x4)%Z)) : word) = Some NW_1d8e4.
Proof. vm_refl. Qed.
Lemma ND_1d8e4 : decode_any NW_1d8e4 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x8 (1.4) *)
Definition NW_1d8e8 : bv 32 := 0xfff00713.
Lemma NF_1d8e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x8)%Z)) : word) = Some NW_1d8e8.
Proof. vm_refl. Qed.
Lemma ND_1d8e8 : decode_any NW_1d8e8 = Some (OpImm ALU_ADD 14 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0xc (1.4) *)
Definition NW_1d8ec : bv 32 := 0x02051793.
Lemma NF_1d8ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0xc)%Z)) : word) = Some NW_1d8ec.
Proof. vm_refl. Qed.
Lemma ND_1d8ec : decode_any NW_1d8ec = Some (ShiftImm ALU_SLL 15 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x10 (1.4) *)
Definition NW_1d8f0 : bv 32 := 0x00100813.
Lemma NF_1d8f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x10)%Z)) : word) = Some NW_1d8f0.
Proof. vm_refl. Qed.
Lemma ND_1d8f0 : decode_any NW_1d8f0 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x14 (1.4) *)
Definition NW_1d8f4 : bv 32 := 0x1db718b7.
Lemma NF_1d8f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x14)%Z)) : word) = Some NW_1d8f4.
Proof. vm_refl. Qed.
Lemma ND_1d8f4 : decode_any NW_1d8f4 = Some (Lui 17 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x18 (1.4) *)
Definition NW_1d8f8 : bv 32 := 0x02075513.
Lemma NF_1d8f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x18)%Z)) : word) = Some NW_1d8f8.
Proof. vm_refl. Qed.
Lemma ND_1d8f8 : decode_any NW_1d8f8 = Some (ShiftImm ALU_SRL 10 14 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x1c (1.4) *)
Definition NW_1d8fc : bv 32 := 0x0207d793.
Lemma NF_1d8fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x1c)%Z)) : word) = Some NW_1d8fc.
Proof. vm_refl. Qed.
Lemma ND_1d8fc : decode_any NW_1d8fc = Some (ShiftImm ALU_SRL 15 15 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x20 (1.4) *)
Definition NW_1d900 : bv 32 := 0x01f81713.
Lemma NF_1d900 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x20)%Z)) : word) = Some NW_1d900.
Proof. vm_refl. Qed.
Lemma ND_1d900 : decode_any NW_1d900 = Some (ShiftImm ALU_SLL 14 16 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x24 (1.4) *)
Definition NW_1d904 : bv 32 := 0x00389893.
Lemma NF_1d904 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x24)%Z)) : word) = Some NW_1d904.
Proof. vm_refl. Qed.
Lemma ND_1d904 : decode_any NW_1d904 = Some (ShiftImm ALU_SLL 17 17 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x28 (1.4) *)
Definition NW_1d908 : bv 32 := 0x32088813.
Lemma NF_1d908 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x28)%Z)) : word) = Some NW_1d908.
Proof. vm_refl. Qed.
Lemma ND_1d908 : decode_any NW_1d908 = Some (OpImm ALU_ADD 16 17 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x2c (1.4) *)
Definition NW_1d90c : bv 32 := 0x01c0006f.
Lemma NF_1d90c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x2c)%Z)) : word) = Some NW_1d90c.
Proof. vm_refl. Qed.
Lemma ND_1d90c : decode_any NW_1d90c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x30 (1.4) *)
Definition NW_1d910 : bv 32 := 0x00175713.
Lemma NF_1d910 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x30)%Z)) : word) = Some NW_1d910.
Proof. vm_refl. Qed.
Lemma ND_1d910 : decode_any NW_1d910 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x34 (1.4) *)
Definition NW_1d914 : bv 32 := 0x03f79893.
Lemma NF_1d914 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x34)%Z)) : word) = Some NW_1d914.
Proof. vm_refl. Qed.
Lemma ND_1d914 : decode_any NW_1d914 = Some (ShiftImm ALU_SLL 17 15 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x38 (1.4) *)
Definition NW_1d918 : bv 32 := 0x43f8d893.
Lemma NF_1d918 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x38)%Z)) : word) = Some NW_1d918.
Proof. vm_refl. Qed.
Lemma ND_1d918 : decode_any NW_1d918 = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x3c (1.4) *)
Definition NW_1d91c : bv 32 := 0x0017d793.
Lemma NF_1d91c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x3c)%Z)) : word) = Some NW_1d91c.
Proof. vm_refl. Qed.
Lemma ND_1d91c : decode_any NW_1d91c = Some (ShiftImm ALU_SRL 15 15 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x40 (1.4) *)
Definition NW_1d920 : bv 32 := 0x0108f8b3.
Lemma NF_1d920 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x40)%Z)) : word) = Some NW_1d920.
Proof. vm_refl. Qed.
Lemma ND_1d920 : decode_any NW_1d920 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x44 (1.4) *)
Definition NW_1d924 : bv 32 := 0x0117c7b3.
Lemma NF_1d924 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x44)%Z)) : word) = Some NW_1d924.
Proof. vm_refl. Qed.
Lemma ND_1d924 : decode_any NW_1d924 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x48 (1.4) *)
Definition NW_1d928 : bv 32 := 0x00c778b3.
Lemma NF_1d928 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x48)%Z)) : word) = Some NW_1d928.
Proof. vm_refl. Qed.
Lemma ND_1d928 : decode_any NW_1d928 = Some (Op ALU_AND 17 14 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x4c (1.4) *)
Definition NW_1d92c : bv 32 := 0xfe0882e3.
Lemma NF_1d92c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x4c)%Z)) : word) = Some NW_1d92c.
Proof. vm_refl. Qed.
Lemma ND_1d92c : decode_any NW_1d92c = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x50 (1.4) *)
Definition NW_1d930 : bv 32 := 0xfff70893.
Lemma NF_1d930 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x50)%Z)) : word) = Some NW_1d930.
Proof. vm_refl. Qed.
Lemma ND_1d930 : decode_any NW_1d930 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x54 (1.4) *)
Definition NW_1d934 : bv 32 := 0x00c8f8b3.
Lemma NF_1d934 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x54)%Z)) : word) = Some NW_1d934.
Proof. vm_refl. Qed.
Lemma ND_1d934 : decode_any NW_1d934 = Some (Op ALU_AND 17 17 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x58 (1.4) *)
Definition NW_1d938 : bv 32 := 0x00f6c6b3.
Lemma NF_1d938 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x58)%Z)) : word) = Some NW_1d938.
Proof. vm_refl. Qed.
Lemma ND_1d938 : decode_any NW_1d938 = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x5c (1.4) *)
Definition NW_1d93c : bv 32 := 0xfc089ae3.
Lemma NF_1d93c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x5c)%Z)) : word) = Some NW_1d93c.
Proof. vm_refl. Qed.
Lemma ND_1d93c : decode_any NW_1d93c = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x60 (1.4) *)
Definition NW_1d940 : bv 32 := 0x00a5f533.
Lemma NF_1d940 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x60)%Z)) : word) = Some NW_1d940.
Proof. vm_refl. Qed.
Lemma ND_1d940 : decode_any NW_1d940 = Some (Op ALU_AND 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x64 (1.4) *)
Definition NW_1d944 : bv 32 := 0x00a6c533.
Lemma NF_1d944 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x64)%Z)) : word) = Some NW_1d944.
Proof. vm_refl. Qed.
Lemma ND_1d944 : decode_any NW_1d944 = Some (Op ALU_XOR 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x68 (1.4) *)
Definition NW_1d948 : bv 32 := 0x00008067.
Lemma NF_1d948 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x68)%Z)) : word) = Some NW_1d948.
Proof. vm_refl. Qed.
Lemma ND_1d948 : decode_any NW_1d948 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x6c (1.4) *)
Definition NW_1d94c : bv 32 := 0x00000513.
Lemma NF_1d94c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x6c)%Z)) : word) = Some NW_1d94c.
Proof. vm_refl. Qed.
Lemma ND_1d94c : decode_any NW_1d94c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op + 0x70 (1.4) *)
Definition NW_1d950 : bv 32 := 0x00008067.
Lemma NF_1d950 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine_op + 0x70)%Z)) : word) = Some NW_1d950.
Proof. vm_refl. Qed.
Lemma ND_1d950 : decode_any NW_1d950 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x0 (1.4) *)
Definition NW_1d954 : bv 32 := 0x0e064a63.
Lemma NF_1d954 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x0)%Z)) : word) = Some NW_1d954.
Proof. vm_refl. Qed.
Lemma ND_1d954 : decode_any NW_1d954 = Some (Branch BC_LT 12 0 244, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x4 (1.4) *)
Definition NW_1d958 : bv 32 := 0xfff00693.
Lemma NF_1d958 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x4)%Z)) : word) = Some NW_1d958.
Proof. vm_refl. Qed.
Lemma ND_1d958 : decode_any NW_1d958 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x8 (1.4) *)
Definition NW_1d95c : bv 32 := 0x1db71737.
Lemma NF_1d95c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x8)%Z)) : word) = Some NW_1d95c.
Proof. vm_refl. Qed.
Lemma ND_1d95c : decode_any NW_1d95c = Some (Lui 14 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc (1.4) *)
Definition NW_1d960 : bv 32 := 0x00100293.
Lemma NF_1d960 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xc)%Z)) : word) = Some NW_1d960.
Proof. vm_refl. Qed.
Lemma ND_1d960 : decode_any NW_1d960 = Some (OpImm ALU_ADD 5 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x10 (1.4) *)
Definition NW_1d964 : bv 32 := 0x0206d693.
Lemma NF_1d964 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x10)%Z)) : word) = Some NW_1d964.
Proof. vm_refl. Qed.
Lemma ND_1d964 : decode_any NW_1d964 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x14 (1.4) *)
Definition NW_1d968 : bv 32 := 0x00371793.
Lemma NF_1d968 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x14)%Z)) : word) = Some NW_1d968.
Proof. vm_refl. Qed.
Lemma ND_1d968 : decode_any NW_1d968 = Some (ShiftImm ALU_SLL 15 14 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x18 (1.4) *)
Definition NW_1d96c : bv 32 := 0x01f29713.
Lemma NF_1d96c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x18)%Z)) : word) = Some NW_1d96c.
Proof. vm_refl. Qed.
Lemma ND_1d96c : decode_any NW_1d96c = Some (ShiftImm ALU_SLL 14 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x1c (1.4) *)
Definition NW_1d970 : bv 32 := 0x32078793.
Lemma NF_1d970 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x1c)%Z)) : word) = Some NW_1d970.
Proof. vm_refl. Qed.
Lemma ND_1d970 : decode_any NW_1d970 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x20 (1.4) *)
Definition NW_1d974 : bv 32 := 0x00070813.
Lemma NF_1d974 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x20)%Z)) : word) = Some NW_1d974.
Proof. vm_refl. Qed.
Lemma ND_1d974 : decode_any NW_1d974 = Some (OpImm ALU_ADD 16 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x24 (1.4) *)
Definition NW_1d978 : bv 32 := 0x08060463.
Lemma NF_1d978 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x24)%Z)) : word) = Some NW_1d978.
Proof. vm_refl. Qed.
Lemma ND_1d978 : decode_any NW_1d978 = Some (Branch BC_EQ 12 0 136, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x28 (1.4) *)
Definition NW_1d97c : bv 32 := 0x00300893.
Lemma NF_1d97c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x28)%Z)) : word) = Some NW_1d97c.
Proof. vm_refl. Qed.
Lemma ND_1d97c : decode_any NW_1d97c = Some (OpImm ALU_ADD 17 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x2c (1.4) *)
Definition NW_1d980 : bv 32 := 0x01f29293.
Lemma NF_1d980 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x2c)%Z)) : word) = Some NW_1d980.
Proof. vm_refl. Qed.
Lemma ND_1d980 : decode_any NW_1d980 = Some (ShiftImm ALU_SLL 5 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x30 (1.4) *)
Definition NW_1d984 : bv 32 := 0xffff5817.
Lemma NF_1d984 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x30)%Z)) : word) = Some NW_1d984.
Proof. vm_refl. Qed.
Lemma ND_1d984 : decode_any NW_1d984 = Some (Auipc 16 1048565, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x34 (1.4) *)
Definition NW_1d988 : bv 32 := 0x2ec80313.
Lemma NF_1d988 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x34)%Z)) : word) = Some NW_1d988.
Proof. vm_refl. Qed.
Lemma ND_1d988 : decode_any NW_1d988 = Some (OpImm ALU_ADD 6 16 748, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x38 (1.4) *)
Definition NW_1d98c : bv 32 := 0x00028813.
Lemma NF_1d98c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x38)%Z)) : word) = Some NW_1d98c.
Proof. vm_refl. Qed.
Lemma ND_1d98c : decode_any NW_1d98c = Some (OpImm ALU_ADD 16 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x3c (1.4) *)
Definition NW_1d990 : bv 32 := 0x0100006f.
Lemma NF_1d990 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x3c)%Z)) : word) = Some NW_1d990.
Proof. vm_refl. Qed.
Lemma ND_1d990 : decode_any NW_1d990 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x40 (1.4) *)
Definition NW_1d994 : bv 32 := 0x00165613.
Lemma NF_1d994 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x40)%Z)) : word) = Some NW_1d994.
Proof. vm_refl. Qed.
Lemma ND_1d994 : decode_any NW_1d994 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x44 (1.4) *)
Definition NW_1d998 : bv 32 := 0x00188893.
Lemma NF_1d998 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x44)%Z)) : word) = Some NW_1d998.
Proof. vm_refl. Qed.
Lemma ND_1d998 : decode_any NW_1d998 = Some (OpImm ALU_ADD 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x48 (1.4) *)
Definition NW_1d99c : bv 32 := 0x06060063.
Lemma NF_1d99c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x48)%Z)) : word) = Some NW_1d99c.
Proof. vm_refl. Qed.
Lemma ND_1d99c : decode_any NW_1d99c = Some (Branch BC_EQ 12 0 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x4c (1.4) *)
Definition NW_1d9a0 : bv 32 := 0x00167393.
Lemma NF_1d9a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x4c)%Z)) : word) = Some NW_1d9a0.
Proof. vm_refl. Qed.
Lemma ND_1d9a0 : decode_any NW_1d9a0 = Some (OpImm ALU_AND 7 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x50 (1.4) *)
Definition NW_1d9a4 : bv 32 := 0xfe0388e3.
Lemma NF_1d9a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x50)%Z)) : word) = Some NW_1d9a4.
Proof. vm_refl. Qed.
Lemma ND_1d9a4 : decode_any NW_1d9a4 = Some (Branch BC_EQ 7 0 8176, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x54 (1.4) *)
Definition NW_1d9a8 : bv 32 := 0x01f8f393.
Lemma NF_1d9a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x54)%Z)) : word) = Some NW_1d9a8.
Proof. vm_refl. Qed.
Lemma ND_1d9a8 : decode_any NW_1d9a8 = Some (OpImm ALU_AND 7 17 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x58 (1.4) *)
Definition NW_1d9ac : bv 32 := 0x00239393.
Lemma NF_1d9ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x58)%Z)) : word) = Some NW_1d9ac.
Proof. vm_refl. Qed.
Lemma ND_1d9ac : decode_any NW_1d9ac = Some (ShiftImm ALU_SLL 7 7 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x5c (1.4) *)
Definition NW_1d9b0 : bv 32 := 0x007303b3.
Lemma NF_1d9b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x5c)%Z)) : word) = Some NW_1d9b0.
Proof. vm_refl. Qed.
Lemma ND_1d9b0 : decode_any NW_1d9b0 = Some (Op ALU_ADD 7 6 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x60 (1.4) *)
Definition NW_1d9b4 : bv 32 := 0x0003e383.
Lemma NF_1d9b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x60)%Z)) : word) = Some NW_1d9b4.
Proof. vm_refl. Qed.
Lemma ND_1d9b4 : decode_any NW_1d9b4 = Some (Load SZ4 false 7 7 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x64 (1.4) *)
Definition NW_1d9b8 : bv 32 := 0x00080e93.
Lemma NF_1d9b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x64)%Z)) : word) = Some NW_1d9b8.
Proof. vm_refl. Qed.
Lemma ND_1d9b8 : decode_any NW_1d9b8 = Some (OpImm ALU_ADD 29 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x68 (1.4) *)
Definition NW_1d9bc : bv 32 := 0x00028e13.
Lemma NF_1d9bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x68)%Z)) : word) = Some NW_1d9bc.
Proof. vm_refl. Qed.
Lemma ND_1d9bc : decode_any NW_1d9bc = Some (OpImm ALU_ADD 28 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x6c (1.4) *)
Definition NW_1d9c0 : bv 32 := 0x00000813.
Lemma NF_1d9c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x6c)%Z)) : word) = Some NW_1d9c0.
Proof. vm_refl. Qed.
Lemma ND_1d9c0 : decode_any NW_1d9c0 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x70 (1.4) *)
Definition NW_1d9c4 : bv 32 := 0x01c0006f.
Lemma NF_1d9c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x70)%Z)) : word) = Some NW_1d9c4.
Proof. vm_refl. Qed.
Lemma ND_1d9c4 : decode_any NW_1d9c4 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x74 (1.4) *)
Definition NW_1d9c8 : bv 32 := 0x001e5e13.
Lemma NF_1d9c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x74)%Z)) : word) = Some NW_1d9c8.
Proof. vm_refl. Qed.
Lemma ND_1d9c8 : decode_any NW_1d9c8 = Some (ShiftImm ALU_SRL 28 28 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x78 (1.4) *)
Definition NW_1d9cc : bv 32 := 0x03fe9f13.
Lemma NF_1d9cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x78)%Z)) : word) = Some NW_1d9cc.
Proof. vm_refl. Qed.
Lemma ND_1d9cc : decode_any NW_1d9cc = Some (ShiftImm ALU_SLL 30 29 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x7c (1.4) *)
Definition NW_1d9d0 : bv 32 := 0x43ff5f13.
Lemma NF_1d9d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x7c)%Z)) : word) = Some NW_1d9d0.
Proof. vm_refl. Qed.
Lemma ND_1d9d0 : decode_any NW_1d9d0 = Some (ShiftImm ALU_SRA 30 30 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x80 (1.4) *)
Definition NW_1d9d4 : bv 32 := 0x001ede93.
Lemma NF_1d9d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x80)%Z)) : word) = Some NW_1d9d4.
Proof. vm_refl. Qed.
Lemma ND_1d9d4 : decode_any NW_1d9d4 = Some (ShiftImm ALU_SRL 29 29 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x84 (1.4) *)
Definition NW_1d9d8 : bv 32 := 0x00ff7f33.
Lemma NF_1d9d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x84)%Z)) : word) = Some NW_1d9d8.
Proof. vm_refl. Qed.
Lemma ND_1d9d8 : decode_any NW_1d9d8 = Some (Op ALU_AND 30 30 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x88 (1.4) *)
Definition NW_1d9dc : bv 32 := 0x01eeceb3.
Lemma NF_1d9dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x88)%Z)) : word) = Some NW_1d9dc.
Proof. vm_refl. Qed.
Lemma ND_1d9dc : decode_any NW_1d9dc = Some (Op ALU_XOR 29 29 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x8c (1.4) *)
Definition NW_1d9e0 : bv 32 := 0x007e7f33.
Lemma NF_1d9e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x8c)%Z)) : word) = Some NW_1d9e0.
Proof. vm_refl. Qed.
Lemma ND_1d9e0 : decode_any NW_1d9e0 = Some (Op ALU_AND 30 28 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x90 (1.4) *)
Definition NW_1d9e4 : bv 32 := 0xfe0f02e3.
Lemma NF_1d9e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x90)%Z)) : word) = Some NW_1d9e4.
Proof. vm_refl. Qed.
Lemma ND_1d9e4 : decode_any NW_1d9e4 = Some (Branch BC_EQ 30 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x94 (1.4) *)
Definition NW_1d9e8 : bv 32 := 0x00de0f33.
Lemma NF_1d9e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x94)%Z)) : word) = Some NW_1d9e8.
Proof. vm_refl. Qed.
Lemma ND_1d9e8 : decode_any NW_1d9e8 = Some (Op ALU_ADD 30 28 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x98 (1.4) *)
Definition NW_1d9ec : bv 32 := 0x007f7f33.
Lemma NF_1d9ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x98)%Z)) : word) = Some NW_1d9ec.
Proof. vm_refl. Qed.
Lemma ND_1d9ec : decode_any NW_1d9ec = Some (Op ALU_AND 30 30 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0x9c (1.4) *)
Definition NW_1d9f0 : bv 32 := 0x01d84833.
Lemma NF_1d9f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0x9c)%Z)) : word) = Some NW_1d9f0.
Proof. vm_refl. Qed.
Lemma ND_1d9f0 : decode_any NW_1d9f0 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa0 (1.4) *)
Definition NW_1d9f4 : bv 32 := 0xfc0f1ae3.
Lemma NF_1d9f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xa0)%Z)) : word) = Some NW_1d9f4.
Proof. vm_refl. Qed.
Lemma ND_1d9f4 : decode_any NW_1d9f4 = Some (Branch BC_NE 30 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa4 (1.4) *)
Definition NW_1d9f8 : bv 32 := 0xf9dff06f.
Lemma NF_1d9f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xa4)%Z)) : word) = Some NW_1d9f8.
Proof. vm_refl. Qed.
Lemma ND_1d9f8 : decode_any NW_1d9f8 = Some (Jal 0 2097052, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xa8 (1.4) *)
Definition NW_1d9fc : bv 32 := 0x04080663.
Lemma NF_1d9fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xa8)%Z)) : word) = Some NW_1d9fc.
Proof. vm_refl. Qed.
Lemma ND_1d9fc : decode_any NW_1d9fc = Some (Branch BC_EQ 16 0 76, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xac (1.4) *)
Definition NW_1da00 : bv 32 := 0x00000613.
Lemma NF_1da00 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xac)%Z)) : word) = Some NW_1da00.
Proof. vm_refl. Qed.
Lemma ND_1da00 : decode_any NW_1da00 = Some (OpImm ALU_ADD 12 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb0 (1.4) *)
Definition NW_1da04 : bv 32 := 0x00d57533.
Lemma NF_1da04 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xb0)%Z)) : word) = Some NW_1da04.
Proof. vm_refl. Qed.
Lemma ND_1da04 : decode_any NW_1da04 = Some (Op ALU_AND 10 10 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb4 (1.4) *)
Definition NW_1da08 : bv 32 := 0x01c0006f.
Lemma NF_1da08 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xb4)%Z)) : word) = Some NW_1da08.
Proof. vm_refl. Qed.
Lemma ND_1da08 : decode_any NW_1da08 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xb8 (1.4) *)
Definition NW_1da0c : bv 32 := 0x00175713.
Lemma NF_1da0c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xb8)%Z)) : word) = Some NW_1da0c.
Proof. vm_refl. Qed.
Lemma ND_1da0c : decode_any NW_1da0c = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xbc (1.4) *)
Definition NW_1da10 : bv 32 := 0x03f51893.
Lemma NF_1da10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xbc)%Z)) : word) = Some NW_1da10.
Proof. vm_refl. Qed.
Lemma ND_1da10 : decode_any NW_1da10 = Some (ShiftImm ALU_SLL 17 10 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc0 (1.4) *)
Definition NW_1da14 : bv 32 := 0x43f8d893.
Lemma NF_1da14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xc0)%Z)) : word) = Some NW_1da14.
Proof. vm_refl. Qed.
Lemma ND_1da14 : decode_any NW_1da14 = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc4 (1.4) *)
Definition NW_1da18 : bv 32 := 0x00155513.
Lemma NF_1da18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xc4)%Z)) : word) = Some NW_1da18.
Proof. vm_refl. Qed.
Lemma ND_1da18 : decode_any NW_1da18 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xc8 (1.4) *)
Definition NW_1da1c : bv 32 := 0x00f8f8b3.
Lemma NF_1da1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xc8)%Z)) : word) = Some NW_1da1c.
Proof. vm_refl. Qed.
Lemma ND_1da1c : decode_any NW_1da1c = Some (Op ALU_AND 17 17 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xcc (1.4) *)
Definition NW_1da20 : bv 32 := 0x01154533.
Lemma NF_1da20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xcc)%Z)) : word) = Some NW_1da20.
Proof. vm_refl. Qed.
Lemma ND_1da20 : decode_any NW_1da20 = Some (Op ALU_XOR 10 10 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd0 (1.4) *)
Definition NW_1da24 : bv 32 := 0x010778b3.
Lemma NF_1da24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xd0)%Z)) : word) = Some NW_1da24.
Proof. vm_refl. Qed.
Lemma ND_1da24 : decode_any NW_1da24 = Some (Op ALU_AND 17 14 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd4 (1.4) *)
Definition NW_1da28 : bv 32 := 0xfe0882e3.
Lemma NF_1da28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xd4)%Z)) : word) = Some NW_1da28.
Proof. vm_refl. Qed.
Lemma ND_1da28 : decode_any NW_1da28 = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xd8 (1.4) *)
Definition NW_1da2c : bv 32 := 0xfff70893.
Lemma NF_1da2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xd8)%Z)) : word) = Some NW_1da2c.
Proof. vm_refl. Qed.
Lemma ND_1da2c : decode_any NW_1da2c = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xdc (1.4) *)
Definition NW_1da30 : bv 32 := 0x0108f8b3.
Lemma NF_1da30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xdc)%Z)) : word) = Some NW_1da30.
Proof. vm_refl. Qed.
Lemma ND_1da30 : decode_any NW_1da30 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe0 (1.4) *)
Definition NW_1da34 : bv 32 := 0x00a64633.
Lemma NF_1da34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xe0)%Z)) : word) = Some NW_1da34.
Proof. vm_refl. Qed.
Lemma ND_1da34 : decode_any NW_1da34 = Some (Op ALU_XOR 12 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe4 (1.4) *)
Definition NW_1da38 : bv 32 := 0xfc089ae3.
Lemma NF_1da38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xe4)%Z)) : word) = Some NW_1da38.
Proof. vm_refl. Qed.
Lemma ND_1da38 : decode_any NW_1da38 = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xe8 (1.4) *)
Definition NW_1da3c : bv 32 := 0x00d5f533.
Lemma NF_1da3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xe8)%Z)) : word) = Some NW_1da3c.
Proof. vm_refl. Qed.
Lemma ND_1da3c : decode_any NW_1da3c = Some (Op ALU_AND 10 11 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xec (1.4) *)
Definition NW_1da40 : bv 32 := 0x00a64533.
Lemma NF_1da40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xec)%Z)) : word) = Some NW_1da40.
Proof. vm_refl. Qed.
Lemma ND_1da40 : decode_any NW_1da40 = Some (Op ALU_XOR 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf0 (1.4) *)
Definition NW_1da44 : bv 32 := 0x00008067.
Lemma NF_1da44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xf0)%Z)) : word) = Some NW_1da44.
Proof. vm_refl. Qed.
Lemma ND_1da44 : decode_any NW_1da44 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf4 (1.4) *)
Definition NW_1da48 : bv 32 := 0x00000513.
Lemma NF_1da48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xf4)%Z)) : word) = Some NW_1da48.
Proof. vm_refl. Qed.
Lemma ND_1da48 : decode_any NW_1da48 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine + 0xf8 (1.4) *)
Definition NW_1da4c : bv 32 := 0x00008067.
Lemma NF_1da4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr ((SymR2P.s_crc32_combine + 0xf8)%Z)) : word) = Some NW_1da4c.
Proof. vm_refl. Qed.
Lemma ND_1da4c : decode_any NW_1da4c = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.
