(*          moved to the 0003 r2 build by                        (412 facts, 412 pcs moved, 2 words changed and re-decoded). *)
(* wordcache_fix: moved to the new link (             ): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (zl14-85kb): fact pcs by the MAP, words re-read from the new ELF *)
(* wordcache_fix: moved to the new link (0004-plain): fact pcs by the MAP, words re-read from the new ELF *)
(*         minigzip S1: moved onto    's 0003 candidate by                        (412 facts, 4 words changed and re-decoded; names are gzio's address labels). *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

(* [comment removed for export] *)
Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* [comment removed for export] *)
Definition W_1cb38 : bv 32 := 0x2a058463.
Lemma F_1cb38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr Symbols.Plain.s_crc32_z) : word) = Some W_1cb38.
Proof. vm_refl. Qed.
Lemma D_1cb38 : decode_any W_1cb38 = Some (Branch BC_EQ 11 0 680, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb3c : bv 32 := 0xfb010113.
Lemma F_1cb3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4)%Z) : word) = Some W_1cb3c.
Proof. vm_refl. Qed.
Lemma D_1cb3c : decode_any W_1cb3c = Some (OpImm ALU_ADD 2 2 4016, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb40 : bv 32 := 0x04813423.
Lemma F_1cb40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x8)%Z) : word) = Some W_1cb40.
Proof. vm_refl. Qed.
Lemma D_1cb40 : decode_any W_1cb40 = Some (Store SZ8 2 8 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb44 : bv 32 := 0x04913023.
Lemma F_1cb44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc)%Z) : word) = Some W_1cb44.
Proof. vm_refl. Qed.
Lemma D_1cb44 : decode_any W_1cb44 = Some (Store SZ8 2 9 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb48 : bv 32 := 0x03213c23.
Lemma F_1cb48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x10)%Z) : word) = Some W_1cb48.
Proof. vm_refl. Qed.
Lemma D_1cb48 : decode_any W_1cb48 = Some (Store SZ8 2 18 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb4c : bv 32 := 0x03313823.
Lemma F_1cb4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x14)%Z) : word) = Some W_1cb4c.
Proof. vm_refl. Qed.
Lemma D_1cb4c : decode_any W_1cb4c = Some (Store SZ8 2 19 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb50 : bv 32 := 0x03413423.
Lemma F_1cb50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x18)%Z) : word) = Some W_1cb50.
Proof. vm_refl. Qed.
Lemma D_1cb50 : decode_any W_1cb50 = Some (Store SZ8 2 20 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb54 : bv 32 := 0x03513023.
Lemma F_1cb54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c)%Z) : word) = Some W_1cb54.
Proof. vm_refl. Qed.
Lemma D_1cb54 : decode_any W_1cb54 = Some (Store SZ8 2 21 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb58 : bv 32 := 0x01613c23.
Lemma F_1cb58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x20)%Z) : word) = Some W_1cb58.
Proof. vm_refl. Qed.
Lemma D_1cb58 : decode_any W_1cb58 = Some (Store SZ8 2 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb5c : bv 32 := 0x01713823.
Lemma F_1cb5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x24)%Z) : word) = Some W_1cb5c.
Proof. vm_refl. Qed.
Lemma D_1cb5c : decode_any W_1cb5c = Some (Store SZ8 2 23 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb60 : bv 32 := 0x01813423.
Lemma F_1cb60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x28)%Z) : word) = Some W_1cb60.
Proof. vm_refl. Qed.
Lemma D_1cb60 : decode_any W_1cb60 = Some (Store SZ8 2 24 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb64 : bv 32 := 0xfff54513.
Lemma F_1cb64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c)%Z) : word) = Some W_1cb64.
Proof. vm_refl. Qed.
Lemma D_1cb64 : decode_any W_1cb64 = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb68 : bv 32 := 0x01700693.
Lemma F_1cb68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x30)%Z) : word) = Some W_1cb68.
Proof. vm_refl. Qed.
Lemma D_1cb68 : decode_any W_1cb68 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb6c : bv 32 := 0xffff5797.
Lemma F_1cb6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x34)%Z) : word) = Some W_1cb6c.
Proof. vm_refl. Qed.
Lemma D_1cb6c : decode_any W_1cb6c = Some (Auipc 15 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb70 : bv 32 := 0x02051513.
Lemma F_1cb70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x38)%Z) : word) = Some W_1cb70.
Proof. vm_refl. Qed.
Lemma D_1cb70 : decode_any W_1cb70 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb74 : bv 32 := 0x02055713.
Lemma F_1cb74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c)%Z) : word) = Some W_1cb74.
Proof. vm_refl. Qed.
Lemma D_1cb74 : decode_any W_1cb74 = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb78 : bv 32 := 0xc8c78513.
Lemma F_1cb78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x40)%Z) : word) = Some W_1cb78.
Proof. vm_refl. Qed.
Lemma D_1cb78 : decode_any W_1cb78 = Some (OpImm ALU_ADD 10 15 3212, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb7c : bv 32 := 0x48d66e63.
Lemma F_1cb7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x44)%Z) : word) = Some W_1cb7c.
Proof. vm_refl. Qed.
Lemma D_1cb7c : decode_any W_1cb7c = Some (Branch BC_LTU 12 13 1180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb80 : bv 32 := 0x0035f693.
Lemma F_1cb80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x48)%Z) : word) = Some W_1cb80.
Proof. vm_refl. Qed.
Lemma D_1cb80 : decode_any W_1cb80 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb84 : bv 32 := 0x04068463.
Lemma F_1cb84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c)%Z) : word) = Some W_1cb84.
Proof. vm_refl. Qed.
Lemma D_1cb84 : decode_any W_1cb84 = Some (Branch BC_EQ 13 0 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb88 : bv 32 := 0x00158693.
Lemma F_1cb88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x50)%Z) : word) = Some W_1cb88.
Proof. vm_refl. Qed.
Lemma D_1cb88 : decode_any W_1cb88 = Some (OpImm ALU_ADD 13 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb8c : bv 32 := 0x00100793.
Lemma F_1cb8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x54)%Z) : word) = Some W_1cb8c.
Proof. vm_refl. Qed.
Lemma D_1cb8c : decode_any W_1cb8c = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb90 : bv 32 := 0x0005c803.
Lemma F_1cb90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x58)%Z) : word) = Some W_1cb90.
Proof. vm_refl. Qed.
Lemma D_1cb90 : decode_any W_1cb90 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb94 : bv 32 := 0x00060893.
Lemma F_1cb94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c)%Z) : word) = Some W_1cb94.
Proof. vm_refl. Qed.
Lemma D_1cb94 : decode_any W_1cb94 = Some (OpImm ALU_ADD 17 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb98 : bv 32 := 0x00e84633.
Lemma F_1cb98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x60)%Z) : word) = Some W_1cb98.
Proof. vm_refl. Qed.
Lemma D_1cb98 : decode_any W_1cb98 = Some (Op ALU_XOR 12 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb9c : bv 32 := 0x0ff67613.
Lemma F_1cb9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x64)%Z) : word) = Some W_1cb9c.
Proof. vm_refl. Qed.
Lemma D_1cb9c : decode_any W_1cb9c = Some (OpImm ALU_AND 12 12 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba0 : bv 32 := 0x00261613.
Lemma F_1cba0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x68)%Z) : word) = Some W_1cba0.
Proof. vm_refl. Qed.
Lemma D_1cba0 : decode_any W_1cba0 = Some (ShiftImm ALU_SLL 12 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba4 : bv 32 := 0x00c50633.
Lemma F_1cba4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x6c)%Z) : word) = Some W_1cba4.
Proof. vm_refl. Qed.
Lemma D_1cba4 : decode_any W_1cba4 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba8 : bv 32 := 0x00066803.
Lemma F_1cba8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x70)%Z) : word) = Some W_1cba8.
Proof. vm_refl. Qed.
Lemma D_1cba8 : decode_any W_1cba8 = Some (Load SZ4 false 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbac : bv 32 := 0xfff88613.
Lemma F_1cbac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x74)%Z) : word) = Some W_1cbac.
Proof. vm_refl. Qed.
Lemma D_1cbac : decode_any W_1cbac = Some (OpImm ALU_ADD 12 17 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb0 : bv 32 := 0x00875713.
Lemma F_1cbb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x78)%Z) : word) = Some W_1cbb0.
Proof. vm_refl. Qed.
Lemma D_1cbb0 : decode_any W_1cbb0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb4 : bv 32 := 0x00158593.
Lemma F_1cbb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x7c)%Z) : word) = Some W_1cbb4.
Proof. vm_refl. Qed.
Lemma D_1cbb4 : decode_any W_1cbb4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb8 : bv 32 := 0x01074733.
Lemma F_1cbb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x80)%Z) : word) = Some W_1cbb8.
Proof. vm_refl. Qed.
Lemma D_1cbb8 : decode_any W_1cbb8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbbc : bv 32 := 0x00f88863.
Lemma F_1cbbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x84)%Z) : word) = Some W_1cbbc.
Proof. vm_refl. Qed.
Lemma D_1cbbc : decode_any W_1cbbc = Some (Branch BC_EQ 17 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc0 : bv 32 := 0x0036f813.
Lemma F_1cbc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x88)%Z) : word) = Some W_1cbc0.
Proof. vm_refl. Qed.
Lemma D_1cbc0 : decode_any W_1cbc0 = Some (OpImm ALU_AND 16 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc4 : bv 32 := 0x00168693.
Lemma F_1cbc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x8c)%Z) : word) = Some W_1cbc4.
Proof. vm_refl. Qed.
Lemma D_1cbc4 : decode_any W_1cbc4 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc8 : bv 32 := 0xfc0814e3.
Lemma F_1cbc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x90)%Z) : word) = Some W_1cbc8.
Proof. vm_refl. Qed.
Lemma D_1cbc8 : decode_any W_1cbc8 = Some (Branch BC_NE 16 0 8136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbcc : bv 32 := 0xccccd6b7.
Lemma F_1cbcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x94)%Z) : word) = Some W_1cbcc.
Proof. vm_refl. Qed.
Lemma D_1cbcc : decode_any W_1cbcc = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd0 : bv 32 := 0xfec00793.
Lemma F_1cbd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x98)%Z) : word) = Some W_1cbd0.
Proof. vm_refl. Qed.
Lemma D_1cbd0 : decode_any W_1cbd0 = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd4 : bv 32 := 0xccd6869b.
Lemma F_1cbd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x9c)%Z) : word) = Some W_1cbd4.
Proof. vm_refl. Qed.
Lemma D_1cbd4 : decode_any W_1cbd4 = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd8 : bv 32 := 0x02069813.
Lemma F_1cbd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa0)%Z) : word) = Some W_1cbd8.
Proof. vm_refl. Qed.
Lemma D_1cbd8 : decode_any W_1cbd8 = Some (ShiftImm ALU_SLL 16 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbdc : bv 32 := 0x010686b3.
Lemma F_1cbdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa4)%Z) : word) = Some W_1cbdc.
Proof. vm_refl. Qed.
Lemma D_1cbdc : decode_any W_1cbdc = Some (Op ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe0 : bv 32 := 0x02d636b3.
Lemma F_1cbe0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xa8)%Z) : word) = Some W_1cbe0.
Proof. vm_refl. Qed.
Lemma D_1cbe0 : decode_any W_1cbe0 = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe4 : bv 32 := 0x0046d313.
Lemma F_1cbe4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xac)%Z) : word) = Some W_1cbe4.
Proof. vm_refl. Qed.
Lemma D_1cbe4 : decode_any W_1cbe4 = Some (ShiftImm ALU_SRL 6 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe8 : bv 32 := 0x00100813.
Lemma F_1cbe8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb0)%Z) : word) = Some W_1cbe8.
Proof. vm_refl. Qed.
Lemma D_1cbe8 : decode_any W_1cbe8 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbec : bv 32 := 0x02f306b3.
Lemma F_1cbec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb4)%Z) : word) = Some W_1cbec.
Proof. vm_refl. Qed.
Lemma D_1cbec : decode_any W_1cbec = Some (Mul M_MUL 13 6 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf0 : bv 32 := 0x1f030c63.
Lemma F_1cbf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xb8)%Z) : word) = Some W_1cbf0.
Proof. vm_refl. Qed.
Lemma D_1cbf0 : decode_any W_1cbf0 = Some (Branch BC_EQ 6 16 504, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf4 : bv 32 := 0x00000793.
Lemma F_1cbf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xbc)%Z) : word) = Some W_1cbf4.
Proof. vm_refl. Qed.
Lemma D_1cbf4 : decode_any W_1cbf4 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf8 : bv 32 := 0x00000813.
Lemma F_1cbf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc0)%Z) : word) = Some W_1cbf8.
Proof. vm_refl. Qed.
Lemma D_1cbf8 : decode_any W_1cbf8 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbfc : bv 32 := 0x00000293.
Lemma F_1cbfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc4)%Z) : word) = Some W_1cbfc.
Proof. vm_refl. Qed.
Lemma D_1cbfc : decode_any W_1cbfc = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc00 : bv 32 := 0x00000893.
Lemma F_1cc00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xc8)%Z) : word) = Some W_1cc00.
Proof. vm_refl. Qed.
Lemma D_1cc00 : decode_any W_1cc00 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc04 : bv 32 := 0x01400393.
Lemma F_1cc04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xcc)%Z) : word) = Some W_1cc04.
Proof. vm_refl. Qed.
Lemma D_1cc04 : decode_any W_1cc04 = Some (OpImm ALU_ADD 7 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc08 : bv 32 := 0xffff5e17.
Lemma F_1cc08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd0)%Z) : word) = Some W_1cc08.
Proof. vm_refl. Qed.
Lemma D_1cc08 : decode_any W_1cc08 = Some (Auipc 28 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc0c : bv 32 := 0x02730333.
Lemma F_1cc0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd4)%Z) : word) = Some W_1cc0c.
Proof. vm_refl. Qed.
Lemma D_1cc0c : decode_any W_1cc0c = Some (Mul M_MUL 6 6 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc10 : bv 32 := 0xff0e0393.
Lemma F_1cc10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xd8)%Z) : word) = Some W_1cc10.
Proof. vm_refl. Qed.
Lemma D_1cc10 : decode_any W_1cc10 = Some (OpImm ALU_ADD 7 28 4080, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc14 : bv 32 := 0x00b30333.
Lemma F_1cc14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xdc)%Z) : word) = Some W_1cc14.
Proof. vm_refl. Qed.
Lemma D_1cc14 : decode_any W_1cc14 = Some (Op ALU_ADD 6 6 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc18 : bv 32 := 0x40038e13.
Lemma F_1cc18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe0)%Z) : word) = Some W_1cc18.
Proof. vm_refl. Qed.
Lemma D_1cc18 : decode_any W_1cc18 = Some (OpImm ALU_ADD 28 7 1024, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc1c : bv 32 := 0x7ff38f13.
Lemma F_1cc1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe4)%Z) : word) = Some W_1cc1c.
Proof. vm_refl. Qed.
Lemma D_1cc1c : decode_any W_1cc1c = Some (OpImm ALU_ADD 30 7 2047, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc20 : bv 32 := 0xfec30313.
Lemma F_1cc20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xe8)%Z) : word) = Some W_1cc20.
Proof. vm_refl. Qed.
Lemma D_1cc20 : decode_any W_1cc20 = Some (OpImm ALU_ADD 6 6 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc24 : bv 32 := 0x001f0e93.
Lemma F_1cc24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xec)%Z) : word) = Some W_1cc24.
Proof. vm_refl. Qed.
Lemma D_1cc24 : decode_any W_1cc24 = Some (OpImm ALU_ADD 29 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc28 : bv 32 := 0x401f0f13.
Lemma F_1cc28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf0)%Z) : word) = Some W_1cc28.
Proof. vm_refl. Qed.
Lemma D_1cc28 : decode_any W_1cc28 = Some (OpImm ALU_ADD 30 30 1025, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc2c : bv 32 := 0x0005af83.
Lemma F_1cc2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf4)%Z) : word) = Some W_1cc2c.
Proof. vm_refl. Qed.
Lemma D_1cc2c : decode_any W_1cc2c = Some (Load SZ4 true 31 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc30 : bv 32 := 0x0045a403.
Lemma F_1cc30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xf8)%Z) : word) = Some W_1cc30.
Proof. vm_refl. Qed.
Lemma D_1cc30 : decode_any W_1cc30 = Some (Load SZ4 true 8 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc34 : bv 32 := 0x0085a483.
Lemma F_1cc34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0xfc)%Z) : word) = Some W_1cc34.
Proof. vm_refl. Qed.
Lemma D_1cc34 : decode_any W_1cc34 = Some (Load SZ4 true 9 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc38 : bv 32 := 0x00c5a903.
Lemma F_1cc38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x100)%Z) : word) = Some W_1cc38.
Proof. vm_refl. Qed.
Lemma D_1cc38 : decode_any W_1cc38 = Some (Load SZ4 true 18 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc3c : bv 32 := 0x0105a983.
Lemma F_1cc3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x104)%Z) : word) = Some W_1cc3c.
Proof. vm_refl. Qed.
Lemma D_1cc3c : decode_any W_1cc3c = Some (Load SZ4 true 19 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc40 : bv 32 := 0x01458593.
Lemma F_1cc40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x108)%Z) : word) = Some W_1cc40.
Proof. vm_refl. Qed.
Lemma D_1cc40 : decode_any W_1cc40 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc44 : bv 32 := 0x00efc733.
Lemma F_1cc44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x10c)%Z) : word) = Some W_1cc44.
Proof. vm_refl. Qed.
Lemma D_1cc44 : decode_any W_1cc44 = Some (Op ALU_XOR 14 31 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc48 : bv 32 := 0x005442b3.
Lemma F_1cc48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x110)%Z) : word) = Some W_1cc48.
Proof. vm_refl. Qed.
Lemma D_1cc48 : decode_any W_1cc48 = Some (Op ALU_XOR 5 8 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc4c : bv 32 := 0x0114c8b3.
Lemma F_1cc4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x114)%Z) : word) = Some W_1cc4c.
Proof. vm_refl. Qed.
Lemma D_1cc4c : decode_any W_1cc4c = Some (Op ALU_XOR 17 9 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc50 : bv 32 := 0x01094833.
Lemma F_1cc50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x118)%Z) : word) = Some W_1cc50.
Proof. vm_refl. Qed.
Lemma D_1cc50 : decode_any W_1cc50 = Some (Op ALU_XOR 16 18 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc54 : bv 32 := 0x00f9c7b3.
Lemma F_1cc54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x11c)%Z) : word) = Some W_1cc54.
Proof. vm_refl. Qed.
Lemma D_1cc54 : decode_any W_1cc54 = Some (Op ALU_XOR 15 19 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc58 : bv 32 := 0x0ff77f93.
Lemma F_1cc58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x120)%Z) : word) = Some W_1cc58.
Proof. vm_refl. Qed.
Lemma D_1cc58 : decode_any W_1cc58 = Some (OpImm ALU_AND 31 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc5c : bv 32 := 0x0ff2f413.
Lemma F_1cc5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x124)%Z) : word) = Some W_1cc5c.
Proof. vm_refl. Qed.
Lemma D_1cc5c : decode_any W_1cc5c = Some (OpImm ALU_AND 8 5 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc60 : bv 32 := 0x0ff8f493.
Lemma F_1cc60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x128)%Z) : word) = Some W_1cc60.
Proof. vm_refl. Qed.
Lemma D_1cc60 : decode_any W_1cc60 = Some (OpImm ALU_AND 9 17 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc64 : bv 32 := 0x0ff87913.
Lemma F_1cc64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x12c)%Z) : word) = Some W_1cc64.
Proof. vm_refl. Qed.
Lemma D_1cc64 : decode_any W_1cc64 = Some (OpImm ALU_AND 18 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc68 : bv 32 := 0x0ff7f993.
Lemma F_1cc68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x130)%Z) : word) = Some W_1cc68.
Proof. vm_refl. Qed.
Lemma D_1cc68 : decode_any W_1cc68 = Some (OpImm ALU_AND 19 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc6c : bv 32 := 0x00675a13.
Lemma F_1cc6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x134)%Z) : word) = Some W_1cc6c.
Proof. vm_refl. Qed.
Lemma D_1cc6c : decode_any W_1cc6c = Some (ShiftImm ALU_SRL 20 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc70 : bv 32 := 0x0062da93.
Lemma F_1cc70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x138)%Z) : word) = Some W_1cc70.
Proof. vm_refl. Qed.
Lemma D_1cc70 : decode_any W_1cc70 = Some (ShiftImm ALU_SRL 21 5 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc74 : bv 32 := 0x0068db13.
Lemma F_1cc74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x13c)%Z) : word) = Some W_1cc74.
Proof. vm_refl. Qed.
Lemma D_1cc74 : decode_any W_1cc74 = Some (ShiftImm ALU_SRL 22 17 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc78 : bv 32 := 0x00685b93.
Lemma F_1cc78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x140)%Z) : word) = Some W_1cc78.
Proof. vm_refl. Qed.
Lemma D_1cc78 : decode_any W_1cc78 = Some (ShiftImm ALU_SRL 23 16 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc7c : bv 32 := 0x0067dc13.
Lemma F_1cc7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x144)%Z) : word) = Some W_1cc7c.
Proof. vm_refl. Qed.
Lemma D_1cc7c : decode_any W_1cc7c = Some (ShiftImm ALU_SRL 24 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc80 : bv 32 := 0x002f9f93.
Lemma F_1cc80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x148)%Z) : word) = Some W_1cc80.
Proof. vm_refl. Qed.
Lemma D_1cc80 : decode_any W_1cc80 = Some (ShiftImm ALU_SLL 31 31 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc84 : bv 32 := 0x00241413.
Lemma F_1cc84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x14c)%Z) : word) = Some W_1cc84.
Proof. vm_refl. Qed.
Lemma D_1cc84 : decode_any W_1cc84 = Some (ShiftImm ALU_SLL 8 8 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc88 : bv 32 := 0x00249493.
Lemma F_1cc88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x150)%Z) : word) = Some W_1cc88.
Proof. vm_refl. Qed.
Lemma D_1cc88 : decode_any W_1cc88 = Some (ShiftImm ALU_SLL 9 9 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc8c : bv 32 := 0x00291913.
Lemma F_1cc8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x154)%Z) : word) = Some W_1cc8c.
Proof. vm_refl. Qed.
Lemma D_1cc8c : decode_any W_1cc8c = Some (ShiftImm ALU_SLL 18 18 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc90 : bv 32 := 0x00299993.
Lemma F_1cc90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x158)%Z) : word) = Some W_1cc90.
Proof. vm_refl. Qed.
Lemma D_1cc90 : decode_any W_1cc90 = Some (ShiftImm ALU_SLL 19 19 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc94 : bv 32 := 0x3fca7a13.
Lemma F_1cc94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x15c)%Z) : word) = Some W_1cc94.
Proof. vm_refl. Qed.
Lemma D_1cc94 : decode_any W_1cc94 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc98 : bv 32 := 0x3fcafa93.
Lemma F_1cc98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x160)%Z) : word) = Some W_1cc98.
Proof. vm_refl. Qed.
Lemma D_1cc98 : decode_any W_1cc98 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc9c : bv 32 := 0x3fcb7b13.
Lemma F_1cc9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x164)%Z) : word) = Some W_1cc9c.
Proof. vm_refl. Qed.
Lemma D_1cc9c : decode_any W_1cc9c = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca0 : bv 32 := 0x01f38fb3.
Lemma F_1cca0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x168)%Z) : word) = Some W_1cca0.
Proof. vm_refl. Qed.
Lemma D_1cca0 : decode_any W_1cca0 = Some (Op ALU_ADD 31 7 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca4 : bv 32 := 0x00838433.
Lemma F_1cca4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x16c)%Z) : word) = Some W_1cca4.
Proof. vm_refl. Qed.
Lemma D_1cca4 : decode_any W_1cca4 = Some (Op ALU_ADD 8 7 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca8 : bv 32 := 0x009384b3.
Lemma F_1cca8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x170)%Z) : word) = Some W_1cca8.
Proof. vm_refl. Qed.
Lemma D_1cca8 : decode_any W_1cca8 = Some (Op ALU_ADD 9 7 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccac : bv 32 := 0x01238933.
Lemma F_1ccac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x174)%Z) : word) = Some W_1ccac.
Proof. vm_refl. Qed.
Lemma D_1ccac : decode_any W_1ccac = Some (Op ALU_ADD 18 7 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb0 : bv 32 := 0x013389b3.
Lemma F_1ccb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x178)%Z) : word) = Some W_1ccb0.
Proof. vm_refl. Qed.
Lemma D_1ccb0 : decode_any W_1ccb0 = Some (Op ALU_ADD 19 7 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb4 : bv 32 := 0x014e0a33.
Lemma F_1ccb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x17c)%Z) : word) = Some W_1ccb4.
Proof. vm_refl. Qed.
Lemma D_1ccb4 : decode_any W_1ccb4 = Some (Op ALU_ADD 20 28 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb8 : bv 32 := 0x015e0ab3.
Lemma F_1ccb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x180)%Z) : word) = Some W_1ccb8.
Proof. vm_refl. Qed.
Lemma D_1ccb8 : decode_any W_1ccb8 = Some (Op ALU_ADD 21 28 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccbc : bv 32 := 0x016e0b33.
Lemma F_1ccbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x184)%Z) : word) = Some W_1ccbc.
Proof. vm_refl. Qed.
Lemma D_1ccbc : decode_any W_1ccbc = Some (Op ALU_ADD 22 28 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc0 : bv 32 := 0x0009a983.
Lemma F_1ccc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x188)%Z) : word) = Some W_1ccc0.
Proof. vm_refl. Qed.
Lemma D_1ccc0 : decode_any W_1ccc0 = Some (Load SZ4 true 19 19 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc4 : bv 32 := 0x000a2a03.
Lemma F_1ccc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x18c)%Z) : word) = Some W_1ccc4.
Proof. vm_refl. Qed.
Lemma D_1ccc4 : decode_any W_1ccc4 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc8 : bv 32 := 0x000faf83.
Lemma F_1ccc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x190)%Z) : word) = Some W_1ccc8.
Proof. vm_refl. Qed.
Lemma D_1ccc8 : decode_any W_1ccc8 = Some (Load SZ4 true 31 31 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cccc : bv 32 := 0x00042403.
Lemma F_1cccc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x194)%Z) : word) = Some W_1cccc.
Proof. vm_refl. Qed.
Lemma D_1cccc : decode_any W_1cccc = Some (Load SZ4 true 8 8 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd0 : bv 32 := 0x0004a483.
Lemma F_1ccd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x198)%Z) : word) = Some W_1ccd0.
Proof. vm_refl. Qed.
Lemma D_1ccd0 : decode_any W_1ccd0 = Some (Load SZ4 true 9 9 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd4 : bv 32 := 0x00092903.
Lemma F_1ccd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x19c)%Z) : word) = Some W_1ccd4.
Proof. vm_refl. Qed.
Lemma D_1ccd4 : decode_any W_1ccd4 = Some (Load SZ4 true 18 18 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd8 : bv 32 := 0x000aaa83.
Lemma F_1ccd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a0)%Z) : word) = Some W_1ccd8.
Proof. vm_refl. Qed.
Lemma D_1ccd8 : decode_any W_1ccd8 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccdc : bv 32 := 0x000b2b03.
Lemma F_1ccdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a4)%Z) : word) = Some W_1ccdc.
Proof. vm_refl. Qed.
Lemma D_1ccdc : decode_any W_1ccdc = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce0 : bv 32 := 0x01fa4fb3.
Lemma F_1cce0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1a8)%Z) : word) = Some W_1cce0.
Proof. vm_refl. Qed.
Lemma D_1cce0 : decode_any W_1cce0 = Some (Op ALU_XOR 31 20 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce4 : bv 32 := 0x00e75a13.
Lemma F_1cce4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1ac)%Z) : word) = Some W_1cce4.
Proof. vm_refl. Qed.
Lemma D_1cce4 : decode_any W_1cce4 = Some (ShiftImm ALU_SRL 20 14 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce8 : bv 32 := 0x008ac433.
Lemma F_1cce8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b0)%Z) : word) = Some W_1cce8.
Proof. vm_refl. Qed.
Lemma D_1cce8 : decode_any W_1cce8 = Some (Op ALU_XOR 8 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccec : bv 32 := 0x00e2da93.
Lemma F_1ccec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b4)%Z) : word) = Some W_1ccec.
Proof. vm_refl. Qed.
Lemma D_1ccec : decode_any W_1ccec = Some (ShiftImm ALU_SRL 21 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf0 : bv 32 := 0x009b44b3.
Lemma F_1ccf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1b8)%Z) : word) = Some W_1ccf0.
Proof. vm_refl. Qed.
Lemma D_1ccf0 : decode_any W_1ccf0 = Some (Op ALU_XOR 9 22 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf4 : bv 32 := 0x00e8db13.
Lemma F_1ccf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1bc)%Z) : word) = Some W_1ccf4.
Proof. vm_refl. Qed.
Lemma D_1ccf4 : decode_any W_1ccf4 = Some (ShiftImm ALU_SRL 22 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf8 : bv 32 := 0x3fcbfb93.
Lemma F_1ccf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c0)%Z) : word) = Some W_1ccf8.
Proof. vm_refl. Qed.
Lemma D_1ccf8 : decode_any W_1ccf8 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccfc : bv 32 := 0x3fcc7c13.
Lemma F_1ccfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c4)%Z) : word) = Some W_1ccfc.
Proof. vm_refl. Qed.
Lemma D_1ccfc : decode_any W_1ccfc = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd00 : bv 32 := 0x3fca7a13.
Lemma F_1cd00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1c8)%Z) : word) = Some W_1cd00.
Proof. vm_refl. Qed.
Lemma D_1cd00 : decode_any W_1cd00 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd04 : bv 32 := 0x3fcafa93.
Lemma F_1cd04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1cc)%Z) : word) = Some W_1cd04.
Proof. vm_refl. Qed.
Lemma D_1cd04 : decode_any W_1cd04 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd08 : bv 32 := 0x017e0bb3.
Lemma F_1cd08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d0)%Z) : word) = Some W_1cd08.
Proof. vm_refl. Qed.
Lemma D_1cd08 : decode_any W_1cd08 = Some (Op ALU_ADD 23 28 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd0c : bv 32 := 0x018e0c33.
Lemma F_1cd0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d4)%Z) : word) = Some W_1cd0c.
Proof. vm_refl. Qed.
Lemma D_1cd0c : decode_any W_1cd0c = Some (Op ALU_ADD 24 28 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd10 : bv 32 := 0x014e8a33.
Lemma F_1cd10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1d8)%Z) : word) = Some W_1cd10.
Proof. vm_refl. Qed.
Lemma D_1cd10 : decode_any W_1cd10 = Some (Op ALU_ADD 20 29 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd14 : bv 32 := 0x015e8ab3.
Lemma F_1cd14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1dc)%Z) : word) = Some W_1cd14.
Proof. vm_refl. Qed.
Lemma D_1cd14 : decode_any W_1cd14 = Some (Op ALU_ADD 21 29 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd18 : bv 32 := 0x000bab83.
Lemma F_1cd18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e0)%Z) : word) = Some W_1cd18.
Proof. vm_refl. Qed.
Lemma D_1cd18 : decode_any W_1cd18 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd1c : bv 32 := 0x000c2c03.
Lemma F_1cd1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e4)%Z) : word) = Some W_1cd1c.
Proof. vm_refl. Qed.
Lemma D_1cd1c : decode_any W_1cd1c = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd20 : bv 32 := 0x000a2a03.
Lemma F_1cd20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1e8)%Z) : word) = Some W_1cd20.
Proof. vm_refl. Qed.
Lemma D_1cd20 : decode_any W_1cd20 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd24 : bv 32 := 0x000aaa83.
Lemma F_1cd24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1ec)%Z) : word) = Some W_1cd24.
Proof. vm_refl. Qed.
Lemma D_1cd24 : decode_any W_1cd24 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd28 : bv 32 := 0x012bc933.
Lemma F_1cd28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f0)%Z) : word) = Some W_1cd28.
Proof. vm_refl. Qed.
Lemma D_1cd28 : decode_any W_1cd28 = Some (Op ALU_XOR 18 23 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd2c : bv 32 := 0x00e85b93.
Lemma F_1cd2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f4)%Z) : word) = Some W_1cd2c.
Proof. vm_refl. Qed.
Lemma D_1cd2c : decode_any W_1cd2c = Some (ShiftImm ALU_SRL 23 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd30 : bv 32 := 0x013c49b3.
Lemma F_1cd30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1f8)%Z) : word) = Some W_1cd30.
Proof. vm_refl. Qed.
Lemma D_1cd30 : decode_any W_1cd30 = Some (Op ALU_XOR 19 24 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd34 : bv 32 := 0x00e7dc13.
Lemma F_1cd34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x1fc)%Z) : word) = Some W_1cd34.
Proof. vm_refl. Qed.
Lemma D_1cd34 : decode_any W_1cd34 = Some (ShiftImm ALU_SRL 24 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd38 : bv 32 := 0x0187571b.
Lemma F_1cd38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x200)%Z) : word) = Some W_1cd38.
Proof. vm_refl. Qed.
Lemma D_1cd38 : decode_any W_1cd38 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd3c : bv 32 := 0x0182d29b.
Lemma F_1cd3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x204)%Z) : word) = Some W_1cd3c.
Proof. vm_refl. Qed.
Lemma D_1cd3c : decode_any W_1cd3c = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd40 : bv 32 := 0x0188d89b.
Lemma F_1cd40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x208)%Z) : word) = Some W_1cd40.
Proof. vm_refl. Qed.
Lemma D_1cd40 : decode_any W_1cd40 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd44 : bv 32 := 0x0188581b.
Lemma F_1cd44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x20c)%Z) : word) = Some W_1cd44.
Proof. vm_refl. Qed.
Lemma D_1cd44 : decode_any W_1cd44 = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd48 : bv 32 := 0x0187d79b.
Lemma F_1cd48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x210)%Z) : word) = Some W_1cd48.
Proof. vm_refl. Qed.
Lemma D_1cd48 : decode_any W_1cd48 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd4c : bv 32 := 0x3fcb7b13.
Lemma F_1cd4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x214)%Z) : word) = Some W_1cd4c.
Proof. vm_refl. Qed.
Lemma D_1cd4c : decode_any W_1cd4c = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd50 : bv 32 := 0x3fcbfb93.
Lemma F_1cd50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x218)%Z) : word) = Some W_1cd50.
Proof. vm_refl. Qed.
Lemma D_1cd50 : decode_any W_1cd50 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd54 : bv 32 := 0x3fcc7c13.
Lemma F_1cd54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x21c)%Z) : word) = Some W_1cd54.
Proof. vm_refl. Qed.
Lemma D_1cd54 : decode_any W_1cd54 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd58 : bv 32 := 0x00271713.
Lemma F_1cd58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x220)%Z) : word) = Some W_1cd58.
Proof. vm_refl. Qed.
Lemma D_1cd58 : decode_any W_1cd58 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd5c : bv 32 := 0x00229293.
Lemma F_1cd5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x224)%Z) : word) = Some W_1cd5c.
Proof. vm_refl. Qed.
Lemma D_1cd5c : decode_any W_1cd5c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd60 : bv 32 := 0x00289893.
Lemma F_1cd60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x228)%Z) : word) = Some W_1cd60.
Proof. vm_refl. Qed.
Lemma D_1cd60 : decode_any W_1cd60 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd64 : bv 32 := 0x00281813.
Lemma F_1cd64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x22c)%Z) : word) = Some W_1cd64.
Proof. vm_refl. Qed.
Lemma D_1cd64 : decode_any W_1cd64 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd68 : bv 32 := 0x00279793.
Lemma F_1cd68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x230)%Z) : word) = Some W_1cd68.
Proof. vm_refl. Qed.
Lemma D_1cd68 : decode_any W_1cd68 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd6c : bv 32 := 0x016e8b33.
Lemma F_1cd6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x234)%Z) : word) = Some W_1cd6c.
Proof. vm_refl. Qed.
Lemma D_1cd6c : decode_any W_1cd6c = Some (Op ALU_ADD 22 29 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd70 : bv 32 := 0x017e8bb3.
Lemma F_1cd70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x238)%Z) : word) = Some W_1cd70.
Proof. vm_refl. Qed.
Lemma D_1cd70 : decode_any W_1cd70 = Some (Op ALU_ADD 23 29 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd74 : bv 32 := 0x018e8c33.
Lemma F_1cd74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x23c)%Z) : word) = Some W_1cd74.
Proof. vm_refl. Qed.
Lemma D_1cd74 : decode_any W_1cd74 = Some (Op ALU_ADD 24 29 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd78 : bv 32 := 0x00ef0733.
Lemma F_1cd78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x240)%Z) : word) = Some W_1cd78.
Proof. vm_refl. Qed.
Lemma D_1cd78 : decode_any W_1cd78 = Some (Op ALU_ADD 14 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd7c : bv 32 := 0x005f02b3.
Lemma F_1cd7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x244)%Z) : word) = Some W_1cd7c.
Proof. vm_refl. Qed.
Lemma D_1cd7c : decode_any W_1cd7c = Some (Op ALU_ADD 5 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd80 : bv 32 := 0x011f08b3.
Lemma F_1cd80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x248)%Z) : word) = Some W_1cd80.
Proof. vm_refl. Qed.
Lemma D_1cd80 : decode_any W_1cd80 = Some (Op ALU_ADD 17 30 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd84 : bv 32 := 0x010f0833.
Lemma F_1cd84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x24c)%Z) : word) = Some W_1cd84.
Proof. vm_refl. Qed.
Lemma D_1cd84 : decode_any W_1cd84 = Some (Op ALU_ADD 16 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd88 : bv 32 := 0x00ff07b3.
Lemma F_1cd88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x250)%Z) : word) = Some W_1cd88.
Proof. vm_refl. Qed.
Lemma D_1cd88 : decode_any W_1cd88 = Some (Op ALU_ADD 15 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd8c : bv 32 := 0x000b2b03.
Lemma F_1cd8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x254)%Z) : word) = Some W_1cd8c.
Proof. vm_refl. Qed.
Lemma D_1cd8c : decode_any W_1cd8c = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd90 : bv 32 := 0x000bab83.
Lemma F_1cd90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x258)%Z) : word) = Some W_1cd90.
Proof. vm_refl. Qed.
Lemma D_1cd90 : decode_any W_1cd90 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd94 : bv 32 := 0x000c2c03.
Lemma F_1cd94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x25c)%Z) : word) = Some W_1cd94.
Proof. vm_refl. Qed.
Lemma D_1cd94 : decode_any W_1cd94 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd98 : bv 32 := 0x00072703.
Lemma F_1cd98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x260)%Z) : word) = Some W_1cd98.
Proof. vm_refl. Qed.
Lemma D_1cd98 : decode_any W_1cd98 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd9c : bv 32 := 0x0002a283.
Lemma F_1cd9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x264)%Z) : word) = Some W_1cd9c.
Proof. vm_refl. Qed.
Lemma D_1cd9c : decode_any W_1cd9c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda0 : bv 32 := 0x0008a883.
Lemma F_1cda0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x268)%Z) : word) = Some W_1cda0.
Proof. vm_refl. Qed.
Lemma D_1cda0 : decode_any W_1cda0 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda4 : bv 32 := 0x00082803.
Lemma F_1cda4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x26c)%Z) : word) = Some W_1cda4.
Proof. vm_refl. Qed.
Lemma D_1cda4 : decode_any W_1cda4 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda8 : bv 32 := 0x0007a783.
Lemma F_1cda8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x270)%Z) : word) = Some W_1cda8.
Proof. vm_refl. Qed.
Lemma D_1cda8 : decode_any W_1cda8 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdac : bv 32 := 0x01474733.
Lemma F_1cdac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x274)%Z) : word) = Some W_1cdac.
Proof. vm_refl. Qed.
Lemma D_1cdac : decode_any W_1cdac = Some (Op ALU_XOR 14 14 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb0 : bv 32 := 0x0152c2b3.
Lemma F_1cdb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x278)%Z) : word) = Some W_1cdb0.
Proof. vm_refl. Qed.
Lemma D_1cdb0 : decode_any W_1cdb0 = Some (Op ALU_XOR 5 5 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb4 : bv 32 := 0x0168c8b3.
Lemma F_1cdb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x27c)%Z) : word) = Some W_1cdb4.
Proof. vm_refl. Qed.
Lemma D_1cdb4 : decode_any W_1cdb4 = Some (Op ALU_XOR 17 17 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb8 : bv 32 := 0x01784833.
Lemma F_1cdb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x280)%Z) : word) = Some W_1cdb8.
Proof. vm_refl. Qed.
Lemma D_1cdb8 : decode_any W_1cdb8 = Some (Op ALU_XOR 16 16 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdbc : bv 32 := 0x0187c7b3.
Lemma F_1cdbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x284)%Z) : word) = Some W_1cdbc.
Proof. vm_refl. Qed.
Lemma D_1cdbc : decode_any W_1cdbc = Some (Op ALU_XOR 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc0 : bv 32 := 0x01f74733.
Lemma F_1cdc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x288)%Z) : word) = Some W_1cdc0.
Proof. vm_refl. Qed.
Lemma D_1cdc0 : decode_any W_1cdc0 = Some (Op ALU_XOR 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc4 : bv 32 := 0x0082c2b3.
Lemma F_1cdc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x28c)%Z) : word) = Some W_1cdc4.
Proof. vm_refl. Qed.
Lemma D_1cdc4 : decode_any W_1cdc4 = Some (Op ALU_XOR 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc8 : bv 32 := 0x0098c8b3.
Lemma F_1cdc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x290)%Z) : word) = Some W_1cdc8.
Proof. vm_refl. Qed.
Lemma D_1cdc8 : decode_any W_1cdc8 = Some (Op ALU_XOR 17 17 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdcc : bv 32 := 0x01284833.
Lemma F_1cdcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x294)%Z) : word) = Some W_1cdcc.
Proof. vm_refl. Qed.
Lemma D_1cdcc : decode_any W_1cdcc = Some (Op ALU_XOR 16 16 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd0 : bv 32 := 0x0137c7b3.
Lemma F_1cdd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x298)%Z) : word) = Some W_1cdd0.
Proof. vm_refl. Qed.
Lemma D_1cdd0 : decode_any W_1cdd0 = Some (Op ALU_XOR 15 15 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd4 : bv 32 := 0xe4659ce3.
Lemma F_1cdd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x29c)%Z) : word) = Some W_1cdd4.
Proof. vm_refl. Qed.
Lemma D_1cdd4 : decode_any W_1cdd4 = Some (Branch BC_NE 11 6 7768, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd8 : bv 32 := 0x00030593.
Lemma F_1cdd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a0)%Z) : word) = Some W_1cdd8.
Proof. vm_refl. Qed.
Lemma D_1cdd8 : decode_any W_1cdd8 = Some (OpImm ALU_ADD 11 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cddc : bv 32 := 0x01c0006f.
Lemma F_1cddc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a4)%Z) : word) = Some W_1cddc.
Proof. vm_refl. Qed.
Lemma D_1cddc : decode_any W_1cddc = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde0 : bv 32 := 0x00000513.
Lemma F_1cde0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2a8)%Z) : word) = Some W_1cde0.
Proof. vm_refl. Qed.
Lemma D_1cde0 : decode_any W_1cde0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde4 : bv 32 := 0x00008067.
Lemma F_1cde4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2ac)%Z) : word) = Some W_1cde4.
Proof. vm_refl. Qed.
Lemma D_1cde4 : decode_any W_1cde4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde8 : bv 32 := 0x00000893.
Lemma F_1cde8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b0)%Z) : word) = Some W_1cde8.
Proof. vm_refl. Qed.
Lemma D_1cde8 : decode_any W_1cde8 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdec : bv 32 := 0x00000293.
Lemma F_1cdec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b4)%Z) : word) = Some W_1cdec.
Proof. vm_refl. Qed.
Lemma D_1cdec : decode_any W_1cdec = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf0 : bv 32 := 0x00000813.
Lemma F_1cdf0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2b8)%Z) : word) = Some W_1cdf0.
Proof. vm_refl. Qed.
Lemma D_1cdf0 : decode_any W_1cdf0 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf4 : bv 32 := 0x00000793.
Lemma F_1cdf4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2bc)%Z) : word) = Some W_1cdf4.
Proof. vm_refl. Qed.
Lemma D_1cdf4 : decode_any W_1cdf4 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf8 : bv 32 := 0x0005a303.
Lemma F_1cdf8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c0)%Z) : word) = Some W_1cdf8.
Proof. vm_refl. Qed.
Lemma D_1cdf8 : decode_any W_1cdf8 = Some (Load SZ4 true 6 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdfc : bv 32 := 0x0045a383.
Lemma F_1cdfc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c4)%Z) : word) = Some W_1cdfc.
Proof. vm_refl. Qed.
Lemma D_1cdfc : decode_any W_1cdfc = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce00 : bv 32 := 0x0085ae03.
Lemma F_1ce00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2c8)%Z) : word) = Some W_1ce00.
Proof. vm_refl. Qed.
Lemma D_1ce00 : decode_any W_1ce00 = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce04 : bv 32 := 0x00c5ae83.
Lemma F_1ce04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2cc)%Z) : word) = Some W_1ce04.
Proof. vm_refl. Qed.
Lemma D_1ce04 : decode_any W_1ce04 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce08 : bv 32 := 0x00e34733.
Lemma F_1ce08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d0)%Z) : word) = Some W_1ce08.
Proof. vm_refl. Qed.
Lemma D_1ce08 : decode_any W_1ce08 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce0c : bv 32 := 0x0ff77313.
Lemma F_1ce0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d4)%Z) : word) = Some W_1ce0c.
Proof. vm_refl. Qed.
Lemma D_1ce0c : decode_any W_1ce0c = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce10 : bv 32 := 0x00231313.
Lemma F_1ce10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2d8)%Z) : word) = Some W_1ce10.
Proof. vm_refl. Qed.
Lemma D_1ce10 : decode_any W_1ce10 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce14 : bv 32 := 0x00650333.
Lemma F_1ce14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2dc)%Z) : word) = Some W_1ce14.
Proof. vm_refl. Qed.
Lemma D_1ce14 : decode_any W_1ce14 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce18 : bv 32 := 0x00032303.
Lemma F_1ce18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e0)%Z) : word) = Some W_1ce18.
Proof. vm_refl. Qed.
Lemma D_1ce18 : decode_any W_1ce18 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce1c : bv 32 := 0x0087571b.
Lemma F_1ce1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e4)%Z) : word) = Some W_1ce1c.
Proof. vm_refl. Qed.
Lemma D_1ce1c : decode_any W_1ce1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce20 : bv 32 := 0x00674733.
Lemma F_1ce20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2e8)%Z) : word) = Some W_1ce20.
Proof. vm_refl. Qed.
Lemma D_1ce20 : decode_any W_1ce20 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce24 : bv 32 := 0x0ff77313.
Lemma F_1ce24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2ec)%Z) : word) = Some W_1ce24.
Proof. vm_refl. Qed.
Lemma D_1ce24 : decode_any W_1ce24 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce28 : bv 32 := 0x00231313.
Lemma F_1ce28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f0)%Z) : word) = Some W_1ce28.
Proof. vm_refl. Qed.
Lemma D_1ce28 : decode_any W_1ce28 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce2c : bv 32 := 0x00650333.
Lemma F_1ce2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f4)%Z) : word) = Some W_1ce2c.
Proof. vm_refl. Qed.
Lemma D_1ce2c : decode_any W_1ce2c = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce30 : bv 32 := 0x00032303.
Lemma F_1ce30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2f8)%Z) : word) = Some W_1ce30.
Proof. vm_refl. Qed.
Lemma D_1ce30 : decode_any W_1ce30 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce34 : bv 32 := 0x0087571b.
Lemma F_1ce34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x2fc)%Z) : word) = Some W_1ce34.
Proof. vm_refl. Qed.
Lemma D_1ce34 : decode_any W_1ce34 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce38 : bv 32 := 0x00674733.
Lemma F_1ce38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x300)%Z) : word) = Some W_1ce38.
Proof. vm_refl. Qed.
Lemma D_1ce38 : decode_any W_1ce38 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce3c : bv 32 := 0x0ff77313.
Lemma F_1ce3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x304)%Z) : word) = Some W_1ce3c.
Proof. vm_refl. Qed.
Lemma D_1ce3c : decode_any W_1ce3c = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce40 : bv 32 := 0x00231313.
Lemma F_1ce40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x308)%Z) : word) = Some W_1ce40.
Proof. vm_refl. Qed.
Lemma D_1ce40 : decode_any W_1ce40 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce44 : bv 32 := 0x00650333.
Lemma F_1ce44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x30c)%Z) : word) = Some W_1ce44.
Proof. vm_refl. Qed.
Lemma D_1ce44 : decode_any W_1ce44 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce48 : bv 32 := 0x00032303.
Lemma F_1ce48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x310)%Z) : word) = Some W_1ce48.
Proof. vm_refl. Qed.
Lemma D_1ce48 : decode_any W_1ce48 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce4c : bv 32 := 0x0087571b.
Lemma F_1ce4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x314)%Z) : word) = Some W_1ce4c.
Proof. vm_refl. Qed.
Lemma D_1ce4c : decode_any W_1ce4c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce50 : bv 32 := 0x00674733.
Lemma F_1ce50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x318)%Z) : word) = Some W_1ce50.
Proof. vm_refl. Qed.
Lemma D_1ce50 : decode_any W_1ce50 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce54 : bv 32 := 0x0ff77313.
Lemma F_1ce54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x31c)%Z) : word) = Some W_1ce54.
Proof. vm_refl. Qed.
Lemma D_1ce54 : decode_any W_1ce54 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce58 : bv 32 := 0x00231313.
Lemma F_1ce58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x320)%Z) : word) = Some W_1ce58.
Proof. vm_refl. Qed.
Lemma D_1ce58 : decode_any W_1ce58 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce5c : bv 32 := 0x00650333.
Lemma F_1ce5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x324)%Z) : word) = Some W_1ce5c.
Proof. vm_refl. Qed.
Lemma D_1ce5c : decode_any W_1ce5c = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce60 : bv 32 := 0x00032303.
Lemma F_1ce60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x328)%Z) : word) = Some W_1ce60.
Proof. vm_refl. Qed.
Lemma D_1ce60 : decode_any W_1ce60 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce64 : bv 32 := 0x0072c2b3.
Lemma F_1ce64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x32c)%Z) : word) = Some W_1ce64.
Proof. vm_refl. Qed.
Lemma D_1ce64 : decode_any W_1ce64 = Some (Op ALU_XOR 5 5 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce68 : bv 32 := 0x0087571b.
Lemma F_1ce68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x330)%Z) : word) = Some W_1ce68.
Proof. vm_refl. Qed.
Lemma D_1ce68 : decode_any W_1ce68 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce6c : bv 32 := 0x00e2c733.
Lemma F_1ce6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x334)%Z) : word) = Some W_1ce6c.
Proof. vm_refl. Qed.
Lemma D_1ce6c : decode_any W_1ce6c = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce70 : bv 32 := 0x00e34733.
Lemma F_1ce70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x338)%Z) : word) = Some W_1ce70.
Proof. vm_refl. Qed.
Lemma D_1ce70 : decode_any W_1ce70 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce74 : bv 32 := 0x0ff77293.
Lemma F_1ce74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x33c)%Z) : word) = Some W_1ce74.
Proof. vm_refl. Qed.
Lemma D_1ce74 : decode_any W_1ce74 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce78 : bv 32 := 0x00229293.
Lemma F_1ce78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x340)%Z) : word) = Some W_1ce78.
Proof. vm_refl. Qed.
Lemma D_1ce78 : decode_any W_1ce78 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce7c : bv 32 := 0x005502b3.
Lemma F_1ce7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x344)%Z) : word) = Some W_1ce7c.
Proof. vm_refl. Qed.
Lemma D_1ce7c : decode_any W_1ce7c = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce80 : bv 32 := 0x0002a283.
Lemma F_1ce80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x348)%Z) : word) = Some W_1ce80.
Proof. vm_refl. Qed.
Lemma D_1ce80 : decode_any W_1ce80 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce84 : bv 32 := 0x0087571b.
Lemma F_1ce84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x34c)%Z) : word) = Some W_1ce84.
Proof. vm_refl. Qed.
Lemma D_1ce84 : decode_any W_1ce84 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce88 : bv 32 := 0x00574733.
Lemma F_1ce88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x350)%Z) : word) = Some W_1ce88.
Proof. vm_refl. Qed.
Lemma D_1ce88 : decode_any W_1ce88 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce8c : bv 32 := 0x0ff77293.
Lemma F_1ce8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x354)%Z) : word) = Some W_1ce8c.
Proof. vm_refl. Qed.
Lemma D_1ce8c : decode_any W_1ce8c = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce90 : bv 32 := 0x00229293.
Lemma F_1ce90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x358)%Z) : word) = Some W_1ce90.
Proof. vm_refl. Qed.
Lemma D_1ce90 : decode_any W_1ce90 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce94 : bv 32 := 0x005502b3.
Lemma F_1ce94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x35c)%Z) : word) = Some W_1ce94.
Proof. vm_refl. Qed.
Lemma D_1ce94 : decode_any W_1ce94 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce98 : bv 32 := 0x0002a283.
Lemma F_1ce98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x360)%Z) : word) = Some W_1ce98.
Proof. vm_refl. Qed.
Lemma D_1ce98 : decode_any W_1ce98 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce9c : bv 32 := 0x0087571b.
Lemma F_1ce9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x364)%Z) : word) = Some W_1ce9c.
Proof. vm_refl. Qed.
Lemma D_1ce9c : decode_any W_1ce9c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea0 : bv 32 := 0x00574733.
Lemma F_1cea0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x368)%Z) : word) = Some W_1cea0.
Proof. vm_refl. Qed.
Lemma D_1cea0 : decode_any W_1cea0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea4 : bv 32 := 0x0ff77293.
Lemma F_1cea4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x36c)%Z) : word) = Some W_1cea4.
Proof. vm_refl. Qed.
Lemma D_1cea4 : decode_any W_1cea4 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea8 : bv 32 := 0x00229293.
Lemma F_1cea8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x370)%Z) : word) = Some W_1cea8.
Proof. vm_refl. Qed.
Lemma D_1cea8 : decode_any W_1cea8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceac : bv 32 := 0x005502b3.
Lemma F_1ceac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x374)%Z) : word) = Some W_1ceac.
Proof. vm_refl. Qed.
Lemma D_1ceac : decode_any W_1ceac = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb0 : bv 32 := 0x0002a283.
Lemma F_1ceb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x378)%Z) : word) = Some W_1ceb0.
Proof. vm_refl. Qed.
Lemma D_1ceb0 : decode_any W_1ceb0 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb4 : bv 32 := 0x0087571b.
Lemma F_1ceb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x37c)%Z) : word) = Some W_1ceb4.
Proof. vm_refl. Qed.
Lemma D_1ceb4 : decode_any W_1ceb4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb8 : bv 32 := 0x00574733.
Lemma F_1ceb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x380)%Z) : word) = Some W_1ceb8.
Proof. vm_refl. Qed.
Lemma D_1ceb8 : decode_any W_1ceb8 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cebc : bv 32 := 0x0ff77293.
Lemma F_1cebc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x384)%Z) : word) = Some W_1cebc.
Proof. vm_refl. Qed.
Lemma D_1cebc : decode_any W_1cebc = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec0 : bv 32 := 0x00229293.
Lemma F_1cec0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x388)%Z) : word) = Some W_1cec0.
Proof. vm_refl. Qed.
Lemma D_1cec0 : decode_any W_1cec0 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec4 : bv 32 := 0x005502b3.
Lemma F_1cec4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x38c)%Z) : word) = Some W_1cec4.
Proof. vm_refl. Qed.
Lemma D_1cec4 : decode_any W_1cec4 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec8 : bv 32 := 0x0002a283.
Lemma F_1cec8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x390)%Z) : word) = Some W_1cec8.
Proof. vm_refl. Qed.
Lemma D_1cec8 : decode_any W_1cec8 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cecc : bv 32 := 0x01c8c8b3.
Lemma F_1cecc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x394)%Z) : word) = Some W_1cecc.
Proof. vm_refl. Qed.
Lemma D_1cecc : decode_any W_1cecc = Some (Op ALU_XOR 17 17 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced0 : bv 32 := 0x0087571b.
Lemma F_1ced0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x398)%Z) : word) = Some W_1ced0.
Proof. vm_refl. Qed.
Lemma D_1ced0 : decode_any W_1ced0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced4 : bv 32 := 0x00e8c733.
Lemma F_1ced4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x39c)%Z) : word) = Some W_1ced4.
Proof. vm_refl. Qed.
Lemma D_1ced4 : decode_any W_1ced4 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced8 : bv 32 := 0x00e2c733.
Lemma F_1ced8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a0)%Z) : word) = Some W_1ced8.
Proof. vm_refl. Qed.
Lemma D_1ced8 : decode_any W_1ced8 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cedc : bv 32 := 0x0ff77893.
Lemma F_1cedc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a4)%Z) : word) = Some W_1cedc.
Proof. vm_refl. Qed.
Lemma D_1cedc : decode_any W_1cedc = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee0 : bv 32 := 0x00289893.
Lemma F_1cee0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3a8)%Z) : word) = Some W_1cee0.
Proof. vm_refl. Qed.
Lemma D_1cee0 : decode_any W_1cee0 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee4 : bv 32 := 0x011508b3.
Lemma F_1cee4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3ac)%Z) : word) = Some W_1cee4.
Proof. vm_refl. Qed.
Lemma D_1cee4 : decode_any W_1cee4 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee8 : bv 32 := 0x0008a883.
Lemma F_1cee8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b0)%Z) : word) = Some W_1cee8.
Proof. vm_refl. Qed.
Lemma D_1cee8 : decode_any W_1cee8 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceec : bv 32 := 0x0087571b.
Lemma F_1ceec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b4)%Z) : word) = Some W_1ceec.
Proof. vm_refl. Qed.
Lemma D_1ceec : decode_any W_1ceec = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef0 : bv 32 := 0x01174733.
Lemma F_1cef0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3b8)%Z) : word) = Some W_1cef0.
Proof. vm_refl. Qed.
Lemma D_1cef0 : decode_any W_1cef0 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef4 : bv 32 := 0x0ff77893.
Lemma F_1cef4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3bc)%Z) : word) = Some W_1cef4.
Proof. vm_refl. Qed.
Lemma D_1cef4 : decode_any W_1cef4 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef8 : bv 32 := 0x00289893.
Lemma F_1cef8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c0)%Z) : word) = Some W_1cef8.
Proof. vm_refl. Qed.
Lemma D_1cef8 : decode_any W_1cef8 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cefc : bv 32 := 0x011508b3.
Lemma F_1cefc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c4)%Z) : word) = Some W_1cefc.
Proof. vm_refl. Qed.
Lemma D_1cefc : decode_any W_1cefc = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf00 : bv 32 := 0x0008a883.
Lemma F_1cf00 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3c8)%Z) : word) = Some W_1cf00.
Proof. vm_refl. Qed.
Lemma D_1cf00 : decode_any W_1cf00 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf04 : bv 32 := 0x0087571b.
Lemma F_1cf04 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3cc)%Z) : word) = Some W_1cf04.
Proof. vm_refl. Qed.
Lemma D_1cf04 : decode_any W_1cf04 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf08 : bv 32 := 0x01174733.
Lemma F_1cf08 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d0)%Z) : word) = Some W_1cf08.
Proof. vm_refl. Qed.
Lemma D_1cf08 : decode_any W_1cf08 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf0c : bv 32 := 0x0ff77893.
Lemma F_1cf0c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d4)%Z) : word) = Some W_1cf0c.
Proof. vm_refl. Qed.
Lemma D_1cf0c : decode_any W_1cf0c = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf10 : bv 32 := 0x00289893.
Lemma F_1cf10 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3d8)%Z) : word) = Some W_1cf10.
Proof. vm_refl. Qed.
Lemma D_1cf10 : decode_any W_1cf10 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf14 : bv 32 := 0x011508b3.
Lemma F_1cf14 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3dc)%Z) : word) = Some W_1cf14.
Proof. vm_refl. Qed.
Lemma D_1cf14 : decode_any W_1cf14 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf18 : bv 32 := 0x0008a883.
Lemma F_1cf18 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e0)%Z) : word) = Some W_1cf18.
Proof. vm_refl. Qed.
Lemma D_1cf18 : decode_any W_1cf18 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf1c : bv 32 := 0x0087571b.
Lemma F_1cf1c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e4)%Z) : word) = Some W_1cf1c.
Proof. vm_refl. Qed.
Lemma D_1cf1c : decode_any W_1cf1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf20 : bv 32 := 0x01174733.
Lemma F_1cf20 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3e8)%Z) : word) = Some W_1cf20.
Proof. vm_refl. Qed.
Lemma D_1cf20 : decode_any W_1cf20 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf24 : bv 32 := 0x0ff77893.
Lemma F_1cf24 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3ec)%Z) : word) = Some W_1cf24.
Proof. vm_refl. Qed.
Lemma D_1cf24 : decode_any W_1cf24 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf28 : bv 32 := 0x00289893.
Lemma F_1cf28 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f0)%Z) : word) = Some W_1cf28.
Proof. vm_refl. Qed.
Lemma D_1cf28 : decode_any W_1cf28 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf2c : bv 32 := 0x011508b3.
Lemma F_1cf2c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f4)%Z) : word) = Some W_1cf2c.
Proof. vm_refl. Qed.
Lemma D_1cf2c : decode_any W_1cf2c = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf30 : bv 32 := 0x0008a883.
Lemma F_1cf30 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3f8)%Z) : word) = Some W_1cf30.
Proof. vm_refl. Qed.
Lemma D_1cf30 : decode_any W_1cf30 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf34 : bv 32 := 0x01d84833.
Lemma F_1cf34 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x3fc)%Z) : word) = Some W_1cf34.
Proof. vm_refl. Qed.
Lemma D_1cf34 : decode_any W_1cf34 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf38 : bv 32 := 0x0087571b.
Lemma F_1cf38 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x400)%Z) : word) = Some W_1cf38.
Proof. vm_refl. Qed.
Lemma D_1cf38 : decode_any W_1cf38 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf3c : bv 32 := 0x00e84733.
Lemma F_1cf3c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x404)%Z) : word) = Some W_1cf3c.
Proof. vm_refl. Qed.
Lemma D_1cf3c : decode_any W_1cf3c = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf40 : bv 32 := 0x00e8c733.
Lemma F_1cf40 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x408)%Z) : word) = Some W_1cf40.
Proof. vm_refl. Qed.
Lemma D_1cf40 : decode_any W_1cf40 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf44 : bv 32 := 0x0ff77813.
Lemma F_1cf44 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x40c)%Z) : word) = Some W_1cf44.
Proof. vm_refl. Qed.
Lemma D_1cf44 : decode_any W_1cf44 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf48 : bv 32 := 0x00281813.
Lemma F_1cf48 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x410)%Z) : word) = Some W_1cf48.
Proof. vm_refl. Qed.
Lemma D_1cf48 : decode_any W_1cf48 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf4c : bv 32 := 0x01050833.
Lemma F_1cf4c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x414)%Z) : word) = Some W_1cf4c.
Proof. vm_refl. Qed.
Lemma D_1cf4c : decode_any W_1cf4c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf50 : bv 32 := 0x00082803.
Lemma F_1cf50 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x418)%Z) : word) = Some W_1cf50.
Proof. vm_refl. Qed.
Lemma D_1cf50 : decode_any W_1cf50 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf54 : bv 32 := 0x0087571b.
Lemma F_1cf54 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x41c)%Z) : word) = Some W_1cf54.
Proof. vm_refl. Qed.
Lemma D_1cf54 : decode_any W_1cf54 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf58 : bv 32 := 0x01074733.
Lemma F_1cf58 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x420)%Z) : word) = Some W_1cf58.
Proof. vm_refl. Qed.
Lemma D_1cf58 : decode_any W_1cf58 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf5c : bv 32 := 0x0ff77813.
Lemma F_1cf5c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x424)%Z) : word) = Some W_1cf5c.
Proof. vm_refl. Qed.
Lemma D_1cf5c : decode_any W_1cf5c = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf60 : bv 32 := 0x00281813.
Lemma F_1cf60 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x428)%Z) : word) = Some W_1cf60.
Proof. vm_refl. Qed.
Lemma D_1cf60 : decode_any W_1cf60 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf64 : bv 32 := 0x01050833.
Lemma F_1cf64 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x42c)%Z) : word) = Some W_1cf64.
Proof. vm_refl. Qed.
Lemma D_1cf64 : decode_any W_1cf64 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf68 : bv 32 := 0x00082803.
Lemma F_1cf68 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x430)%Z) : word) = Some W_1cf68.
Proof. vm_refl. Qed.
Lemma D_1cf68 : decode_any W_1cf68 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf6c : bv 32 := 0x0087571b.
Lemma F_1cf6c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x434)%Z) : word) = Some W_1cf6c.
Proof. vm_refl. Qed.
Lemma D_1cf6c : decode_any W_1cf6c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf70 : bv 32 := 0x01074733.
Lemma F_1cf70 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x438)%Z) : word) = Some W_1cf70.
Proof. vm_refl. Qed.
Lemma D_1cf70 : decode_any W_1cf70 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf74 : bv 32 := 0x0ff77813.
Lemma F_1cf74 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x43c)%Z) : word) = Some W_1cf74.
Proof. vm_refl. Qed.
Lemma D_1cf74 : decode_any W_1cf74 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf78 : bv 32 := 0x00281813.
Lemma F_1cf78 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x440)%Z) : word) = Some W_1cf78.
Proof. vm_refl. Qed.
Lemma D_1cf78 : decode_any W_1cf78 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf7c : bv 32 := 0x01050833.
Lemma F_1cf7c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x444)%Z) : word) = Some W_1cf7c.
Proof. vm_refl. Qed.
Lemma D_1cf7c : decode_any W_1cf7c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf80 : bv 32 := 0x00082803.
Lemma F_1cf80 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x448)%Z) : word) = Some W_1cf80.
Proof. vm_refl. Qed.
Lemma D_1cf80 : decode_any W_1cf80 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf84 : bv 32 := 0x0105a883.
Lemma F_1cf84 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x44c)%Z) : word) = Some W_1cf84.
Proof. vm_refl. Qed.
Lemma D_1cf84 : decode_any W_1cf84 = Some (Load SZ4 true 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf88 : bv 32 := 0x0087571b.
Lemma F_1cf88 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x450)%Z) : word) = Some W_1cf88.
Proof. vm_refl. Qed.
Lemma D_1cf88 : decode_any W_1cf88 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf8c : bv 32 := 0x01074733.
Lemma F_1cf8c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x454)%Z) : word) = Some W_1cf8c.
Proof. vm_refl. Qed.
Lemma D_1cf8c : decode_any W_1cf8c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf90 : bv 32 := 0x0ff77813.
Lemma F_1cf90 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x458)%Z) : word) = Some W_1cf90.
Proof. vm_refl. Qed.
Lemma D_1cf90 : decode_any W_1cf90 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf94 : bv 32 := 0x00281813.
Lemma F_1cf94 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x45c)%Z) : word) = Some W_1cf94.
Proof. vm_refl. Qed.
Lemma D_1cf94 : decode_any W_1cf94 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf98 : bv 32 := 0x01050833.
Lemma F_1cf98 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x460)%Z) : word) = Some W_1cf98.
Proof. vm_refl. Qed.
Lemma D_1cf98 : decode_any W_1cf98 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf9c : bv 32 := 0x00082803.
Lemma F_1cf9c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x464)%Z) : word) = Some W_1cf9c.
Proof. vm_refl. Qed.
Lemma D_1cf9c : decode_any W_1cf9c = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa0 : bv 32 := 0x0117c7b3.
Lemma F_1cfa0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x468)%Z) : word) = Some W_1cfa0.
Proof. vm_refl. Qed.
Lemma D_1cfa0 : decode_any W_1cfa0 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa4 : bv 32 := 0x0087571b.
Lemma F_1cfa4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x46c)%Z) : word) = Some W_1cfa4.
Proof. vm_refl. Qed.
Lemma D_1cfa4 : decode_any W_1cfa4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa8 : bv 32 := 0x00e7c733.
Lemma F_1cfa8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x470)%Z) : word) = Some W_1cfa8.
Proof. vm_refl. Qed.
Lemma D_1cfa8 : decode_any W_1cfa8 = Some (Op ALU_XOR 14 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfac : bv 32 := 0x00e84733.
Lemma F_1cfac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x474)%Z) : word) = Some W_1cfac.
Proof. vm_refl. Qed.
Lemma D_1cfac : decode_any W_1cfac = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb0 : bv 32 := 0x0ff77793.
Lemma F_1cfb0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x478)%Z) : word) = Some W_1cfb0.
Proof. vm_refl. Qed.
Lemma D_1cfb0 : decode_any W_1cfb0 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb4 : bv 32 := 0x00279793.
Lemma F_1cfb4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x47c)%Z) : word) = Some W_1cfb4.
Proof. vm_refl. Qed.
Lemma D_1cfb4 : decode_any W_1cfb4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb8 : bv 32 := 0x00f507b3.
Lemma F_1cfb8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x480)%Z) : word) = Some W_1cfb8.
Proof. vm_refl. Qed.
Lemma D_1cfb8 : decode_any W_1cfb8 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfbc : bv 32 := 0x0007a783.
Lemma F_1cfbc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x484)%Z) : word) = Some W_1cfbc.
Proof. vm_refl. Qed.
Lemma D_1cfbc : decode_any W_1cfbc = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc0 : bv 32 := 0x0087571b.
Lemma F_1cfc0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x488)%Z) : word) = Some W_1cfc0.
Proof. vm_refl. Qed.
Lemma D_1cfc0 : decode_any W_1cfc0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc4 : bv 32 := 0x00f74733.
Lemma F_1cfc4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x48c)%Z) : word) = Some W_1cfc4.
Proof. vm_refl. Qed.
Lemma D_1cfc4 : decode_any W_1cfc4 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc8 : bv 32 := 0x0ff77793.
Lemma F_1cfc8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x490)%Z) : word) = Some W_1cfc8.
Proof. vm_refl. Qed.
Lemma D_1cfc8 : decode_any W_1cfc8 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfcc : bv 32 := 0x00279793.
Lemma F_1cfcc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x494)%Z) : word) = Some W_1cfcc.
Proof. vm_refl. Qed.
Lemma D_1cfcc : decode_any W_1cfcc = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd0 : bv 32 := 0x00f507b3.
Lemma F_1cfd0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x498)%Z) : word) = Some W_1cfd0.
Proof. vm_refl. Qed.
Lemma D_1cfd0 : decode_any W_1cfd0 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd4 : bv 32 := 0x0007a783.
Lemma F_1cfd4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x49c)%Z) : word) = Some W_1cfd4.
Proof. vm_refl. Qed.
Lemma D_1cfd4 : decode_any W_1cfd4 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd8 : bv 32 := 0x0087571b.
Lemma F_1cfd8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a0)%Z) : word) = Some W_1cfd8.
Proof. vm_refl. Qed.
Lemma D_1cfd8 : decode_any W_1cfd8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfdc : bv 32 := 0x00f74733.
Lemma F_1cfdc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a4)%Z) : word) = Some W_1cfdc.
Proof. vm_refl. Qed.
Lemma D_1cfdc : decode_any W_1cfdc = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe0 : bv 32 := 0x0ff77793.
Lemma F_1cfe0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4a8)%Z) : word) = Some W_1cfe0.
Proof. vm_refl. Qed.
Lemma D_1cfe0 : decode_any W_1cfe0 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe4 : bv 32 := 0x00279793.
Lemma F_1cfe4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4ac)%Z) : word) = Some W_1cfe4.
Proof. vm_refl. Qed.
Lemma D_1cfe4 : decode_any W_1cfe4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe8 : bv 32 := 0x00f507b3.
Lemma F_1cfe8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b0)%Z) : word) = Some W_1cfe8.
Proof. vm_refl. Qed.
Lemma D_1cfe8 : decode_any W_1cfe8 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfec : bv 32 := 0x0007a783.
Lemma F_1cfec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b4)%Z) : word) = Some W_1cfec.
Proof. vm_refl. Qed.
Lemma D_1cfec : decode_any W_1cfec = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff0 : bv 32 := 0x0087571b.
Lemma F_1cff0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4b8)%Z) : word) = Some W_1cff0.
Proof. vm_refl. Qed.
Lemma D_1cff0 : decode_any W_1cff0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff4 : bv 32 := 0x00f74733.
Lemma F_1cff4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4bc)%Z) : word) = Some W_1cff4.
Proof. vm_refl. Qed.
Lemma D_1cff4 : decode_any W_1cff4 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff8 : bv 32 := 0x0ff77793.
Lemma F_1cff8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c0)%Z) : word) = Some W_1cff8.
Proof. vm_refl. Qed.
Lemma D_1cff8 : decode_any W_1cff8 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cffc : bv 32 := 0x00279793.
Lemma F_1cffc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c4)%Z) : word) = Some W_1cffc.
Proof. vm_refl. Qed.
Lemma D_1cffc : decode_any W_1cffc = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d000 : bv 32 := 0x00f507b3.
Lemma F_1d000 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4c8)%Z) : word) = Some W_1d000.
Proof. vm_refl. Qed.
Lemma D_1d000 : decode_any W_1d000 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d004 : bv 32 := 0x0007e783.
Lemma F_1d004 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4cc)%Z) : word) = Some W_1d004.
Proof. vm_refl. Qed.
Lemma D_1d004 : decode_any W_1d004 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d008 : bv 32 := 0x00c68633.
Lemma F_1d008 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d0)%Z) : word) = Some W_1d008.
Proof. vm_refl. Qed.
Lemma D_1d008 : decode_any W_1d008 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d00c : bv 32 := 0x0087571b.
Lemma F_1d00c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d4)%Z) : word) = Some W_1d00c.
Proof. vm_refl. Qed.
Lemma D_1d00c : decode_any W_1d00c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d010 : bv 32 := 0x00f74733.
Lemma F_1d010 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4d8)%Z) : word) = Some W_1d010.
Proof. vm_refl. Qed.
Lemma D_1d010 : decode_any W_1d010 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d014 : bv 32 := 0x01458593.
Lemma F_1d014 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4dc)%Z) : word) = Some W_1d014.
Proof. vm_refl. Qed.
Lemma D_1d014 : decode_any W_1d014 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d018 : bv 32 := 0x00800793.
Lemma F_1d018 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e0)%Z) : word) = Some W_1d018.
Proof. vm_refl. Qed.
Lemma D_1d018 : decode_any W_1d018 = Some (OpImm ALU_ADD 15 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d01c : bv 32 := 0xfff00693.
Lemma F_1d01c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e4)%Z) : word) = Some W_1d01c.
Proof. vm_refl. Qed.
Lemma D_1d01c : decode_any W_1d01c = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d020 : bv 32 := 0x10f66a63.
Lemma F_1d020 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4e8)%Z) : word) = Some W_1d020.
Proof. vm_refl. Qed.
Lemma D_1d020 : decode_any W_1d020 = Some (Branch BC_LTU 12 15 276, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d024 : bv 32 := 0x00700793.
Lemma F_1d024 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4ec)%Z) : word) = Some W_1d024.
Proof. vm_refl. Qed.
Lemma D_1d024 : decode_any W_1d024 = Some (OpImm ALU_ADD 15 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d028 : bv 32 := 0x0005c803.
Lemma F_1d028 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f0)%Z) : word) = Some W_1d028.
Proof. vm_refl. Qed.
Lemma D_1d028 : decode_any W_1d028 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d02c : bv 32 := 0x0015c883.
Lemma F_1d02c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f4)%Z) : word) = Some W_1d02c.
Proof. vm_refl. Qed.
Lemma D_1d02c : decode_any W_1d02c = Some (Load SZ1 false 17 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d030 : bv 32 := 0x0025c283.
Lemma F_1d030 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4f8)%Z) : word) = Some W_1d030.
Proof. vm_refl. Qed.
Lemma D_1d030 : decode_any W_1d030 = Some (Load SZ1 false 5 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d034 : bv 32 := 0x0035c303.
Lemma F_1d034 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x4fc)%Z) : word) = Some W_1d034.
Proof. vm_refl. Qed.
Lemma D_1d034 : decode_any W_1d034 = Some (Load SZ1 false 6 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d038 : bv 32 := 0x00e84833.
Lemma F_1d038 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x500)%Z) : word) = Some W_1d038.
Proof. vm_refl. Qed.
Lemma D_1d038 : decode_any W_1d038 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d03c : bv 32 := 0x0ff87813.
Lemma F_1d03c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x504)%Z) : word) = Some W_1d03c.
Proof. vm_refl. Qed.
Lemma D_1d03c : decode_any W_1d03c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d040 : bv 32 := 0x00281813.
Lemma F_1d040 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x508)%Z) : word) = Some W_1d040.
Proof. vm_refl. Qed.
Lemma D_1d040 : decode_any W_1d040 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d044 : bv 32 := 0x01050833.
Lemma F_1d044 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x50c)%Z) : word) = Some W_1d044.
Proof. vm_refl. Qed.
Lemma D_1d044 : decode_any W_1d044 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d048 : bv 32 := 0x00086803.
Lemma F_1d048 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x510)%Z) : word) = Some W_1d048.
Proof. vm_refl. Qed.
Lemma D_1d048 : decode_any W_1d048 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d04c : bv 32 := 0x00875713.
Lemma F_1d04c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x514)%Z) : word) = Some W_1d04c.
Proof. vm_refl. Qed.
Lemma D_1d04c : decode_any W_1d04c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d050 : bv 32 := 0x01074733.
Lemma F_1d050 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x518)%Z) : word) = Some W_1d050.
Proof. vm_refl. Qed.
Lemma D_1d050 : decode_any W_1d050 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d054 : bv 32 := 0x00e8c833.
Lemma F_1d054 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x51c)%Z) : word) = Some W_1d054.
Proof. vm_refl. Qed.
Lemma D_1d054 : decode_any W_1d054 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d058 : bv 32 := 0x0ff87813.
Lemma F_1d058 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x520)%Z) : word) = Some W_1d058.
Proof. vm_refl. Qed.
Lemma D_1d058 : decode_any W_1d058 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d05c : bv 32 := 0x00281813.
Lemma F_1d05c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x524)%Z) : word) = Some W_1d05c.
Proof. vm_refl. Qed.
Lemma D_1d05c : decode_any W_1d05c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d060 : bv 32 := 0x01050833.
Lemma F_1d060 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x528)%Z) : word) = Some W_1d060.
Proof. vm_refl. Qed.
Lemma D_1d060 : decode_any W_1d060 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d064 : bv 32 := 0x00086803.
Lemma F_1d064 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x52c)%Z) : word) = Some W_1d064.
Proof. vm_refl. Qed.
Lemma D_1d064 : decode_any W_1d064 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d068 : bv 32 := 0x00875713.
Lemma F_1d068 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x530)%Z) : word) = Some W_1d068.
Proof. vm_refl. Qed.
Lemma D_1d068 : decode_any W_1d068 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d06c : bv 32 := 0x01074733.
Lemma F_1d06c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x534)%Z) : word) = Some W_1d06c.
Proof. vm_refl. Qed.
Lemma D_1d06c : decode_any W_1d06c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d070 : bv 32 := 0x00e2c833.
Lemma F_1d070 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x538)%Z) : word) = Some W_1d070.
Proof. vm_refl. Qed.
Lemma D_1d070 : decode_any W_1d070 = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d074 : bv 32 := 0x0ff87813.
Lemma F_1d074 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x53c)%Z) : word) = Some W_1d074.
Proof. vm_refl. Qed.
Lemma D_1d074 : decode_any W_1d074 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d078 : bv 32 := 0x00281813.
Lemma F_1d078 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x540)%Z) : word) = Some W_1d078.
Proof. vm_refl. Qed.
Lemma D_1d078 : decode_any W_1d078 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d07c : bv 32 := 0x01050833.
Lemma F_1d07c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x544)%Z) : word) = Some W_1d07c.
Proof. vm_refl. Qed.
Lemma D_1d07c : decode_any W_1d07c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d080 : bv 32 := 0x00086803.
Lemma F_1d080 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x548)%Z) : word) = Some W_1d080.
Proof. vm_refl. Qed.
Lemma D_1d080 : decode_any W_1d080 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d084 : bv 32 := 0x00875713.
Lemma F_1d084 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x54c)%Z) : word) = Some W_1d084.
Proof. vm_refl. Qed.
Lemma D_1d084 : decode_any W_1d084 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d088 : bv 32 := 0x01074733.
Lemma F_1d088 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x550)%Z) : word) = Some W_1d088.
Proof. vm_refl. Qed.
Lemma D_1d088 : decode_any W_1d088 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d08c : bv 32 := 0x00e34833.
Lemma F_1d08c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x554)%Z) : word) = Some W_1d08c.
Proof. vm_refl. Qed.
Lemma D_1d08c : decode_any W_1d08c = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d090 : bv 32 := 0x0ff87813.
Lemma F_1d090 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x558)%Z) : word) = Some W_1d090.
Proof. vm_refl. Qed.
Lemma D_1d090 : decode_any W_1d090 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d094 : bv 32 := 0x00281813.
Lemma F_1d094 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x55c)%Z) : word) = Some W_1d094.
Proof. vm_refl. Qed.
Lemma D_1d094 : decode_any W_1d094 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d098 : bv 32 := 0x01050833.
Lemma F_1d098 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x560)%Z) : word) = Some W_1d098.
Proof. vm_refl. Qed.
Lemma D_1d098 : decode_any W_1d098 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d09c : bv 32 := 0x00086803.
Lemma F_1d09c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x564)%Z) : word) = Some W_1d09c.
Proof. vm_refl. Qed.
Lemma D_1d09c : decode_any W_1d09c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a0 : bv 32 := 0x00875713.
Lemma F_1d0a0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x568)%Z) : word) = Some W_1d0a0.
Proof. vm_refl. Qed.
Lemma D_1d0a0 : decode_any W_1d0a0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a4 : bv 32 := 0x01074733.
Lemma F_1d0a4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x56c)%Z) : word) = Some W_1d0a4.
Proof. vm_refl. Qed.
Lemma D_1d0a4 : decode_any W_1d0a4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a8 : bv 32 := 0x0045c803.
Lemma F_1d0a8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x570)%Z) : word) = Some W_1d0a8.
Proof. vm_refl. Qed.
Lemma D_1d0a8 : decode_any W_1d0a8 = Some (Load SZ1 false 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0ac : bv 32 := 0x0055c883.
Lemma F_1d0ac : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x574)%Z) : word) = Some W_1d0ac.
Proof. vm_refl. Qed.
Lemma D_1d0ac : decode_any W_1d0ac = Some (Load SZ1 false 17 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b0 : bv 32 := 0x0065c283.
Lemma F_1d0b0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x578)%Z) : word) = Some W_1d0b0.
Proof. vm_refl. Qed.
Lemma D_1d0b0 : decode_any W_1d0b0 = Some (Load SZ1 false 5 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b4 : bv 32 := 0x0075c303.
Lemma F_1d0b4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x57c)%Z) : word) = Some W_1d0b4.
Proof. vm_refl. Qed.
Lemma D_1d0b4 : decode_any W_1d0b4 = Some (Load SZ1 false 6 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b8 : bv 32 := 0x00e84833.
Lemma F_1d0b8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x580)%Z) : word) = Some W_1d0b8.
Proof. vm_refl. Qed.
Lemma D_1d0b8 : decode_any W_1d0b8 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0bc : bv 32 := 0x0ff87813.
Lemma F_1d0bc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x584)%Z) : word) = Some W_1d0bc.
Proof. vm_refl. Qed.
Lemma D_1d0bc : decode_any W_1d0bc = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c0 : bv 32 := 0x00281813.
Lemma F_1d0c0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x588)%Z) : word) = Some W_1d0c0.
Proof. vm_refl. Qed.
Lemma D_1d0c0 : decode_any W_1d0c0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c4 : bv 32 := 0x01050833.
Lemma F_1d0c4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x58c)%Z) : word) = Some W_1d0c4.
Proof. vm_refl. Qed.
Lemma D_1d0c4 : decode_any W_1d0c4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c8 : bv 32 := 0x00086803.
Lemma F_1d0c8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x590)%Z) : word) = Some W_1d0c8.
Proof. vm_refl. Qed.
Lemma D_1d0c8 : decode_any W_1d0c8 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0cc : bv 32 := 0x00875713.
Lemma F_1d0cc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x594)%Z) : word) = Some W_1d0cc.
Proof. vm_refl. Qed.
Lemma D_1d0cc : decode_any W_1d0cc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d0 : bv 32 := 0x01074733.
Lemma F_1d0d0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x598)%Z) : word) = Some W_1d0d0.
Proof. vm_refl. Qed.
Lemma D_1d0d0 : decode_any W_1d0d0 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d4 : bv 32 := 0x00e8c833.
Lemma F_1d0d4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x59c)%Z) : word) = Some W_1d0d4.
Proof. vm_refl. Qed.
Lemma D_1d0d4 : decode_any W_1d0d4 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d8 : bv 32 := 0x0ff87813.
Lemma F_1d0d8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a0)%Z) : word) = Some W_1d0d8.
Proof. vm_refl. Qed.
Lemma D_1d0d8 : decode_any W_1d0d8 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0dc : bv 32 := 0x00281813.
Lemma F_1d0dc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a4)%Z) : word) = Some W_1d0dc.
Proof. vm_refl. Qed.
Lemma D_1d0dc : decode_any W_1d0dc = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e0 : bv 32 := 0x01050833.
Lemma F_1d0e0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5a8)%Z) : word) = Some W_1d0e0.
Proof. vm_refl. Qed.
Lemma D_1d0e0 : decode_any W_1d0e0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e4 : bv 32 := 0x00086803.
Lemma F_1d0e4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5ac)%Z) : word) = Some W_1d0e4.
Proof. vm_refl. Qed.
Lemma D_1d0e4 : decode_any W_1d0e4 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e8 : bv 32 := 0x00875713.
Lemma F_1d0e8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b0)%Z) : word) = Some W_1d0e8.
Proof. vm_refl. Qed.
Lemma D_1d0e8 : decode_any W_1d0e8 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0ec : bv 32 := 0x01074733.
Lemma F_1d0ec : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b4)%Z) : word) = Some W_1d0ec.
Proof. vm_refl. Qed.
Lemma D_1d0ec : decode_any W_1d0ec = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f0 : bv 32 := 0x00e2c833.
Lemma F_1d0f0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5b8)%Z) : word) = Some W_1d0f0.
Proof. vm_refl. Qed.
Lemma D_1d0f0 : decode_any W_1d0f0 = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f4 : bv 32 := 0x0ff87813.
Lemma F_1d0f4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5bc)%Z) : word) = Some W_1d0f4.
Proof. vm_refl. Qed.
Lemma D_1d0f4 : decode_any W_1d0f4 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f8 : bv 32 := 0x00281813.
Lemma F_1d0f8 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c0)%Z) : word) = Some W_1d0f8.
Proof. vm_refl. Qed.
Lemma D_1d0f8 : decode_any W_1d0f8 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0fc : bv 32 := 0x01050833.
Lemma F_1d0fc : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c4)%Z) : word) = Some W_1d0fc.
Proof. vm_refl. Qed.
Lemma D_1d0fc : decode_any W_1d0fc = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d100 : bv 32 := 0x00086803.
Lemma F_1d100 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5c8)%Z) : word) = Some W_1d100.
Proof. vm_refl. Qed.
Lemma D_1d100 : decode_any W_1d100 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d104 : bv 32 := 0x00875713.
Lemma F_1d104 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5cc)%Z) : word) = Some W_1d104.
Proof. vm_refl. Qed.
Lemma D_1d104 : decode_any W_1d104 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d108 : bv 32 := 0x01074733.
Lemma F_1d108 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d0)%Z) : word) = Some W_1d108.
Proof. vm_refl. Qed.
Lemma D_1d108 : decode_any W_1d108 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d10c : bv 32 := 0x00e34833.
Lemma F_1d10c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d4)%Z) : word) = Some W_1d10c.
Proof. vm_refl. Qed.
Lemma D_1d10c : decode_any W_1d10c = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d110 : bv 32 := 0x0ff87813.
Lemma F_1d110 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5d8)%Z) : word) = Some W_1d110.
Proof. vm_refl. Qed.
Lemma D_1d110 : decode_any W_1d110 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d114 : bv 32 := 0x00281813.
Lemma F_1d114 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5dc)%Z) : word) = Some W_1d114.
Proof. vm_refl. Qed.
Lemma D_1d114 : decode_any W_1d114 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d118 : bv 32 := 0x01050833.
Lemma F_1d118 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e0)%Z) : word) = Some W_1d118.
Proof. vm_refl. Qed.
Lemma D_1d118 : decode_any W_1d118 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d11c : bv 32 := 0x00086803.
Lemma F_1d11c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e4)%Z) : word) = Some W_1d11c.
Proof. vm_refl. Qed.
Lemma D_1d11c : decode_any W_1d11c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d120 : bv 32 := 0xff860613.
Lemma F_1d120 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5e8)%Z) : word) = Some W_1d120.
Proof. vm_refl. Qed.
Lemma D_1d120 : decode_any W_1d120 = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d124 : bv 32 := 0x00875713.
Lemma F_1d124 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5ec)%Z) : word) = Some W_1d124.
Proof. vm_refl. Qed.
Lemma D_1d124 : decode_any W_1d124 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d128 : bv 32 := 0x00858593.
Lemma F_1d128 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f0)%Z) : word) = Some W_1d128.
Proof. vm_refl. Qed.
Lemma D_1d128 : decode_any W_1d128 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d12c : bv 32 := 0x01074733.
Lemma F_1d12c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f4)%Z) : word) = Some W_1d12c.
Proof. vm_refl. Qed.
Lemma D_1d12c : decode_any W_1d12c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d130 : bv 32 := 0xeec7ece3.
Lemma F_1d130 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5f8)%Z) : word) = Some W_1d130.
Proof. vm_refl. Qed.
Lemma D_1d130 : decode_any W_1d130 = Some (Branch BC_LTU 15 12 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d134 : bv 32 := 0x0206d693.
Lemma F_1d134 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x5fc)%Z) : word) = Some W_1d134.
Proof. vm_refl. Qed.
Lemma D_1d134 : decode_any W_1d134 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d138 : bv 32 := 0x02060a63.
Lemma F_1d138 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x600)%Z) : word) = Some W_1d138.
Proof. vm_refl. Qed.
Lemma D_1d138 : decode_any W_1d138 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d13c : bv 32 := 0x00c58633.
Lemma F_1d13c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x604)%Z) : word) = Some W_1d13c.
Proof. vm_refl. Qed.
Lemma D_1d13c : decode_any W_1d13c = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d140 : bv 32 := 0x0005c783.
Lemma F_1d140 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x608)%Z) : word) = Some W_1d140.
Proof. vm_refl. Qed.
Lemma D_1d140 : decode_any W_1d140 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d144 : bv 32 := 0x00e7c7b3.
Lemma F_1d144 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x60c)%Z) : word) = Some W_1d144.
Proof. vm_refl. Qed.
Lemma D_1d144 : decode_any W_1d144 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d148 : bv 32 := 0x0ff7f793.
Lemma F_1d148 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x610)%Z) : word) = Some W_1d148.
Proof. vm_refl. Qed.
Lemma D_1d148 : decode_any W_1d148 = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d14c : bv 32 := 0x00279793.
Lemma F_1d14c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x614)%Z) : word) = Some W_1d14c.
Proof. vm_refl. Qed.
Lemma D_1d14c : decode_any W_1d14c = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d150 : bv 32 := 0x00f507b3.
Lemma F_1d150 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x618)%Z) : word) = Some W_1d150.
Proof. vm_refl. Qed.
Lemma D_1d150 : decode_any W_1d150 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d154 : bv 32 := 0x0007e783.
Lemma F_1d154 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x61c)%Z) : word) = Some W_1d154.
Proof. vm_refl. Qed.
Lemma D_1d154 : decode_any W_1d154 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d158 : bv 32 := 0x00875713.
Lemma F_1d158 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x620)%Z) : word) = Some W_1d158.
Proof. vm_refl. Qed.
Lemma D_1d158 : decode_any W_1d158 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d15c : bv 32 := 0x00158813.
Lemma F_1d15c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x624)%Z) : word) = Some W_1d15c.
Proof. vm_refl. Qed.
Lemma D_1d15c : decode_any W_1d15c = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d160 : bv 32 := 0x00f74733.
Lemma F_1d160 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x628)%Z) : word) = Some W_1d160.
Proof. vm_refl. Qed.
Lemma D_1d160 : decode_any W_1d160 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d164 : bv 32 := 0x00080593.
Lemma F_1d164 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x62c)%Z) : word) = Some W_1d164.
Proof. vm_refl. Qed.
Lemma D_1d164 : decode_any W_1d164 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d168 : bv 32 := 0xfcc81ce3.
Lemma F_1d168 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x630)%Z) : word) = Some W_1d168.
Proof. vm_refl. Qed.
Lemma D_1d168 : decode_any W_1d168 = Some (Branch BC_NE 16 12 8152, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d16c : bv 32 := 0x00d74533.
Lemma F_1d16c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x634)%Z) : word) = Some W_1d16c.
Proof. vm_refl. Qed.
Lemma D_1d16c : decode_any W_1d16c = Some (Op ALU_XOR 10 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d170 : bv 32 := 0x04813403.
Lemma F_1d170 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x638)%Z) : word) = Some W_1d170.
Proof. vm_refl. Qed.
Lemma D_1d170 : decode_any W_1d170 = Some (Load SZ8 true 8 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d174 : bv 32 := 0x04013483.
Lemma F_1d174 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x63c)%Z) : word) = Some W_1d174.
Proof. vm_refl. Qed.
Lemma D_1d174 : decode_any W_1d174 = Some (Load SZ8 true 9 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d178 : bv 32 := 0x03813903.
Lemma F_1d178 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x640)%Z) : word) = Some W_1d178.
Proof. vm_refl. Qed.
Lemma D_1d178 : decode_any W_1d178 = Some (Load SZ8 true 18 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d17c : bv 32 := 0x03013983.
Lemma F_1d17c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x644)%Z) : word) = Some W_1d17c.
Proof. vm_refl. Qed.
Lemma D_1d17c : decode_any W_1d17c = Some (Load SZ8 true 19 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d180 : bv 32 := 0x02813a03.
Lemma F_1d180 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x648)%Z) : word) = Some W_1d180.
Proof. vm_refl. Qed.
Lemma D_1d180 : decode_any W_1d180 = Some (Load SZ8 true 20 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d184 : bv 32 := 0x02013a83.
Lemma F_1d184 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x64c)%Z) : word) = Some W_1d184.
Proof. vm_refl. Qed.
Lemma D_1d184 : decode_any W_1d184 = Some (Load SZ8 true 21 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d188 : bv 32 := 0x01813b03.
Lemma F_1d188 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x650)%Z) : word) = Some W_1d188.
Proof. vm_refl. Qed.
Lemma D_1d188 : decode_any W_1d188 = Some (Load SZ8 true 22 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d18c : bv 32 := 0x01013b83.
Lemma F_1d18c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x654)%Z) : word) = Some W_1d18c.
Proof. vm_refl. Qed.
Lemma D_1d18c : decode_any W_1d18c = Some (Load SZ8 true 23 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d190 : bv 32 := 0x00813c03.
Lemma F_1d190 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x658)%Z) : word) = Some W_1d190.
Proof. vm_refl. Qed.
Lemma D_1d190 : decode_any W_1d190 = Some (Load SZ8 true 24 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d194 : bv 32 := 0x05010113.
Lemma F_1d194 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x65c)%Z) : word) = Some W_1d194.
Proof. vm_refl. Qed.
Lemma D_1d194 : decode_any W_1d194 = Some (OpImm ALU_ADD 2 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d198 : bv 32 := 0x00008067.
Lemma F_1d198 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32_z + 0x660)%Z) : word) = Some W_1d198.
Proof. vm_refl. Qed.
Lemma D_1d198 : decode_any W_1d198 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d19c : bv 32 := 0x02061613.
Lemma F_1d19c : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr Symbols.Plain.s_crc32) : word) = Some W_1d19c.
Proof. vm_refl. Qed.
Lemma D_1d19c : decode_any W_1d19c = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d1a0 : bv 32 := 0x02065613.
Lemma F_1d1a0 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32 + 0x4)%Z) : word) = Some W_1d1a0.
Proof. vm_refl. Qed.
Lemma D_1d1a0 : decode_any W_1d1a0 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d1a4 : bv 32 := 0x995ff06f.
Lemma F_1d1a4 : fetch_word Src_zlib_minigzip_fuzzer_repro.M.loaded_segments ((symaddr (Symbols.Plain.s_crc32 + 0x8)%Z) : word) = Some W_1d1a4.
Proof. vm_refl. Qed.
Lemma D_1d1a4 : decode_any W_1d1a4 = Some (Jal 0 2095508, 4%Z).
Proof. vm_refl. Qed.
