(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. *)
(* Modified by Theorem Labs, 2026-12: copied for the S0 walk form of the UBSan harness (U0 names as S0U), module paths pointing at asan_agrees_alloc_forced_only, its comments reworded, from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/U0Fuzz_code14.v (lines 1-1015), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Code facts of crc32_combine_gen / crc32_combine_op / crc32_combine at the UBSan image of zlib 1.4; N-prefixed names,
   so no clash with the facts of S0UFuzz_code.v. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_checksum_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.
Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* crc32_combine_gen *)
Definition NW_14c90 : bv 32 := 0x0a054663.
Lemma NF_14c90 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14cf0 : word) = Some NW_14c90.
Proof. vm_refl. Qed.
Lemma ND_14c90 : decode_any NW_14c90 = Some (Branch BC_LT 10 0 172, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c94 : bv 32 := 0x00100593.
Lemma NF_14c94 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14cf4 : word) = Some NW_14c94.
Proof. vm_refl. Qed.
Lemma ND_14c94 : decode_any NW_14c94 = Some (OpImm ALU_ADD 11 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c98 : bv 32 := 0x0a050663.
Lemma NF_14c98 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14cf8 : word) = Some NW_14c98.
Proof. vm_refl. Qed.
Lemma ND_14c98 : decode_any NW_14c98 = Some (Branch BC_EQ 10 0 172, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c9c : bv 32 := 0x00300613.
Lemma NF_14c9c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14cfc : word) = Some NW_14c9c.
Proof. vm_refl. Qed.
Lemma ND_14c9c : decode_any NW_14c9c = Some (OpImm ALU_ADD 12 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ca0 : bv 32 := 0x01f59693.
Lemma NF_14ca0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d00 : word) = Some NW_14ca0.
Proof. vm_refl. Qed.
Lemma ND_14ca0 : decode_any NW_14ca0 = Some (ShiftImm ALU_SLL 13 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ca4 : bv 32 := 0xffffd597.
Lemma NF_14ca4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d04 : word) = Some NW_14ca4.
Proof. vm_refl. Qed.
Lemma ND_14ca4 : decode_any NW_14ca4 = Some (Auipc 11 1048573, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ca8 : bv 32 := 0x1db717b7.
Lemma NF_14ca8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d08 : word) = Some NW_14ca8.
Proof. vm_refl. Qed.
Lemma ND_14ca8 : decode_any NW_14ca8 = Some (Lui 15 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cac : bv 32 := 0xc5058713.
Lemma NF_14cac : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d0c : word) = Some NW_14cac.
Proof. vm_refl. Qed.
Lemma ND_14cac : decode_any NW_14cac = Some (OpImm ALU_ADD 14 11 3152, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cb0 : bv 32 := 0x00379593.
Lemma NF_14cb0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d10 : word) = Some NW_14cb0.
Proof. vm_refl. Qed.
Lemma ND_14cb0 : decode_any NW_14cb0 = Some (ShiftImm ALU_SLL 11 15 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cb4 : bv 32 := 0xfff74793.
Lemma NF_14cb4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d14 : word) = Some NW_14cb4.
Proof. vm_refl. Qed.
Lemma ND_14cb4 : decode_any NW_14cb4 = Some (OpImm ALU_XOR 15 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cb8 : bv 32 := 0x32058813.
Lemma NF_14cb8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d18 : word) = Some NW_14cb8.
Proof. vm_refl. Qed.
Lemma ND_14cb8 : decode_any NW_14cb8 = Some (OpImm ALU_ADD 16 11 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cbc : bv 32 := 0x00068893.
Lemma NF_14cbc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d1c : word) = Some NW_14cbc.
Proof. vm_refl. Qed.
Lemma ND_14cbc : decode_any NW_14cbc = Some (OpImm ALU_ADD 17 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cc0 : bv 32 := 0x0180006f.
Lemma NF_14cc0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d20 : word) = Some NW_14cc0.
Proof. vm_refl. Qed.
Lemma ND_14cc0 : decode_any NW_14cc0 = Some (Jal 0 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cc4 : bv 32 := 0x00088593.
Lemma NF_14cc4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d24 : word) = Some NW_14cc4.
Proof. vm_refl. Qed.
Lemma ND_14cc4 : decode_any NW_14cc4 = Some (OpImm ALU_ADD 11 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cc8 : bv 32 := 0x00155513.
Lemma NF_14cc8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d28 : word) = Some NW_14cc8.
Proof. vm_refl. Qed.
Lemma ND_14cc8 : decode_any NW_14cc8 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ccc : bv 32 := 0x00160613.
Lemma NF_14ccc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d2c : word) = Some NW_14ccc.
Proof. vm_refl. Qed.
Lemma ND_14ccc : decode_any NW_14ccc = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cd0 : bv 32 := 0x00058893.
Lemma NF_14cd0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d30 : word) = Some NW_14cd0.
Proof. vm_refl. Qed.
Lemma ND_14cd0 : decode_any NW_14cd0 = Some (OpImm ALU_ADD 17 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cd4 : bv 32 := 0x06050063.
Lemma NF_14cd4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d34 : word) = Some NW_14cd4.
Proof. vm_refl. Qed.
Lemma ND_14cd4 : decode_any NW_14cd4 = Some (Branch BC_EQ 10 0 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cd8 : bv 32 := 0x00157593.
Lemma NF_14cd8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d38 : word) = Some NW_14cd8.
Proof. vm_refl. Qed.
Lemma ND_14cd8 : decode_any NW_14cd8 = Some (OpImm ALU_AND 11 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cdc : bv 32 := 0xfe0584e3.
Lemma NF_14cdc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d3c : word) = Some NW_14cdc.
Proof. vm_refl. Qed.
Lemma ND_14cdc : decode_any NW_14cdc = Some (Branch BC_EQ 11 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ce0 : bv 32 := 0x01f67293.
Lemma NF_14ce0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d40 : word) = Some NW_14ce0.
Proof. vm_refl. Qed.
Lemma ND_14ce0 : decode_any NW_14ce0 = Some (OpImm ALU_AND 5 12 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ce4 : bv 32 := 0x00229293.
Lemma NF_14ce4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d44 : word) = Some NW_14ce4.
Proof. vm_refl. Qed.
Lemma ND_14ce4 : decode_any NW_14ce4 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ce8 : bv 32 := 0x0657e263.
Lemma NF_14ce8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d48 : word) = Some NW_14ce8.
Proof. vm_refl. Qed.
Lemma ND_14ce8 : decode_any NW_14ce8 = Some (Branch BC_LTU 15 5 100, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cec : bv 32 := 0x00000593.
Lemma NF_14cec : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d4c : word) = Some NW_14cec.
Proof. vm_refl. Qed.
Lemma ND_14cec : decode_any NW_14cec = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cf0 : bv 32 := 0x005702b3.
Lemma NF_14cf0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d50 : word) = Some NW_14cf0.
Proof. vm_refl. Qed.
Lemma ND_14cf0 : decode_any NW_14cf0 = Some (Op ALU_ADD 5 14 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cf4 : bv 32 := 0x0002e283.
Lemma NF_14cf4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d54 : word) = Some NW_14cf4.
Proof. vm_refl. Qed.
Lemma ND_14cf4 : decode_any NW_14cf4 = Some (Load SZ4 false 5 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cf8 : bv 32 := 0x00068313.
Lemma NF_14cf8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d58 : word) = Some NW_14cf8.
Proof. vm_refl. Qed.
Lemma ND_14cf8 : decode_any NW_14cf8 = Some (OpImm ALU_ADD 6 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14cfc : bv 32 := 0x01c0006f.
Lemma NF_14cfc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d5c : word) = Some NW_14cfc.
Proof. vm_refl. Qed.
Lemma ND_14cfc : decode_any NW_14cfc = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d00 : bv 32 := 0x00135313.
Lemma NF_14d00 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d60 : word) = Some NW_14d00.
Proof. vm_refl. Qed.
Lemma ND_14d00 : decode_any NW_14d00 = Some (ShiftImm ALU_SRL 6 6 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d04 : bv 32 := 0x03f89393.
Lemma NF_14d04 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d64 : word) = Some NW_14d04.
Proof. vm_refl. Qed.
Lemma ND_14d04 : decode_any NW_14d04 = Some (ShiftImm ALU_SLL 7 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d08 : bv 32 := 0x43f3d393.
Lemma NF_14d08 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d68 : word) = Some NW_14d08.
Proof. vm_refl. Qed.
Lemma ND_14d08 : decode_any NW_14d08 = Some (ShiftImm ALU_SRA 7 7 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d0c : bv 32 := 0x0018d893.
Lemma NF_14d0c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d6c : word) = Some NW_14d0c.
Proof. vm_refl. Qed.
Lemma ND_14d0c : decode_any NW_14d0c = Some (ShiftImm ALU_SRL 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d10 : bv 32 := 0x0103f3b3.
Lemma NF_14d10 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d70 : word) = Some NW_14d10.
Proof. vm_refl. Qed.
Lemma ND_14d10 : decode_any NW_14d10 = Some (Op ALU_AND 7 7 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d14 : bv 32 := 0x0078c8b3.
Lemma NF_14d14 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d74 : word) = Some NW_14d14.
Proof. vm_refl. Qed.
Lemma ND_14d14 : decode_any NW_14d14 = Some (Op ALU_XOR 17 17 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d18 : bv 32 := 0x005373b3.
Lemma NF_14d18 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d78 : word) = Some NW_14d18.
Proof. vm_refl. Qed.
Lemma ND_14d18 : decode_any NW_14d18 = Some (Op ALU_AND 7 6 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d1c : bv 32 := 0xfe0382e3.
Lemma NF_14d1c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d7c : word) = Some NW_14d1c.
Proof. vm_refl. Qed.
Lemma ND_14d1c : decode_any NW_14d1c = Some (Branch BC_EQ 7 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d20 : bv 32 := 0xfff30393.
Lemma NF_14d20 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d80 : word) = Some NW_14d20.
Proof. vm_refl. Qed.
Lemma ND_14d20 : decode_any NW_14d20 = Some (OpImm ALU_ADD 7 6 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d24 : bv 32 := 0x0053f3b3.
Lemma NF_14d24 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d84 : word) = Some NW_14d24.
Proof. vm_refl. Qed.
Lemma ND_14d24 : decode_any NW_14d24 = Some (Op ALU_AND 7 7 5, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d28 : bv 32 := 0x0115c5b3.
Lemma NF_14d28 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d88 : word) = Some NW_14d28.
Proof. vm_refl. Qed.
Lemma ND_14d28 : decode_any NW_14d28 = Some (Op ALU_XOR 11 11 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d2c : bv 32 := 0xfc039ae3.
Lemma NF_14d2c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d8c : word) = Some NW_14d2c.
Proof. vm_refl. Qed.
Lemma ND_14d2c : decode_any NW_14d2c = Some (Branch BC_NE 7 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d30 : bv 32 := 0xf99ff06f.
Lemma NF_14d30 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d90 : word) = Some NW_14d30.
Proof. vm_refl. Qed.
Lemma ND_14d30 : decode_any NW_14d30 = Some (Jal 0 2097048, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d34 : bv 32 := 0x00058513.
Lemma NF_14d34 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d94 : word) = Some NW_14d34.
Proof. vm_refl. Qed.
Lemma ND_14d34 : decode_any NW_14d34 = Some (OpImm ALU_ADD 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d38 : bv 32 := 0x00008067.
Lemma NF_14d38 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d98 : word) = Some NW_14d38.
Proof. vm_refl. Qed.
Lemma ND_14d38 : decode_any NW_14d38 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d3c : bv 32 := 0x00000513.
Lemma NF_14d3c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14d9c : word) = Some NW_14d3c.
Proof. vm_refl. Qed.
Lemma ND_14d3c : decode_any NW_14d3c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d40 : bv 32 := 0x00008067.
Lemma NF_14d40 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14da0 : word) = Some NW_14d40.
Proof. vm_refl. Qed.
Lemma ND_14d40 : decode_any NW_14d40 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d44 : bv 32 := 0x01f59513.
Lemma NF_14d44 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14da4 : word) = Some NW_14d44.
Proof. vm_refl. Qed.
Lemma ND_14d44 : decode_any NW_14d44 = Some (ShiftImm ALU_SLL 10 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d48 : bv 32 := 0x00008067.
Lemma NF_14d48 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14da8 : word) = Some NW_14d48.
Proof. vm_refl. Qed.
Lemma ND_14d48 : decode_any NW_14d48 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14d4c : bv 32 := 0xc0001073.
Lemma NF_14d4c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dac : word) = Some NW_14d4c.
Proof. vm_refl. Qed.
Lemma ND_14d4c : decode_any NW_14d4c = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d50 : bv 32 := 0x06060663.
Lemma NF_14d50 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14db0 : word) = Some NW_14d50.
Proof. vm_refl. Qed.
Lemma ND_14d50 : decode_any NW_14d50 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d54 : bv 32 := 0x00000693.
Lemma NF_14d54 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14db4 : word) = Some NW_14d54.
Proof. vm_refl. Qed.
Lemma ND_14d54 : decode_any NW_14d54 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d58 : bv 32 := 0xfff00713.
Lemma NF_14d58 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14db8 : word) = Some NW_14d58.
Proof. vm_refl. Qed.
Lemma ND_14d58 : decode_any NW_14d58 = Some (OpImm ALU_ADD 14 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d5c : bv 32 := 0x02051793.
Lemma NF_14d5c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dbc : word) = Some NW_14d5c.
Proof. vm_refl. Qed.
Lemma ND_14d5c : decode_any NW_14d5c = Some (ShiftImm ALU_SLL 15 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d60 : bv 32 := 0x00100813.
Lemma NF_14d60 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dc0 : word) = Some NW_14d60.
Proof. vm_refl. Qed.
Lemma ND_14d60 : decode_any NW_14d60 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d64 : bv 32 := 0x1db718b7.
Lemma NF_14d64 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dc4 : word) = Some NW_14d64.
Proof. vm_refl. Qed.
Lemma ND_14d64 : decode_any NW_14d64 = Some (Lui 17 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d68 : bv 32 := 0x02075513.
Lemma NF_14d68 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dc8 : word) = Some NW_14d68.
Proof. vm_refl. Qed.
Lemma ND_14d68 : decode_any NW_14d68 = Some (ShiftImm ALU_SRL 10 14 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d6c : bv 32 := 0x0207d793.
Lemma NF_14d6c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dcc : word) = Some NW_14d6c.
Proof. vm_refl. Qed.
Lemma ND_14d6c : decode_any NW_14d6c = Some (ShiftImm ALU_SRL 15 15 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d70 : bv 32 := 0x01f81713.
Lemma NF_14d70 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dd0 : word) = Some NW_14d70.
Proof. vm_refl. Qed.
Lemma ND_14d70 : decode_any NW_14d70 = Some (ShiftImm ALU_SLL 14 16 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d74 : bv 32 := 0x00389893.
Lemma NF_14d74 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dd4 : word) = Some NW_14d74.
Proof. vm_refl. Qed.
Lemma ND_14d74 : decode_any NW_14d74 = Some (ShiftImm ALU_SLL 17 17 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d78 : bv 32 := 0x32088813.
Lemma NF_14d78 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dd8 : word) = Some NW_14d78.
Proof. vm_refl. Qed.
Lemma ND_14d78 : decode_any NW_14d78 = Some (OpImm ALU_ADD 16 17 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d7c : bv 32 := 0x01c0006f.
Lemma NF_14d7c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ddc : word) = Some NW_14d7c.
Proof. vm_refl. Qed.
Lemma ND_14d7c : decode_any NW_14d7c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d80 : bv 32 := 0x00175713.
Lemma NF_14d80 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14de0 : word) = Some NW_14d80.
Proof. vm_refl. Qed.
Lemma ND_14d80 : decode_any NW_14d80 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d84 : bv 32 := 0x03f79893.
Lemma NF_14d84 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14de4 : word) = Some NW_14d84.
Proof. vm_refl. Qed.
Lemma ND_14d84 : decode_any NW_14d84 = Some (ShiftImm ALU_SLL 17 15 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d88 : bv 32 := 0x43f8d893.
Lemma NF_14d88 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14de8 : word) = Some NW_14d88.
Proof. vm_refl. Qed.
Lemma ND_14d88 : decode_any NW_14d88 = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d8c : bv 32 := 0x0017d793.
Lemma NF_14d8c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dec : word) = Some NW_14d8c.
Proof. vm_refl. Qed.
Lemma ND_14d8c : decode_any NW_14d8c = Some (ShiftImm ALU_SRL 15 15 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d90 : bv 32 := 0x0108f8b3.
Lemma NF_14d90 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14df0 : word) = Some NW_14d90.
Proof. vm_refl. Qed.
Lemma ND_14d90 : decode_any NW_14d90 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d94 : bv 32 := 0x0117c7b3.
Lemma NF_14d94 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14df4 : word) = Some NW_14d94.
Proof. vm_refl. Qed.
Lemma ND_14d94 : decode_any NW_14d94 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d98 : bv 32 := 0x00c778b3.
Lemma NF_14d98 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14df8 : word) = Some NW_14d98.
Proof. vm_refl. Qed.
Lemma ND_14d98 : decode_any NW_14d98 = Some (Op ALU_AND 17 14 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14d9c : bv 32 := 0xfe0882e3.
Lemma NF_14d9c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14dfc : word) = Some NW_14d9c.
Proof. vm_refl. Qed.
Lemma ND_14d9c : decode_any NW_14d9c = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14da0 : bv 32 := 0xfff70893.
Lemma NF_14da0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e00 : word) = Some NW_14da0.
Proof. vm_refl. Qed.
Lemma ND_14da0 : decode_any NW_14da0 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14da4 : bv 32 := 0x00c8f8b3.
Lemma NF_14da4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e04 : word) = Some NW_14da4.
Proof. vm_refl. Qed.
Lemma ND_14da4 : decode_any NW_14da4 = Some (Op ALU_AND 17 17 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14da8 : bv 32 := 0x00f6c6b3.
Lemma NF_14da8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e08 : word) = Some NW_14da8.
Proof. vm_refl. Qed.
Lemma ND_14da8 : decode_any NW_14da8 = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14dac : bv 32 := 0xfc089ae3.
Lemma NF_14dac : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e0c : word) = Some NW_14dac.
Proof. vm_refl. Qed.
Lemma ND_14dac : decode_any NW_14dac = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14db0 : bv 32 := 0x00a5f533.
Lemma NF_14db0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e10 : word) = Some NW_14db0.
Proof. vm_refl. Qed.
Lemma ND_14db0 : decode_any NW_14db0 = Some (Op ALU_AND 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14db4 : bv 32 := 0x00a6c533.
Lemma NF_14db4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e14 : word) = Some NW_14db4.
Proof. vm_refl. Qed.
Lemma ND_14db4 : decode_any NW_14db4 = Some (Op ALU_XOR 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14db8 : bv 32 := 0x00008067.
Lemma NF_14db8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e18 : word) = Some NW_14db8.
Proof. vm_refl. Qed.
Lemma ND_14db8 : decode_any NW_14db8 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14dbc : bv 32 := 0x00000513.
Lemma NF_14dbc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e1c : word) = Some NW_14dbc.
Proof. vm_refl. Qed.
Lemma ND_14dbc : decode_any NW_14dbc = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14dc0 : bv 32 := 0x00008067.
Lemma NF_14dc0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e20 : word) = Some NW_14dc0.
Proof. vm_refl. Qed.
Lemma ND_14dc0 : decode_any NW_14dc0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dc4 : bv 32 := 0x0e064e63.
Lemma NF_14dc4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e24 : word) = Some NW_14dc4.
Proof. vm_refl. Qed.
Lemma ND_14dc4 : decode_any NW_14dc4 = Some (Branch BC_LT 12 0 252, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dc8 : bv 32 := 0xfff00693.
Lemma NF_14dc8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e28 : word) = Some NW_14dc8.
Proof. vm_refl. Qed.
Lemma ND_14dc8 : decode_any NW_14dc8 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dcc : bv 32 := 0x1db71737.
Lemma NF_14dcc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e2c : word) = Some NW_14dcc.
Proof. vm_refl. Qed.
Lemma ND_14dcc : decode_any NW_14dcc = Some (Lui 14 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dd0 : bv 32 := 0x00100293.
Lemma NF_14dd0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e30 : word) = Some NW_14dd0.
Proof. vm_refl. Qed.
Lemma ND_14dd0 : decode_any NW_14dd0 = Some (OpImm ALU_ADD 5 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dd4 : bv 32 := 0x0206d693.
Lemma NF_14dd4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e34 : word) = Some NW_14dd4.
Proof. vm_refl. Qed.
Lemma ND_14dd4 : decode_any NW_14dd4 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dd8 : bv 32 := 0x00371793.
Lemma NF_14dd8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e38 : word) = Some NW_14dd8.
Proof. vm_refl. Qed.
Lemma ND_14dd8 : decode_any NW_14dd8 = Some (ShiftImm ALU_SLL 15 14 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ddc : bv 32 := 0x01f29713.
Lemma NF_14ddc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e3c : word) = Some NW_14ddc.
Proof. vm_refl. Qed.
Lemma ND_14ddc : decode_any NW_14ddc = Some (ShiftImm ALU_SLL 14 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14de0 : bv 32 := 0x32078793.
Lemma NF_14de0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e40 : word) = Some NW_14de0.
Proof. vm_refl. Qed.
Lemma ND_14de0 : decode_any NW_14de0 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14de4 : bv 32 := 0x00070813.
Lemma NF_14de4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e44 : word) = Some NW_14de4.
Proof. vm_refl. Qed.
Lemma ND_14de4 : decode_any NW_14de4 = Some (OpImm ALU_ADD 16 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14de8 : bv 32 := 0x08060863.
Lemma NF_14de8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e48 : word) = Some NW_14de8.
Proof. vm_refl. Qed.
Lemma ND_14de8 : decode_any NW_14de8 = Some (Branch BC_EQ 12 0 144, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dec : bv 32 := 0x00300893.
Lemma NF_14dec : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e4c : word) = Some NW_14dec.
Proof. vm_refl. Qed.
Lemma ND_14dec : decode_any NW_14dec = Some (OpImm ALU_ADD 17 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14df0 : bv 32 := 0x01f29293.
Lemma NF_14df0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e50 : word) = Some NW_14df0.
Proof. vm_refl. Qed.
Lemma ND_14df0 : decode_any NW_14df0 = Some (ShiftImm ALU_SLL 5 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14df4 : bv 32 := 0xffffd817.
Lemma NF_14df4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e54 : word) = Some NW_14df4.
Proof. vm_refl. Qed.
Lemma ND_14df4 : decode_any NW_14df4 = Some (Auipc 16 1048573, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14df8 : bv 32 := 0xb0080313.
Lemma NF_14df8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e58 : word) = Some NW_14df8.
Proof. vm_refl. Qed.
Lemma ND_14df8 : decode_any NW_14df8 = Some (OpImm ALU_ADD 6 16 2816, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dfc : bv 32 := 0xfff34393.
Lemma NF_14dfc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e5c : word) = Some NW_14dfc.
Proof. vm_refl. Qed.
Lemma ND_14dfc : decode_any NW_14dfc = Some (OpImm ALU_XOR 7 6 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e00 : bv 32 := 0x00028813.
Lemma NF_14e00 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e60 : word) = Some NW_14e00.
Proof. vm_refl. Qed.
Lemma ND_14e00 : decode_any NW_14e00 = Some (OpImm ALU_ADD 16 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e04 : bv 32 := 0x0100006f.
Lemma NF_14e04 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e64 : word) = Some NW_14e04.
Proof. vm_refl. Qed.
Lemma ND_14e04 : decode_any NW_14e04 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e08 : bv 32 := 0x00165613.
Lemma NF_14e08 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e68 : word) = Some NW_14e08.
Proof. vm_refl. Qed.
Lemma ND_14e08 : decode_any NW_14e08 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e0c : bv 32 := 0x00188893.
Lemma NF_14e0c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e6c : word) = Some NW_14e0c.
Proof. vm_refl. Qed.
Lemma ND_14e0c : decode_any NW_14e0c = Some (OpImm ALU_ADD 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e10 : bv 32 := 0x06060263.
Lemma NF_14e10 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e70 : word) = Some NW_14e10.
Proof. vm_refl. Qed.
Lemma ND_14e10 : decode_any NW_14e10 = Some (Branch BC_EQ 12 0 100, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e14 : bv 32 := 0x00167e13.
Lemma NF_14e14 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e74 : word) = Some NW_14e14.
Proof. vm_refl. Qed.
Lemma ND_14e14 : decode_any NW_14e14 = Some (OpImm ALU_AND 28 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e18 : bv 32 := 0xfe0e08e3.
Lemma NF_14e18 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e78 : word) = Some NW_14e18.
Proof. vm_refl. Qed.
Lemma ND_14e18 : decode_any NW_14e18 = Some (Branch BC_EQ 28 0 8176, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e1c : bv 32 := 0x01f8fe13.
Lemma NF_14e1c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e7c : word) = Some NW_14e1c.
Proof. vm_refl. Qed.
Lemma ND_14e1c : decode_any NW_14e1c = Some (OpImm ALU_AND 28 17 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e20 : bv 32 := 0x002e1e13.
Lemma NF_14e20 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e80 : word) = Some NW_14e20.
Proof. vm_refl. Qed.
Lemma ND_14e20 : decode_any NW_14e20 = Some (ShiftImm ALU_SLL 28 28 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e24 : bv 32 := 0x0bc3e263.
Lemma NF_14e24 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e84 : word) = Some NW_14e24.
Proof. vm_refl. Qed.
Lemma ND_14e24 : decode_any NW_14e24 = Some (Branch BC_LTU 7 28 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e28 : bv 32 := 0x01c30e33.
Lemma NF_14e28 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e88 : word) = Some NW_14e28.
Proof. vm_refl. Qed.
Lemma ND_14e28 : decode_any NW_14e28 = Some (Op ALU_ADD 28 6 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e2c : bv 32 := 0x000e6e03.
Lemma NF_14e2c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e8c : word) = Some NW_14e2c.
Proof. vm_refl. Qed.
Lemma ND_14e2c : decode_any NW_14e2c = Some (Load SZ4 false 28 28 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e30 : bv 32 := 0x00080f13.
Lemma NF_14e30 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e90 : word) = Some NW_14e30.
Proof. vm_refl. Qed.
Lemma ND_14e30 : decode_any NW_14e30 = Some (OpImm ALU_ADD 30 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e34 : bv 32 := 0x00028e93.
Lemma NF_14e34 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e94 : word) = Some NW_14e34.
Proof. vm_refl. Qed.
Lemma ND_14e34 : decode_any NW_14e34 = Some (OpImm ALU_ADD 29 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e38 : bv 32 := 0x00000813.
Lemma NF_14e38 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e98 : word) = Some NW_14e38.
Proof. vm_refl. Qed.
Lemma ND_14e38 : decode_any NW_14e38 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e3c : bv 32 := 0x01c0006f.
Lemma NF_14e3c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14e9c : word) = Some NW_14e3c.
Proof. vm_refl. Qed.
Lemma ND_14e3c : decode_any NW_14e3c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e40 : bv 32 := 0x001ede93.
Lemma NF_14e40 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ea0 : word) = Some NW_14e40.
Proof. vm_refl. Qed.
Lemma ND_14e40 : decode_any NW_14e40 = Some (ShiftImm ALU_SRL 29 29 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e44 : bv 32 := 0x03ff1f93.
Lemma NF_14e44 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ea4 : word) = Some NW_14e44.
Proof. vm_refl. Qed.
Lemma ND_14e44 : decode_any NW_14e44 = Some (ShiftImm ALU_SLL 31 30 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e48 : bv 32 := 0x43ffdf93.
Lemma NF_14e48 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ea8 : word) = Some NW_14e48.
Proof. vm_refl. Qed.
Lemma ND_14e48 : decode_any NW_14e48 = Some (ShiftImm ALU_SRA 31 31 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e4c : bv 32 := 0x001f5f13.
Lemma NF_14e4c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14eac : word) = Some NW_14e4c.
Proof. vm_refl. Qed.
Lemma ND_14e4c : decode_any NW_14e4c = Some (ShiftImm ALU_SRL 30 30 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e50 : bv 32 := 0x00ffffb3.
Lemma NF_14e50 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14eb0 : word) = Some NW_14e50.
Proof. vm_refl. Qed.
Lemma ND_14e50 : decode_any NW_14e50 = Some (Op ALU_AND 31 31 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e54 : bv 32 := 0x01ff4f33.
Lemma NF_14e54 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14eb4 : word) = Some NW_14e54.
Proof. vm_refl. Qed.
Lemma ND_14e54 : decode_any NW_14e54 = Some (Op ALU_XOR 30 30 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e58 : bv 32 := 0x01ceffb3.
Lemma NF_14e58 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14eb8 : word) = Some NW_14e58.
Proof. vm_refl. Qed.
Lemma ND_14e58 : decode_any NW_14e58 = Some (Op ALU_AND 31 29 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e5c : bv 32 := 0xfe0f82e3.
Lemma NF_14e5c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ebc : word) = Some NW_14e5c.
Proof. vm_refl. Qed.
Lemma ND_14e5c : decode_any NW_14e5c = Some (Branch BC_EQ 31 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e60 : bv 32 := 0x00de8fb3.
Lemma NF_14e60 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ec0 : word) = Some NW_14e60.
Proof. vm_refl. Qed.
Lemma ND_14e60 : decode_any NW_14e60 = Some (Op ALU_ADD 31 29 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e64 : bv 32 := 0x01cfffb3.
Lemma NF_14e64 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ec4 : word) = Some NW_14e64.
Proof. vm_refl. Qed.
Lemma ND_14e64 : decode_any NW_14e64 = Some (Op ALU_AND 31 31 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e68 : bv 32 := 0x01e84833.
Lemma NF_14e68 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ec8 : word) = Some NW_14e68.
Proof. vm_refl. Qed.
Lemma ND_14e68 : decode_any NW_14e68 = Some (Op ALU_XOR 16 16 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e6c : bv 32 := 0xfc0f9ae3.
Lemma NF_14e6c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ecc : word) = Some NW_14e6c.
Proof. vm_refl. Qed.
Lemma ND_14e6c : decode_any NW_14e6c = Some (Branch BC_NE 31 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e70 : bv 32 := 0xf99ff06f.
Lemma NF_14e70 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ed0 : word) = Some NW_14e70.
Proof. vm_refl. Qed.
Lemma ND_14e70 : decode_any NW_14e70 = Some (Jal 0 2097048, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e74 : bv 32 := 0x04080663.
Lemma NF_14e74 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ed4 : word) = Some NW_14e74.
Proof. vm_refl. Qed.
Lemma ND_14e74 : decode_any NW_14e74 = Some (Branch BC_EQ 16 0 76, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e78 : bv 32 := 0x00000613.
Lemma NF_14e78 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ed8 : word) = Some NW_14e78.
Proof. vm_refl. Qed.
Lemma ND_14e78 : decode_any NW_14e78 = Some (OpImm ALU_ADD 12 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e7c : bv 32 := 0x00d57533.
Lemma NF_14e7c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14edc : word) = Some NW_14e7c.
Proof. vm_refl. Qed.
Lemma ND_14e7c : decode_any NW_14e7c = Some (Op ALU_AND 10 10 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e80 : bv 32 := 0x01c0006f.
Lemma NF_14e80 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ee0 : word) = Some NW_14e80.
Proof. vm_refl. Qed.
Lemma ND_14e80 : decode_any NW_14e80 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e84 : bv 32 := 0x00175713.
Lemma NF_14e84 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ee4 : word) = Some NW_14e84.
Proof. vm_refl. Qed.
Lemma ND_14e84 : decode_any NW_14e84 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e88 : bv 32 := 0x03f51893.
Lemma NF_14e88 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ee8 : word) = Some NW_14e88.
Proof. vm_refl. Qed.
Lemma ND_14e88 : decode_any NW_14e88 = Some (ShiftImm ALU_SLL 17 10 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e8c : bv 32 := 0x43f8d893.
Lemma NF_14e8c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14eec : word) = Some NW_14e8c.
Proof. vm_refl. Qed.
Lemma ND_14e8c : decode_any NW_14e8c = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e90 : bv 32 := 0x00155513.
Lemma NF_14e90 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ef0 : word) = Some NW_14e90.
Proof. vm_refl. Qed.
Lemma ND_14e90 : decode_any NW_14e90 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e94 : bv 32 := 0x00f8f8b3.
Lemma NF_14e94 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ef4 : word) = Some NW_14e94.
Proof. vm_refl. Qed.
Lemma ND_14e94 : decode_any NW_14e94 = Some (Op ALU_AND 17 17 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e98 : bv 32 := 0x01154533.
Lemma NF_14e98 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14ef8 : word) = Some NW_14e98.
Proof. vm_refl. Qed.
Lemma ND_14e98 : decode_any NW_14e98 = Some (Op ALU_XOR 10 10 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14e9c : bv 32 := 0x010778b3.
Lemma NF_14e9c : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14efc : word) = Some NW_14e9c.
Proof. vm_refl. Qed.
Lemma ND_14e9c : decode_any NW_14e9c = Some (Op ALU_AND 17 14 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ea0 : bv 32 := 0xfe0882e3.
Lemma NF_14ea0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f00 : word) = Some NW_14ea0.
Proof. vm_refl. Qed.
Lemma ND_14ea0 : decode_any NW_14ea0 = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ea4 : bv 32 := 0xfff70893.
Lemma NF_14ea4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f04 : word) = Some NW_14ea4.
Proof. vm_refl. Qed.
Lemma ND_14ea4 : decode_any NW_14ea4 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ea8 : bv 32 := 0x0108f8b3.
Lemma NF_14ea8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f08 : word) = Some NW_14ea8.
Proof. vm_refl. Qed.
Lemma ND_14ea8 : decode_any NW_14ea8 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14eac : bv 32 := 0x00a64633.
Lemma NF_14eac : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f0c : word) = Some NW_14eac.
Proof. vm_refl. Qed.
Lemma ND_14eac : decode_any NW_14eac = Some (Op ALU_XOR 12 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14eb0 : bv 32 := 0xfc089ae3.
Lemma NF_14eb0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f10 : word) = Some NW_14eb0.
Proof. vm_refl. Qed.
Lemma ND_14eb0 : decode_any NW_14eb0 = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14eb4 : bv 32 := 0x00d5f533.
Lemma NF_14eb4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f14 : word) = Some NW_14eb4.
Proof. vm_refl. Qed.
Lemma ND_14eb4 : decode_any NW_14eb4 = Some (Op ALU_AND 10 11 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14eb8 : bv 32 := 0x00a64533.
Lemma NF_14eb8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f18 : word) = Some NW_14eb8.
Proof. vm_refl. Qed.
Lemma ND_14eb8 : decode_any NW_14eb8 = Some (Op ALU_XOR 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ebc : bv 32 := 0x00008067.
Lemma NF_14ebc : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f1c : word) = Some NW_14ebc.
Proof. vm_refl. Qed.
Lemma ND_14ebc : decode_any NW_14ebc = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ec0 : bv 32 := 0x00000513.
Lemma NF_14ec0 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f20 : word) = Some NW_14ec0.
Proof. vm_refl. Qed.
Lemma ND_14ec0 : decode_any NW_14ec0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ec4 : bv 32 := 0x00008067.
Lemma NF_14ec4 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f24 : word) = Some NW_14ec4.
Proof. vm_refl. Qed.
Lemma ND_14ec4 : decode_any NW_14ec4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ec8 : bv 32 := 0xc0001073.
Lemma NF_14ec8 : fetch_word Tgt_checksum_fuzzer_ubsan.M.loaded_segments (0x14f28 : word) = Some NW_14ec8.
Proof. vm_refl. Qed.
Lemma ND_14ec8 : decode_any NW_14ec8 = Some (Csr CSR_RW 0 0 3072, 4%Z).
Proof. vm_refl. Qed.
