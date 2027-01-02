(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is reworded. *)
(* Code facts of crc32_combine_gen / crc32_combine_op / crc32_combine at the plain image of zlib 1.4; N-prefixed names,
   so no clash with the facts of S0Fuzz_code.v. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_checksum_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.
Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* crc32_combine_gen *)
Definition NW_14b90 : bv 32 := 0x0a054263.
Lemma NF_14b90 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14bf0 : word) = Some NW_14b90.
Proof. vm_refl. Qed.
Lemma ND_14b90 : decode_any NW_14b90 = Some (Branch BC_LT 10 0 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14b94 : bv 32 := 0x00100593.
Lemma NF_14b94 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14bf4 : word) = Some NW_14b94.
Proof. vm_refl. Qed.
Lemma ND_14b94 : decode_any NW_14b94 = Some (OpImm ALU_ADD 11 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14b98 : bv 32 := 0x0a050263.
Lemma NF_14b98 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14bf8 : word) = Some NW_14b98.
Proof. vm_refl. Qed.
Lemma ND_14b98 : decode_any NW_14b98 = Some (Branch BC_EQ 10 0 164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14b9c : bv 32 := 0x00300613.
Lemma NF_14b9c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14bfc : word) = Some NW_14b9c.
Proof. vm_refl. Qed.
Lemma ND_14b9c : decode_any NW_14b9c = Some (OpImm ALU_ADD 12 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ba0 : bv 32 := 0x01f59693.
Lemma NF_14ba0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c00 : word) = Some NW_14ba0.
Proof. vm_refl. Qed.
Lemma ND_14ba0 : decode_any NW_14ba0 = Some (ShiftImm ALU_SLL 13 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ba4 : bv 32 := 0xffffd597.
Lemma NF_14ba4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c04 : word) = Some NW_14ba4.
Proof. vm_refl. Qed.
Lemma ND_14ba4 : decode_any NW_14ba4 = Some (Auipc 11 1048573, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14ba8 : bv 32 := 0x1db717b7.
Lemma NF_14ba8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c08 : word) = Some NW_14ba8.
Proof. vm_refl. Qed.
Lemma ND_14ba8 : decode_any NW_14ba8 = Some (Lui 15 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bac : bv 32 := 0xd5058713.
Lemma NF_14bac : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c0c : word) = Some NW_14bac.
Proof. vm_refl. Qed.
Lemma ND_14bac : decode_any NW_14bac = Some (OpImm ALU_ADD 14 11 3408, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bb0 : bv 32 := 0x00379793.
Lemma NF_14bb0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c10 : word) = Some NW_14bb0.
Proof. vm_refl. Qed.
Lemma ND_14bb0 : decode_any NW_14bb0 = Some (ShiftImm ALU_SLL 15 15 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bb4 : bv 32 := 0x32078793.
Lemma NF_14bb4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c14 : word) = Some NW_14bb4.
Proof. vm_refl. Qed.
Lemma ND_14bb4 : decode_any NW_14bb4 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bb8 : bv 32 := 0x00068813.
Lemma NF_14bb8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c18 : word) = Some NW_14bb8.
Proof. vm_refl. Qed.
Lemma ND_14bb8 : decode_any NW_14bb8 = Some (OpImm ALU_ADD 16 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bbc : bv 32 := 0x0180006f.
Lemma NF_14bbc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c1c : word) = Some NW_14bbc.
Proof. vm_refl. Qed.
Lemma ND_14bbc : decode_any NW_14bbc = Some (Jal 0 24, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bc0 : bv 32 := 0x00080593.
Lemma NF_14bc0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c20 : word) = Some NW_14bc0.
Proof. vm_refl. Qed.
Lemma ND_14bc0 : decode_any NW_14bc0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bc4 : bv 32 := 0x00155513.
Lemma NF_14bc4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c24 : word) = Some NW_14bc4.
Proof. vm_refl. Qed.
Lemma ND_14bc4 : decode_any NW_14bc4 = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bc8 : bv 32 := 0x00160613.
Lemma NF_14bc8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c28 : word) = Some NW_14bc8.
Proof. vm_refl. Qed.
Lemma ND_14bc8 : decode_any NW_14bc8 = Some (OpImm ALU_ADD 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bcc : bv 32 := 0x00058813.
Lemma NF_14bcc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c2c : word) = Some NW_14bcc.
Proof. vm_refl. Qed.
Lemma ND_14bcc : decode_any NW_14bcc = Some (OpImm ALU_ADD 16 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bd0 : bv 32 := 0x04050e63.
Lemma NF_14bd0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c30 : word) = Some NW_14bd0.
Proof. vm_refl. Qed.
Lemma ND_14bd0 : decode_any NW_14bd0 = Some (Branch BC_EQ 10 0 92, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bd4 : bv 32 := 0x00157593.
Lemma NF_14bd4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c34 : word) = Some NW_14bd4.
Proof. vm_refl. Qed.
Lemma ND_14bd4 : decode_any NW_14bd4 = Some (OpImm ALU_AND 11 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bd8 : bv 32 := 0xfe0584e3.
Lemma NF_14bd8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c38 : word) = Some NW_14bd8.
Proof. vm_refl. Qed.
Lemma ND_14bd8 : decode_any NW_14bd8 = Some (Branch BC_EQ 11 0 8168, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bdc : bv 32 := 0x00000593.
Lemma NF_14bdc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c3c : word) = Some NW_14bdc.
Proof. vm_refl. Qed.
Lemma ND_14bdc : decode_any NW_14bdc = Some (OpImm ALU_ADD 11 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14be0 : bv 32 := 0x01f67893.
Lemma NF_14be0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c40 : word) = Some NW_14be0.
Proof. vm_refl. Qed.
Lemma ND_14be0 : decode_any NW_14be0 = Some (OpImm ALU_AND 17 12 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14be4 : bv 32 := 0x00289893.
Lemma NF_14be4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c44 : word) = Some NW_14be4.
Proof. vm_refl. Qed.
Lemma ND_14be4 : decode_any NW_14be4 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14be8 : bv 32 := 0x011708b3.
Lemma NF_14be8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c48 : word) = Some NW_14be8.
Proof. vm_refl. Qed.
Lemma ND_14be8 : decode_any NW_14be8 = Some (Op ALU_ADD 17 14 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bec : bv 32 := 0x0008e883.
Lemma NF_14bec : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c4c : word) = Some NW_14bec.
Proof. vm_refl. Qed.
Lemma ND_14bec : decode_any NW_14bec = Some (Load SZ4 false 17 17 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bf0 : bv 32 := 0x00068293.
Lemma NF_14bf0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c50 : word) = Some NW_14bf0.
Proof. vm_refl. Qed.
Lemma ND_14bf0 : decode_any NW_14bf0 = Some (OpImm ALU_ADD 5 13 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bf4 : bv 32 := 0x01c0006f.
Lemma NF_14bf4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c54 : word) = Some NW_14bf4.
Proof. vm_refl. Qed.
Lemma ND_14bf4 : decode_any NW_14bf4 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bf8 : bv 32 := 0x0012d293.
Lemma NF_14bf8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c58 : word) = Some NW_14bf8.
Proof. vm_refl. Qed.
Lemma ND_14bf8 : decode_any NW_14bf8 = Some (ShiftImm ALU_SRL 5 5 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14bfc : bv 32 := 0x03f81313.
Lemma NF_14bfc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c5c : word) = Some NW_14bfc.
Proof. vm_refl. Qed.
Lemma ND_14bfc : decode_any NW_14bfc = Some (ShiftImm ALU_SLL 6 16 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c00 : bv 32 := 0x43f35313.
Lemma NF_14c00 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c60 : word) = Some NW_14c00.
Proof. vm_refl. Qed.
Lemma ND_14c00 : decode_any NW_14c00 = Some (ShiftImm ALU_SRA 6 6 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c04 : bv 32 := 0x00185813.
Lemma NF_14c04 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c64 : word) = Some NW_14c04.
Proof. vm_refl. Qed.
Lemma ND_14c04 : decode_any NW_14c04 = Some (ShiftImm ALU_SRL 16 16 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c08 : bv 32 := 0x00f37333.
Lemma NF_14c08 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c68 : word) = Some NW_14c08.
Proof. vm_refl. Qed.
Lemma ND_14c08 : decode_any NW_14c08 = Some (Op ALU_AND 6 6 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c0c : bv 32 := 0x00684833.
Lemma NF_14c0c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c6c : word) = Some NW_14c0c.
Proof. vm_refl. Qed.
Lemma ND_14c0c : decode_any NW_14c0c = Some (Op ALU_XOR 16 16 6, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c10 : bv 32 := 0x0112f333.
Lemma NF_14c10 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c70 : word) = Some NW_14c10.
Proof. vm_refl. Qed.
Lemma ND_14c10 : decode_any NW_14c10 = Some (Op ALU_AND 6 5 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c14 : bv 32 := 0xfe0302e3.
Lemma NF_14c14 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c74 : word) = Some NW_14c14.
Proof. vm_refl. Qed.
Lemma ND_14c14 : decode_any NW_14c14 = Some (Branch BC_EQ 6 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c18 : bv 32 := 0xfff28313.
Lemma NF_14c18 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c78 : word) = Some NW_14c18.
Proof. vm_refl. Qed.
Lemma ND_14c18 : decode_any NW_14c18 = Some (OpImm ALU_ADD 6 5 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c1c : bv 32 := 0x01137333.
Lemma NF_14c1c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c7c : word) = Some NW_14c1c.
Proof. vm_refl. Qed.
Lemma ND_14c1c : decode_any NW_14c1c = Some (Op ALU_AND 6 6 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c20 : bv 32 := 0x0105c5b3.
Lemma NF_14c20 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c80 : word) = Some NW_14c20.
Proof. vm_refl. Qed.
Lemma ND_14c20 : decode_any NW_14c20 = Some (Op ALU_XOR 11 11 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c24 : bv 32 := 0xfc031ae3.
Lemma NF_14c24 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c84 : word) = Some NW_14c24.
Proof. vm_refl. Qed.
Lemma ND_14c24 : decode_any NW_14c24 = Some (Branch BC_NE 6 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c28 : bv 32 := 0xf9dff06f.
Lemma NF_14c28 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c88 : word) = Some NW_14c28.
Proof. vm_refl. Qed.
Lemma ND_14c28 : decode_any NW_14c28 = Some (Jal 0 2097052, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c2c : bv 32 := 0x00058513.
Lemma NF_14c2c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c8c : word) = Some NW_14c2c.
Proof. vm_refl. Qed.
Lemma ND_14c2c : decode_any NW_14c2c = Some (OpImm ALU_ADD 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c30 : bv 32 := 0x00008067.
Lemma NF_14c30 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c90 : word) = Some NW_14c30.
Proof. vm_refl. Qed.
Lemma ND_14c30 : decode_any NW_14c30 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c34 : bv 32 := 0x00000513.
Lemma NF_14c34 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c94 : word) = Some NW_14c34.
Proof. vm_refl. Qed.
Lemma ND_14c34 : decode_any NW_14c34 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c38 : bv 32 := 0x00008067.
Lemma NF_14c38 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c98 : word) = Some NW_14c38.
Proof. vm_refl. Qed.
Lemma ND_14c38 : decode_any NW_14c38 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c3c : bv 32 := 0x01f59513.
Lemma NF_14c3c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14c9c : word) = Some NW_14c3c.
Proof. vm_refl. Qed.
Lemma ND_14c3c : decode_any NW_14c3c = Some (ShiftImm ALU_SLL 10 11 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_gen *)
Definition NW_14c40 : bv 32 := 0x00008067.
Lemma NF_14c40 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ca0 : word) = Some NW_14c40.
Proof. vm_refl. Qed.
Lemma ND_14c40 : decode_any NW_14c40 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c44 : bv 32 := 0x06060663.
Lemma NF_14c44 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ca4 : word) = Some NW_14c44.
Proof. vm_refl. Qed.
Lemma ND_14c44 : decode_any NW_14c44 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c48 : bv 32 := 0x00000693.
Lemma NF_14c48 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ca8 : word) = Some NW_14c48.
Proof. vm_refl. Qed.
Lemma ND_14c48 : decode_any NW_14c48 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c4c : bv 32 := 0xfff00713.
Lemma NF_14c4c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cac : word) = Some NW_14c4c.
Proof. vm_refl. Qed.
Lemma ND_14c4c : decode_any NW_14c4c = Some (OpImm ALU_ADD 14 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c50 : bv 32 := 0x02051793.
Lemma NF_14c50 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cb0 : word) = Some NW_14c50.
Proof. vm_refl. Qed.
Lemma ND_14c50 : decode_any NW_14c50 = Some (ShiftImm ALU_SLL 15 10 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c54 : bv 32 := 0x00100813.
Lemma NF_14c54 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cb4 : word) = Some NW_14c54.
Proof. vm_refl. Qed.
Lemma ND_14c54 : decode_any NW_14c54 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c58 : bv 32 := 0x1db718b7.
Lemma NF_14c58 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cb8 : word) = Some NW_14c58.
Proof. vm_refl. Qed.
Lemma ND_14c58 : decode_any NW_14c58 = Some (Lui 17 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c5c : bv 32 := 0x02075513.
Lemma NF_14c5c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cbc : word) = Some NW_14c5c.
Proof. vm_refl. Qed.
Lemma ND_14c5c : decode_any NW_14c5c = Some (ShiftImm ALU_SRL 10 14 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c60 : bv 32 := 0x0207d793.
Lemma NF_14c60 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cc0 : word) = Some NW_14c60.
Proof. vm_refl. Qed.
Lemma ND_14c60 : decode_any NW_14c60 = Some (ShiftImm ALU_SRL 15 15 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c64 : bv 32 := 0x01f81713.
Lemma NF_14c64 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cc4 : word) = Some NW_14c64.
Proof. vm_refl. Qed.
Lemma ND_14c64 : decode_any NW_14c64 = Some (ShiftImm ALU_SLL 14 16 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c68 : bv 32 := 0x00389893.
Lemma NF_14c68 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cc8 : word) = Some NW_14c68.
Proof. vm_refl. Qed.
Lemma ND_14c68 : decode_any NW_14c68 = Some (ShiftImm ALU_SLL 17 17 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c6c : bv 32 := 0x32088813.
Lemma NF_14c6c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ccc : word) = Some NW_14c6c.
Proof. vm_refl. Qed.
Lemma ND_14c6c : decode_any NW_14c6c = Some (OpImm ALU_ADD 16 17 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c70 : bv 32 := 0x01c0006f.
Lemma NF_14c70 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cd0 : word) = Some NW_14c70.
Proof. vm_refl. Qed.
Lemma ND_14c70 : decode_any NW_14c70 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c74 : bv 32 := 0x00175713.
Lemma NF_14c74 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cd4 : word) = Some NW_14c74.
Proof. vm_refl. Qed.
Lemma ND_14c74 : decode_any NW_14c74 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c78 : bv 32 := 0x03f79893.
Lemma NF_14c78 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cd8 : word) = Some NW_14c78.
Proof. vm_refl. Qed.
Lemma ND_14c78 : decode_any NW_14c78 = Some (ShiftImm ALU_SLL 17 15 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c7c : bv 32 := 0x43f8d893.
Lemma NF_14c7c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cdc : word) = Some NW_14c7c.
Proof. vm_refl. Qed.
Lemma ND_14c7c : decode_any NW_14c7c = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c80 : bv 32 := 0x0017d793.
Lemma NF_14c80 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ce0 : word) = Some NW_14c80.
Proof. vm_refl. Qed.
Lemma ND_14c80 : decode_any NW_14c80 = Some (ShiftImm ALU_SRL 15 15 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c84 : bv 32 := 0x0108f8b3.
Lemma NF_14c84 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ce4 : word) = Some NW_14c84.
Proof. vm_refl. Qed.
Lemma ND_14c84 : decode_any NW_14c84 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c88 : bv 32 := 0x0117c7b3.
Lemma NF_14c88 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ce8 : word) = Some NW_14c88.
Proof. vm_refl. Qed.
Lemma ND_14c88 : decode_any NW_14c88 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c8c : bv 32 := 0x00c778b3.
Lemma NF_14c8c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cec : word) = Some NW_14c8c.
Proof. vm_refl. Qed.
Lemma ND_14c8c : decode_any NW_14c8c = Some (Op ALU_AND 17 14 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c90 : bv 32 := 0xfe0882e3.
Lemma NF_14c90 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cf0 : word) = Some NW_14c90.
Proof. vm_refl. Qed.
Lemma ND_14c90 : decode_any NW_14c90 = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c94 : bv 32 := 0xfff70893.
Lemma NF_14c94 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cf4 : word) = Some NW_14c94.
Proof. vm_refl. Qed.
Lemma ND_14c94 : decode_any NW_14c94 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c98 : bv 32 := 0x00c8f8b3.
Lemma NF_14c98 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cf8 : word) = Some NW_14c98.
Proof. vm_refl. Qed.
Lemma ND_14c98 : decode_any NW_14c98 = Some (Op ALU_AND 17 17 12, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14c9c : bv 32 := 0x00f6c6b3.
Lemma NF_14c9c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14cfc : word) = Some NW_14c9c.
Proof. vm_refl. Qed.
Lemma ND_14c9c : decode_any NW_14c9c = Some (Op ALU_XOR 13 13 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14ca0 : bv 32 := 0xfc089ae3.
Lemma NF_14ca0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d00 : word) = Some NW_14ca0.
Proof. vm_refl. Qed.
Lemma ND_14ca0 : decode_any NW_14ca0 = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14ca4 : bv 32 := 0x00a5f533.
Lemma NF_14ca4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d04 : word) = Some NW_14ca4.
Proof. vm_refl. Qed.
Lemma ND_14ca4 : decode_any NW_14ca4 = Some (Op ALU_AND 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14ca8 : bv 32 := 0x00a6c533.
Lemma NF_14ca8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d08 : word) = Some NW_14ca8.
Proof. vm_refl. Qed.
Lemma ND_14ca8 : decode_any NW_14ca8 = Some (Op ALU_XOR 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14cac : bv 32 := 0x00008067.
Lemma NF_14cac : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d0c : word) = Some NW_14cac.
Proof. vm_refl. Qed.
Lemma ND_14cac : decode_any NW_14cac = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14cb0 : bv 32 := 0x00000513.
Lemma NF_14cb0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d10 : word) = Some NW_14cb0.
Proof. vm_refl. Qed.
Lemma ND_14cb0 : decode_any NW_14cb0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine_op *)
Definition NW_14cb4 : bv 32 := 0x00008067.
Lemma NF_14cb4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d14 : word) = Some NW_14cb4.
Proof. vm_refl. Qed.
Lemma ND_14cb4 : decode_any NW_14cb4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cb8 : bv 32 := 0x0e064a63.
Lemma NF_14cb8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d18 : word) = Some NW_14cb8.
Proof. vm_refl. Qed.
Lemma ND_14cb8 : decode_any NW_14cb8 = Some (Branch BC_LT 12 0 244, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cbc : bv 32 := 0xfff00693.
Lemma NF_14cbc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d1c : word) = Some NW_14cbc.
Proof. vm_refl. Qed.
Lemma ND_14cbc : decode_any NW_14cbc = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cc0 : bv 32 := 0x1db71737.
Lemma NF_14cc0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d20 : word) = Some NW_14cc0.
Proof. vm_refl. Qed.
Lemma ND_14cc0 : decode_any NW_14cc0 = Some (Lui 14 121713, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cc4 : bv 32 := 0x00100293.
Lemma NF_14cc4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d24 : word) = Some NW_14cc4.
Proof. vm_refl. Qed.
Lemma ND_14cc4 : decode_any NW_14cc4 = Some (OpImm ALU_ADD 5 0 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cc8 : bv 32 := 0x0206d693.
Lemma NF_14cc8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d28 : word) = Some NW_14cc8.
Proof. vm_refl. Qed.
Lemma ND_14cc8 : decode_any NW_14cc8 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ccc : bv 32 := 0x00371793.
Lemma NF_14ccc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d2c : word) = Some NW_14ccc.
Proof. vm_refl. Qed.
Lemma ND_14ccc : decode_any NW_14ccc = Some (ShiftImm ALU_SLL 15 14 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cd0 : bv 32 := 0x01f29713.
Lemma NF_14cd0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d30 : word) = Some NW_14cd0.
Proof. vm_refl. Qed.
Lemma ND_14cd0 : decode_any NW_14cd0 = Some (ShiftImm ALU_SLL 14 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cd4 : bv 32 := 0x32078793.
Lemma NF_14cd4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d34 : word) = Some NW_14cd4.
Proof. vm_refl. Qed.
Lemma ND_14cd4 : decode_any NW_14cd4 = Some (OpImm ALU_ADD 15 15 800, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cd8 : bv 32 := 0x00070813.
Lemma NF_14cd8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d38 : word) = Some NW_14cd8.
Proof. vm_refl. Qed.
Lemma ND_14cd8 : decode_any NW_14cd8 = Some (OpImm ALU_ADD 16 14 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cdc : bv 32 := 0x08060463.
Lemma NF_14cdc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d3c : word) = Some NW_14cdc.
Proof. vm_refl. Qed.
Lemma ND_14cdc : decode_any NW_14cdc = Some (Branch BC_EQ 12 0 136, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ce0 : bv 32 := 0x00300893.
Lemma NF_14ce0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d40 : word) = Some NW_14ce0.
Proof. vm_refl. Qed.
Lemma ND_14ce0 : decode_any NW_14ce0 = Some (OpImm ALU_ADD 17 0 3, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ce4 : bv 32 := 0x01f29293.
Lemma NF_14ce4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d44 : word) = Some NW_14ce4.
Proof. vm_refl. Qed.
Lemma ND_14ce4 : decode_any NW_14ce4 = Some (ShiftImm ALU_SLL 5 5 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14ce8 : bv 32 := 0xffffd817.
Lemma NF_14ce8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d48 : word) = Some NW_14ce8.
Proof. vm_refl. Qed.
Lemma ND_14ce8 : decode_any NW_14ce8 = Some (Auipc 16 1048573, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cec : bv 32 := 0xc0c80313.
Lemma NF_14cec : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d4c : word) = Some NW_14cec.
Proof. vm_refl. Qed.
Lemma ND_14cec : decode_any NW_14cec = Some (OpImm ALU_ADD 6 16 3084, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cf0 : bv 32 := 0x00028813.
Lemma NF_14cf0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d50 : word) = Some NW_14cf0.
Proof. vm_refl. Qed.
Lemma ND_14cf0 : decode_any NW_14cf0 = Some (OpImm ALU_ADD 16 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cf4 : bv 32 := 0x0100006f.
Lemma NF_14cf4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d54 : word) = Some NW_14cf4.
Proof. vm_refl. Qed.
Lemma ND_14cf4 : decode_any NW_14cf4 = Some (Jal 0 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cf8 : bv 32 := 0x00165613.
Lemma NF_14cf8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d58 : word) = Some NW_14cf8.
Proof. vm_refl. Qed.
Lemma ND_14cf8 : decode_any NW_14cf8 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14cfc : bv 32 := 0x00188893.
Lemma NF_14cfc : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d5c : word) = Some NW_14cfc.
Proof. vm_refl. Qed.
Lemma ND_14cfc : decode_any NW_14cfc = Some (OpImm ALU_ADD 17 17 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d00 : bv 32 := 0x06060063.
Lemma NF_14d00 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d60 : word) = Some NW_14d00.
Proof. vm_refl. Qed.
Lemma ND_14d00 : decode_any NW_14d00 = Some (Branch BC_EQ 12 0 96, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d04 : bv 32 := 0x00167393.
Lemma NF_14d04 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d64 : word) = Some NW_14d04.
Proof. vm_refl. Qed.
Lemma ND_14d04 : decode_any NW_14d04 = Some (OpImm ALU_AND 7 12 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d08 : bv 32 := 0xfe0388e3.
Lemma NF_14d08 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d68 : word) = Some NW_14d08.
Proof. vm_refl. Qed.
Lemma ND_14d08 : decode_any NW_14d08 = Some (Branch BC_EQ 7 0 8176, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d0c : bv 32 := 0x01f8f393.
Lemma NF_14d0c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d6c : word) = Some NW_14d0c.
Proof. vm_refl. Qed.
Lemma ND_14d0c : decode_any NW_14d0c = Some (OpImm ALU_AND 7 17 31, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d10 : bv 32 := 0x00239393.
Lemma NF_14d10 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d70 : word) = Some NW_14d10.
Proof. vm_refl. Qed.
Lemma ND_14d10 : decode_any NW_14d10 = Some (ShiftImm ALU_SLL 7 7 2, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d14 : bv 32 := 0x007303b3.
Lemma NF_14d14 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d74 : word) = Some NW_14d14.
Proof. vm_refl. Qed.
Lemma ND_14d14 : decode_any NW_14d14 = Some (Op ALU_ADD 7 6 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d18 : bv 32 := 0x0003e383.
Lemma NF_14d18 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d78 : word) = Some NW_14d18.
Proof. vm_refl. Qed.
Lemma ND_14d18 : decode_any NW_14d18 = Some (Load SZ4 false 7 7 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d1c : bv 32 := 0x00080e93.
Lemma NF_14d1c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d7c : word) = Some NW_14d1c.
Proof. vm_refl. Qed.
Lemma ND_14d1c : decode_any NW_14d1c = Some (OpImm ALU_ADD 29 16 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d20 : bv 32 := 0x00028e13.
Lemma NF_14d20 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d80 : word) = Some NW_14d20.
Proof. vm_refl. Qed.
Lemma ND_14d20 : decode_any NW_14d20 = Some (OpImm ALU_ADD 28 5 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d24 : bv 32 := 0x00000813.
Lemma NF_14d24 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d84 : word) = Some NW_14d24.
Proof. vm_refl. Qed.
Lemma ND_14d24 : decode_any NW_14d24 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d28 : bv 32 := 0x01c0006f.
Lemma NF_14d28 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d88 : word) = Some NW_14d28.
Proof. vm_refl. Qed.
Lemma ND_14d28 : decode_any NW_14d28 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d2c : bv 32 := 0x001e5e13.
Lemma NF_14d2c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d8c : word) = Some NW_14d2c.
Proof. vm_refl. Qed.
Lemma ND_14d2c : decode_any NW_14d2c = Some (ShiftImm ALU_SRL 28 28 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d30 : bv 32 := 0x03fe9f13.
Lemma NF_14d30 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d90 : word) = Some NW_14d30.
Proof. vm_refl. Qed.
Lemma ND_14d30 : decode_any NW_14d30 = Some (ShiftImm ALU_SLL 30 29 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d34 : bv 32 := 0x43ff5f13.
Lemma NF_14d34 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d94 : word) = Some NW_14d34.
Proof. vm_refl. Qed.
Lemma ND_14d34 : decode_any NW_14d34 = Some (ShiftImm ALU_SRA 30 30 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d38 : bv 32 := 0x001ede93.
Lemma NF_14d38 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d98 : word) = Some NW_14d38.
Proof. vm_refl. Qed.
Lemma ND_14d38 : decode_any NW_14d38 = Some (ShiftImm ALU_SRL 29 29 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d3c : bv 32 := 0x00ff7f33.
Lemma NF_14d3c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14d9c : word) = Some NW_14d3c.
Proof. vm_refl. Qed.
Lemma ND_14d3c : decode_any NW_14d3c = Some (Op ALU_AND 30 30 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d40 : bv 32 := 0x01eeceb3.
Lemma NF_14d40 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14da0 : word) = Some NW_14d40.
Proof. vm_refl. Qed.
Lemma ND_14d40 : decode_any NW_14d40 = Some (Op ALU_XOR 29 29 30, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d44 : bv 32 := 0x007e7f33.
Lemma NF_14d44 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14da4 : word) = Some NW_14d44.
Proof. vm_refl. Qed.
Lemma ND_14d44 : decode_any NW_14d44 = Some (Op ALU_AND 30 28 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d48 : bv 32 := 0xfe0f02e3.
Lemma NF_14d48 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14da8 : word) = Some NW_14d48.
Proof. vm_refl. Qed.
Lemma ND_14d48 : decode_any NW_14d48 = Some (Branch BC_EQ 30 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d4c : bv 32 := 0x00de0f33.
Lemma NF_14d4c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dac : word) = Some NW_14d4c.
Proof. vm_refl. Qed.
Lemma ND_14d4c : decode_any NW_14d4c = Some (Op ALU_ADD 30 28 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d50 : bv 32 := 0x007f7f33.
Lemma NF_14d50 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14db0 : word) = Some NW_14d50.
Proof. vm_refl. Qed.
Lemma ND_14d50 : decode_any NW_14d50 = Some (Op ALU_AND 30 30 7, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d54 : bv 32 := 0x01d84833.
Lemma NF_14d54 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14db4 : word) = Some NW_14d54.
Proof. vm_refl. Qed.
Lemma ND_14d54 : decode_any NW_14d54 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d58 : bv 32 := 0xfc0f1ae3.
Lemma NF_14d58 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14db8 : word) = Some NW_14d58.
Proof. vm_refl. Qed.
Lemma ND_14d58 : decode_any NW_14d58 = Some (Branch BC_NE 30 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d5c : bv 32 := 0xf9dff06f.
Lemma NF_14d5c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dbc : word) = Some NW_14d5c.
Proof. vm_refl. Qed.
Lemma ND_14d5c : decode_any NW_14d5c = Some (Jal 0 2097052, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d60 : bv 32 := 0x04080663.
Lemma NF_14d60 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dc0 : word) = Some NW_14d60.
Proof. vm_refl. Qed.
Lemma ND_14d60 : decode_any NW_14d60 = Some (Branch BC_EQ 16 0 76, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d64 : bv 32 := 0x00000613.
Lemma NF_14d64 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dc4 : word) = Some NW_14d64.
Proof. vm_refl. Qed.
Lemma ND_14d64 : decode_any NW_14d64 = Some (OpImm ALU_ADD 12 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d68 : bv 32 := 0x00d57533.
Lemma NF_14d68 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dc8 : word) = Some NW_14d68.
Proof. vm_refl. Qed.
Lemma ND_14d68 : decode_any NW_14d68 = Some (Op ALU_AND 10 10 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d6c : bv 32 := 0x01c0006f.
Lemma NF_14d6c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dcc : word) = Some NW_14d6c.
Proof. vm_refl. Qed.
Lemma ND_14d6c : decode_any NW_14d6c = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d70 : bv 32 := 0x00175713.
Lemma NF_14d70 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dd0 : word) = Some NW_14d70.
Proof. vm_refl. Qed.
Lemma ND_14d70 : decode_any NW_14d70 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d74 : bv 32 := 0x03f51893.
Lemma NF_14d74 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dd4 : word) = Some NW_14d74.
Proof. vm_refl. Qed.
Lemma ND_14d74 : decode_any NW_14d74 = Some (ShiftImm ALU_SLL 17 10 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d78 : bv 32 := 0x43f8d893.
Lemma NF_14d78 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dd8 : word) = Some NW_14d78.
Proof. vm_refl. Qed.
Lemma ND_14d78 : decode_any NW_14d78 = Some (ShiftImm ALU_SRA 17 17 63, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d7c : bv 32 := 0x00155513.
Lemma NF_14d7c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14ddc : word) = Some NW_14d7c.
Proof. vm_refl. Qed.
Lemma ND_14d7c : decode_any NW_14d7c = Some (ShiftImm ALU_SRL 10 10 1, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d80 : bv 32 := 0x00f8f8b3.
Lemma NF_14d80 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14de0 : word) = Some NW_14d80.
Proof. vm_refl. Qed.
Lemma ND_14d80 : decode_any NW_14d80 = Some (Op ALU_AND 17 17 15, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d84 : bv 32 := 0x01154533.
Lemma NF_14d84 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14de4 : word) = Some NW_14d84.
Proof. vm_refl. Qed.
Lemma ND_14d84 : decode_any NW_14d84 = Some (Op ALU_XOR 10 10 17, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d88 : bv 32 := 0x010778b3.
Lemma NF_14d88 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14de8 : word) = Some NW_14d88.
Proof. vm_refl. Qed.
Lemma ND_14d88 : decode_any NW_14d88 = Some (Op ALU_AND 17 14 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d8c : bv 32 := 0xfe0882e3.
Lemma NF_14d8c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dec : word) = Some NW_14d8c.
Proof. vm_refl. Qed.
Lemma ND_14d8c : decode_any NW_14d8c = Some (Branch BC_EQ 17 0 8164, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d90 : bv 32 := 0xfff70893.
Lemma NF_14d90 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14df0 : word) = Some NW_14d90.
Proof. vm_refl. Qed.
Lemma ND_14d90 : decode_any NW_14d90 = Some (OpImm ALU_ADD 17 14 4095, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d94 : bv 32 := 0x0108f8b3.
Lemma NF_14d94 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14df4 : word) = Some NW_14d94.
Proof. vm_refl. Qed.
Lemma ND_14d94 : decode_any NW_14d94 = Some (Op ALU_AND 17 17 16, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d98 : bv 32 := 0x00a64633.
Lemma NF_14d98 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14df8 : word) = Some NW_14d98.
Proof. vm_refl. Qed.
Lemma ND_14d98 : decode_any NW_14d98 = Some (Op ALU_XOR 12 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14d9c : bv 32 := 0xfc089ae3.
Lemma NF_14d9c : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14dfc : word) = Some NW_14d9c.
Proof. vm_refl. Qed.
Lemma ND_14d9c : decode_any NW_14d9c = Some (Branch BC_NE 17 0 8148, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14da0 : bv 32 := 0x00d5f533.
Lemma NF_14da0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14e00 : word) = Some NW_14da0.
Proof. vm_refl. Qed.
Lemma ND_14da0 : decode_any NW_14da0 = Some (Op ALU_AND 10 11 13, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14da4 : bv 32 := 0x00a64533.
Lemma NF_14da4 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14e04 : word) = Some NW_14da4.
Proof. vm_refl. Qed.
Lemma ND_14da4 : decode_any NW_14da4 = Some (Op ALU_XOR 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14da8 : bv 32 := 0x00008067.
Lemma NF_14da8 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14e08 : word) = Some NW_14da8.
Proof. vm_refl. Qed.
Lemma ND_14da8 : decode_any NW_14da8 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14dac : bv 32 := 0x00000513.
Lemma NF_14dac : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14e0c : word) = Some NW_14dac.
Proof. vm_refl. Qed.
Lemma ND_14dac : decode_any NW_14dac = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

(* crc32_combine *)
Definition NW_14db0 : bv 32 := 0x00008067.
Lemma NF_14db0 : fetch_word Src_zlib_checksum_fuzzer_repro.M.loaded_segments (0x14e10 : word) = Some NW_14db0.
Proof. vm_refl. Qed.
Lemma ND_14db0 : decode_any NW_14db0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.
