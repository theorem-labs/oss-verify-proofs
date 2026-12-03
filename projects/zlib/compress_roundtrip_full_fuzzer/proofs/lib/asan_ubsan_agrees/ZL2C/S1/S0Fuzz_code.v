(*                    crc32 chain onto the 1.4 round-trip image (                     code +0xec, two addi words re-read) of live ZL2C/S1/S0Fuzz_code.v md5                                  *)
(*              crc32 port (                    ) of live GzW/S1/S0Fuzz_code.v md5                                  onto rt292 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.World Require Import SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

(* [comment removed for export] *)
Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* [comment removed for export] *)
Definition W_1b2c4 : bv 32 := 0x2a058463.
Lemma F_1b2c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b39c : word) = Some W_1b2c4.
Proof. vm_refl. Qed.
Lemma D_1b2c4 : decode_any W_1b2c4 = Some (Branch BC_EQ 11 0 680, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2c8 : bv 32 := 0xfb010113.
Lemma F_1b2c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3a0 : word) = Some W_1b2c8.
Proof. vm_refl. Qed.
Lemma D_1b2c8 : decode_any W_1b2c8 = Some (OpImm ALU_ADD 2 2 4016, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2cc : bv 32 := 0x04813423.
Lemma F_1b2cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3a4 : word) = Some W_1b2cc.
Proof. vm_refl. Qed.
Lemma D_1b2cc : decode_any W_1b2cc = Some (Store SZ8 2 8 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2d0 : bv 32 := 0x04913023.
Lemma F_1b2d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3a8 : word) = Some W_1b2d0.
Proof. vm_refl. Qed.
Lemma D_1b2d0 : decode_any W_1b2d0 = Some (Store SZ8 2 9 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2d4 : bv 32 := 0x03213c23.
Lemma F_1b2d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3ac : word) = Some W_1b2d4.
Proof. vm_refl. Qed.
Lemma D_1b2d4 : decode_any W_1b2d4 = Some (Store SZ8 2 18 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2d8 : bv 32 := 0x03313823.
Lemma F_1b2d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3b0 : word) = Some W_1b2d8.
Proof. vm_refl. Qed.
Lemma D_1b2d8 : decode_any W_1b2d8 = Some (Store SZ8 2 19 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2dc : bv 32 := 0x03413423.
Lemma F_1b2dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3b4 : word) = Some W_1b2dc.
Proof. vm_refl. Qed.
Lemma D_1b2dc : decode_any W_1b2dc = Some (Store SZ8 2 20 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2e0 : bv 32 := 0x03513023.
Lemma F_1b2e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3b8 : word) = Some W_1b2e0.
Proof. vm_refl. Qed.
Lemma D_1b2e0 : decode_any W_1b2e0 = Some (Store SZ8 2 21 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2e4 : bv 32 := 0x01613c23.
Lemma F_1b2e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3bc : word) = Some W_1b2e4.
Proof. vm_refl. Qed.
Lemma D_1b2e4 : decode_any W_1b2e4 = Some (Store SZ8 2 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2e8 : bv 32 := 0x01713823.
Lemma F_1b2e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3c0 : word) = Some W_1b2e8.
Proof. vm_refl. Qed.
Lemma D_1b2e8 : decode_any W_1b2e8 = Some (Store SZ8 2 23 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2ec : bv 32 := 0x01813423.
Lemma F_1b2ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3c4 : word) = Some W_1b2ec.
Proof. vm_refl. Qed.
Lemma D_1b2ec : decode_any W_1b2ec = Some (Store SZ8 2 24 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2f0 : bv 32 := 0xfff54513.
Lemma F_1b2f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3c8 : word) = Some W_1b2f0.
Proof. vm_refl. Qed.
Lemma D_1b2f0 : decode_any W_1b2f0 = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2f4 : bv 32 := 0x01700693.
Lemma F_1b2f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3cc : word) = Some W_1b2f4.
Proof. vm_refl. Qed.
Lemma D_1b2f4 : decode_any W_1b2f4 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2f8 : bv 32 := 0xffff5797.
Lemma F_1b2f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3d0 : word) = Some W_1b2f8.
Proof. vm_refl. Qed.
Lemma D_1b2f8 : decode_any W_1b2f8 = Some (Auipc 15 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b2fc : bv 32 := 0x02051513.
Lemma F_1b2fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3d4 : word) = Some W_1b2fc.
Proof. vm_refl. Qed.
Lemma D_1b2fc : decode_any W_1b2fc = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b300 : bv 32 := 0x02055713.
Lemma F_1b300 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3d8 : word) = Some W_1b300.
Proof. vm_refl. Qed.
Lemma D_1b300 : decode_any W_1b300 = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b304 : bv 32 := 0x2b878513.
Lemma F_1b304 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3dc : word) = Some W_1b304.
Proof. vm_refl. Qed.
Lemma D_1b304 : decode_any W_1b304 = Some (OpImm ALU_ADD 10 15 696, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b308 : bv 32 := 0x48d66e63.
Lemma F_1b308 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3e0 : word) = Some W_1b308.
Proof. vm_refl. Qed.
Lemma D_1b308 : decode_any W_1b308 = Some (Branch BC_LTU 12 13 1180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b30c : bv 32 := 0x0035f693.
Lemma F_1b30c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3e4 : word) = Some W_1b30c.
Proof. vm_refl. Qed.
Lemma D_1b30c : decode_any W_1b30c = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b310 : bv 32 := 0x04068463.
Lemma F_1b310 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3e8 : word) = Some W_1b310.
Proof. vm_refl. Qed.
Lemma D_1b310 : decode_any W_1b310 = Some (Branch BC_EQ 13 0 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b314 : bv 32 := 0x00158693.
Lemma F_1b314 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3ec : word) = Some W_1b314.
Proof. vm_refl. Qed.
Lemma D_1b314 : decode_any W_1b314 = Some (OpImm ALU_ADD 13 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b318 : bv 32 := 0x00100793.
Lemma F_1b318 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3f0 : word) = Some W_1b318.
Proof. vm_refl. Qed.
Lemma D_1b318 : decode_any W_1b318 = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b31c : bv 32 := 0x0005c803.
Lemma F_1b31c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3f4 : word) = Some W_1b31c.
Proof. vm_refl. Qed.
Lemma D_1b31c : decode_any W_1b31c = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b320 : bv 32 := 0x00060893.
Lemma F_1b320 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3f8 : word) = Some W_1b320.
Proof. vm_refl. Qed.
Lemma D_1b320 : decode_any W_1b320 = Some (OpImm ALU_ADD 17 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b324 : bv 32 := 0x00e84633.
Lemma F_1b324 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b3fc : word) = Some W_1b324.
Proof. vm_refl. Qed.
Lemma D_1b324 : decode_any W_1b324 = Some (Op ALU_XOR 12 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b328 : bv 32 := 0x0ff67613.
Lemma F_1b328 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b400 : word) = Some W_1b328.
Proof. vm_refl. Qed.
Lemma D_1b328 : decode_any W_1b328 = Some (OpImm ALU_AND 12 12 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b32c : bv 32 := 0x00261613.
Lemma F_1b32c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b404 : word) = Some W_1b32c.
Proof. vm_refl. Qed.
Lemma D_1b32c : decode_any W_1b32c = Some (ShiftImm ALU_SLL 12 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b330 : bv 32 := 0x00c50633.
Lemma F_1b330 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b408 : word) = Some W_1b330.
Proof. vm_refl. Qed.
Lemma D_1b330 : decode_any W_1b330 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b334 : bv 32 := 0x00066803.
Lemma F_1b334 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b40c : word) = Some W_1b334.
Proof. vm_refl. Qed.
Lemma D_1b334 : decode_any W_1b334 = Some (Load SZ4 false 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b338 : bv 32 := 0xfff88613.
Lemma F_1b338 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b410 : word) = Some W_1b338.
Proof. vm_refl. Qed.
Lemma D_1b338 : decode_any W_1b338 = Some (OpImm ALU_ADD 12 17 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b33c : bv 32 := 0x00875713.
Lemma F_1b33c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b414 : word) = Some W_1b33c.
Proof. vm_refl. Qed.
Lemma D_1b33c : decode_any W_1b33c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b340 : bv 32 := 0x00158593.
Lemma F_1b340 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b418 : word) = Some W_1b340.
Proof. vm_refl. Qed.
Lemma D_1b340 : decode_any W_1b340 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b344 : bv 32 := 0x01074733.
Lemma F_1b344 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b41c : word) = Some W_1b344.
Proof. vm_refl. Qed.
Lemma D_1b344 : decode_any W_1b344 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b348 : bv 32 := 0x00f88863.
Lemma F_1b348 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b420 : word) = Some W_1b348.
Proof. vm_refl. Qed.
Lemma D_1b348 : decode_any W_1b348 = Some (Branch BC_EQ 17 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b34c : bv 32 := 0x0036f813.
Lemma F_1b34c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b424 : word) = Some W_1b34c.
Proof. vm_refl. Qed.
Lemma D_1b34c : decode_any W_1b34c = Some (OpImm ALU_AND 16 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b350 : bv 32 := 0x00168693.
Lemma F_1b350 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b428 : word) = Some W_1b350.
Proof. vm_refl. Qed.
Lemma D_1b350 : decode_any W_1b350 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b354 : bv 32 := 0xfc0814e3.
Lemma F_1b354 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b42c : word) = Some W_1b354.
Proof. vm_refl. Qed.
Lemma D_1b354 : decode_any W_1b354 = Some (Branch BC_NE 16 0 8136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b358 : bv 32 := 0xccccd6b7.
Lemma F_1b358 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b430 : word) = Some W_1b358.
Proof. vm_refl. Qed.
Lemma D_1b358 : decode_any W_1b358 = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b35c : bv 32 := 0xfec00793.
Lemma F_1b35c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b434 : word) = Some W_1b35c.
Proof. vm_refl. Qed.
Lemma D_1b35c : decode_any W_1b35c = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b360 : bv 32 := 0xccd6869b.
Lemma F_1b360 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b438 : word) = Some W_1b360.
Proof. vm_refl. Qed.
Lemma D_1b360 : decode_any W_1b360 = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b364 : bv 32 := 0x02069813.
Lemma F_1b364 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b43c : word) = Some W_1b364.
Proof. vm_refl. Qed.
Lemma D_1b364 : decode_any W_1b364 = Some (ShiftImm ALU_SLL 16 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b368 : bv 32 := 0x010686b3.
Lemma F_1b368 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b440 : word) = Some W_1b368.
Proof. vm_refl. Qed.
Lemma D_1b368 : decode_any W_1b368 = Some (Op ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b36c : bv 32 := 0x02d636b3.
Lemma F_1b36c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b444 : word) = Some W_1b36c.
Proof. vm_refl. Qed.
Lemma D_1b36c : decode_any W_1b36c = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b370 : bv 32 := 0x0046d313.
Lemma F_1b370 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b448 : word) = Some W_1b370.
Proof. vm_refl. Qed.
Lemma D_1b370 : decode_any W_1b370 = Some (ShiftImm ALU_SRL 6 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b374 : bv 32 := 0x00100813.
Lemma F_1b374 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b44c : word) = Some W_1b374.
Proof. vm_refl. Qed.
Lemma D_1b374 : decode_any W_1b374 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b378 : bv 32 := 0x02f306b3.
Lemma F_1b378 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b450 : word) = Some W_1b378.
Proof. vm_refl. Qed.
Lemma D_1b378 : decode_any W_1b378 = Some (Mul M_MUL 13 6 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b37c : bv 32 := 0x1f030c63.
Lemma F_1b37c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b454 : word) = Some W_1b37c.
Proof. vm_refl. Qed.
Lemma D_1b37c : decode_any W_1b37c = Some (Branch BC_EQ 6 16 504, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b380 : bv 32 := 0x00000793.
Lemma F_1b380 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b458 : word) = Some W_1b380.
Proof. vm_refl. Qed.
Lemma D_1b380 : decode_any W_1b380 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b384 : bv 32 := 0x00000813.
Lemma F_1b384 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b45c : word) = Some W_1b384.
Proof. vm_refl. Qed.
Lemma D_1b384 : decode_any W_1b384 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b388 : bv 32 := 0x00000293.
Lemma F_1b388 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b460 : word) = Some W_1b388.
Proof. vm_refl. Qed.
Lemma D_1b388 : decode_any W_1b388 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b38c : bv 32 := 0x00000893.
Lemma F_1b38c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b464 : word) = Some W_1b38c.
Proof. vm_refl. Qed.
Lemma D_1b38c : decode_any W_1b38c = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b390 : bv 32 := 0x01400393.
Lemma F_1b390 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b468 : word) = Some W_1b390.
Proof. vm_refl. Qed.
Lemma D_1b390 : decode_any W_1b390 = Some (OpImm ALU_ADD 7 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b394 : bv 32 := 0xffff5e17.
Lemma F_1b394 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b46c : word) = Some W_1b394.
Proof. vm_refl. Qed.
Lemma D_1b394 : decode_any W_1b394 = Some (Auipc 28 1048565, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b398 : bv 32 := 0x02730333.
Lemma F_1b398 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b470 : word) = Some W_1b398.
Proof. vm_refl. Qed.
Lemma D_1b398 : decode_any W_1b398 = Some (Mul M_MUL 6 6 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b39c : bv 32 := 0x61ce0393.
Lemma F_1b39c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b474 : word) = Some W_1b39c.
Proof. vm_refl. Qed.
Lemma D_1b39c : decode_any W_1b39c = Some (OpImm ALU_ADD 7 28 1564, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3a0 : bv 32 := 0x00b30333.
Lemma F_1b3a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b478 : word) = Some W_1b3a0.
Proof. vm_refl. Qed.
Lemma D_1b3a0 : decode_any W_1b3a0 = Some (Op ALU_ADD 6 6 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3a4 : bv 32 := 0x40038e13.
Lemma F_1b3a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b47c : word) = Some W_1b3a4.
Proof. vm_refl. Qed.
Lemma D_1b3a4 : decode_any W_1b3a4 = Some (OpImm ALU_ADD 28 7 1024, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3a8 : bv 32 := 0x7ff38f13.
Lemma F_1b3a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b480 : word) = Some W_1b3a8.
Proof. vm_refl. Qed.
Lemma D_1b3a8 : decode_any W_1b3a8 = Some (OpImm ALU_ADD 30 7 2047, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3ac : bv 32 := 0xfec30313.
Lemma F_1b3ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b484 : word) = Some W_1b3ac.
Proof. vm_refl. Qed.
Lemma D_1b3ac : decode_any W_1b3ac = Some (OpImm ALU_ADD 6 6 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3b0 : bv 32 := 0x001f0e93.
Lemma F_1b3b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b488 : word) = Some W_1b3b0.
Proof. vm_refl. Qed.
Lemma D_1b3b0 : decode_any W_1b3b0 = Some (OpImm ALU_ADD 29 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3b4 : bv 32 := 0x401f0f13.
Lemma F_1b3b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b48c : word) = Some W_1b3b4.
Proof. vm_refl. Qed.
Lemma D_1b3b4 : decode_any W_1b3b4 = Some (OpImm ALU_ADD 30 30 1025, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3b8 : bv 32 := 0x0005af83.
Lemma F_1b3b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b490 : word) = Some W_1b3b8.
Proof. vm_refl. Qed.
Lemma D_1b3b8 : decode_any W_1b3b8 = Some (Load SZ4 true 31 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3bc : bv 32 := 0x0045a403.
Lemma F_1b3bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b494 : word) = Some W_1b3bc.
Proof. vm_refl. Qed.
Lemma D_1b3bc : decode_any W_1b3bc = Some (Load SZ4 true 8 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3c0 : bv 32 := 0x0085a483.
Lemma F_1b3c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b498 : word) = Some W_1b3c0.
Proof. vm_refl. Qed.
Lemma D_1b3c0 : decode_any W_1b3c0 = Some (Load SZ4 true 9 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3c4 : bv 32 := 0x00c5a903.
Lemma F_1b3c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b49c : word) = Some W_1b3c4.
Proof. vm_refl. Qed.
Lemma D_1b3c4 : decode_any W_1b3c4 = Some (Load SZ4 true 18 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3c8 : bv 32 := 0x0105a983.
Lemma F_1b3c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4a0 : word) = Some W_1b3c8.
Proof. vm_refl. Qed.
Lemma D_1b3c8 : decode_any W_1b3c8 = Some (Load SZ4 true 19 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3cc : bv 32 := 0x01458593.
Lemma F_1b3cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4a4 : word) = Some W_1b3cc.
Proof. vm_refl. Qed.
Lemma D_1b3cc : decode_any W_1b3cc = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3d0 : bv 32 := 0x00efc733.
Lemma F_1b3d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4a8 : word) = Some W_1b3d0.
Proof. vm_refl. Qed.
Lemma D_1b3d0 : decode_any W_1b3d0 = Some (Op ALU_XOR 14 31 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3d4 : bv 32 := 0x005442b3.
Lemma F_1b3d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4ac : word) = Some W_1b3d4.
Proof. vm_refl. Qed.
Lemma D_1b3d4 : decode_any W_1b3d4 = Some (Op ALU_XOR 5 8 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3d8 : bv 32 := 0x0114c8b3.
Lemma F_1b3d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4b0 : word) = Some W_1b3d8.
Proof. vm_refl. Qed.
Lemma D_1b3d8 : decode_any W_1b3d8 = Some (Op ALU_XOR 17 9 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3dc : bv 32 := 0x01094833.
Lemma F_1b3dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4b4 : word) = Some W_1b3dc.
Proof. vm_refl. Qed.
Lemma D_1b3dc : decode_any W_1b3dc = Some (Op ALU_XOR 16 18 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3e0 : bv 32 := 0x00f9c7b3.
Lemma F_1b3e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4b8 : word) = Some W_1b3e0.
Proof. vm_refl. Qed.
Lemma D_1b3e0 : decode_any W_1b3e0 = Some (Op ALU_XOR 15 19 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3e4 : bv 32 := 0x0ff77f93.
Lemma F_1b3e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4bc : word) = Some W_1b3e4.
Proof. vm_refl. Qed.
Lemma D_1b3e4 : decode_any W_1b3e4 = Some (OpImm ALU_AND 31 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3e8 : bv 32 := 0x0ff2f413.
Lemma F_1b3e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4c0 : word) = Some W_1b3e8.
Proof. vm_refl. Qed.
Lemma D_1b3e8 : decode_any W_1b3e8 = Some (OpImm ALU_AND 8 5 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3ec : bv 32 := 0x0ff8f493.
Lemma F_1b3ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4c4 : word) = Some W_1b3ec.
Proof. vm_refl. Qed.
Lemma D_1b3ec : decode_any W_1b3ec = Some (OpImm ALU_AND 9 17 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3f0 : bv 32 := 0x0ff87913.
Lemma F_1b3f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4c8 : word) = Some W_1b3f0.
Proof. vm_refl. Qed.
Lemma D_1b3f0 : decode_any W_1b3f0 = Some (OpImm ALU_AND 18 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3f4 : bv 32 := 0x0ff7f993.
Lemma F_1b3f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4cc : word) = Some W_1b3f4.
Proof. vm_refl. Qed.
Lemma D_1b3f4 : decode_any W_1b3f4 = Some (OpImm ALU_AND 19 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3f8 : bv 32 := 0x00675a13.
Lemma F_1b3f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4d0 : word) = Some W_1b3f8.
Proof. vm_refl. Qed.
Lemma D_1b3f8 : decode_any W_1b3f8 = Some (ShiftImm ALU_SRL 20 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b3fc : bv 32 := 0x0062da93.
Lemma F_1b3fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4d4 : word) = Some W_1b3fc.
Proof. vm_refl. Qed.
Lemma D_1b3fc : decode_any W_1b3fc = Some (ShiftImm ALU_SRL 21 5 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b400 : bv 32 := 0x0068db13.
Lemma F_1b400 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4d8 : word) = Some W_1b400.
Proof. vm_refl. Qed.
Lemma D_1b400 : decode_any W_1b400 = Some (ShiftImm ALU_SRL 22 17 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b404 : bv 32 := 0x00685b93.
Lemma F_1b404 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4dc : word) = Some W_1b404.
Proof. vm_refl. Qed.
Lemma D_1b404 : decode_any W_1b404 = Some (ShiftImm ALU_SRL 23 16 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b408 : bv 32 := 0x0067dc13.
Lemma F_1b408 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4e0 : word) = Some W_1b408.
Proof. vm_refl. Qed.
Lemma D_1b408 : decode_any W_1b408 = Some (ShiftImm ALU_SRL 24 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b40c : bv 32 := 0x002f9f93.
Lemma F_1b40c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4e4 : word) = Some W_1b40c.
Proof. vm_refl. Qed.
Lemma D_1b40c : decode_any W_1b40c = Some (ShiftImm ALU_SLL 31 31 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b410 : bv 32 := 0x00241413.
Lemma F_1b410 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4e8 : word) = Some W_1b410.
Proof. vm_refl. Qed.
Lemma D_1b410 : decode_any W_1b410 = Some (ShiftImm ALU_SLL 8 8 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b414 : bv 32 := 0x00249493.
Lemma F_1b414 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4ec : word) = Some W_1b414.
Proof. vm_refl. Qed.
Lemma D_1b414 : decode_any W_1b414 = Some (ShiftImm ALU_SLL 9 9 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b418 : bv 32 := 0x00291913.
Lemma F_1b418 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4f0 : word) = Some W_1b418.
Proof. vm_refl. Qed.
Lemma D_1b418 : decode_any W_1b418 = Some (ShiftImm ALU_SLL 18 18 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b41c : bv 32 := 0x00299993.
Lemma F_1b41c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4f4 : word) = Some W_1b41c.
Proof. vm_refl. Qed.
Lemma D_1b41c : decode_any W_1b41c = Some (ShiftImm ALU_SLL 19 19 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b420 : bv 32 := 0x3fca7a13.
Lemma F_1b420 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4f8 : word) = Some W_1b420.
Proof. vm_refl. Qed.
Lemma D_1b420 : decode_any W_1b420 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b424 : bv 32 := 0x3fcafa93.
Lemma F_1b424 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b4fc : word) = Some W_1b424.
Proof. vm_refl. Qed.
Lemma D_1b424 : decode_any W_1b424 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b428 : bv 32 := 0x3fcb7b13.
Lemma F_1b428 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b500 : word) = Some W_1b428.
Proof. vm_refl. Qed.
Lemma D_1b428 : decode_any W_1b428 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b42c : bv 32 := 0x01f38fb3.
Lemma F_1b42c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b504 : word) = Some W_1b42c.
Proof. vm_refl. Qed.
Lemma D_1b42c : decode_any W_1b42c = Some (Op ALU_ADD 31 7 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b430 : bv 32 := 0x00838433.
Lemma F_1b430 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b508 : word) = Some W_1b430.
Proof. vm_refl. Qed.
Lemma D_1b430 : decode_any W_1b430 = Some (Op ALU_ADD 8 7 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b434 : bv 32 := 0x009384b3.
Lemma F_1b434 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b50c : word) = Some W_1b434.
Proof. vm_refl. Qed.
Lemma D_1b434 : decode_any W_1b434 = Some (Op ALU_ADD 9 7 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b438 : bv 32 := 0x01238933.
Lemma F_1b438 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b510 : word) = Some W_1b438.
Proof. vm_refl. Qed.
Lemma D_1b438 : decode_any W_1b438 = Some (Op ALU_ADD 18 7 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b43c : bv 32 := 0x013389b3.
Lemma F_1b43c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b514 : word) = Some W_1b43c.
Proof. vm_refl. Qed.
Lemma D_1b43c : decode_any W_1b43c = Some (Op ALU_ADD 19 7 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b440 : bv 32 := 0x014e0a33.
Lemma F_1b440 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b518 : word) = Some W_1b440.
Proof. vm_refl. Qed.
Lemma D_1b440 : decode_any W_1b440 = Some (Op ALU_ADD 20 28 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b444 : bv 32 := 0x015e0ab3.
Lemma F_1b444 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b51c : word) = Some W_1b444.
Proof. vm_refl. Qed.
Lemma D_1b444 : decode_any W_1b444 = Some (Op ALU_ADD 21 28 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b448 : bv 32 := 0x016e0b33.
Lemma F_1b448 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b520 : word) = Some W_1b448.
Proof. vm_refl. Qed.
Lemma D_1b448 : decode_any W_1b448 = Some (Op ALU_ADD 22 28 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b44c : bv 32 := 0x0009a983.
Lemma F_1b44c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b524 : word) = Some W_1b44c.
Proof. vm_refl. Qed.
Lemma D_1b44c : decode_any W_1b44c = Some (Load SZ4 true 19 19 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b450 : bv 32 := 0x000a2a03.
Lemma F_1b450 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b528 : word) = Some W_1b450.
Proof. vm_refl. Qed.
Lemma D_1b450 : decode_any W_1b450 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b454 : bv 32 := 0x000faf83.
Lemma F_1b454 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b52c : word) = Some W_1b454.
Proof. vm_refl. Qed.
Lemma D_1b454 : decode_any W_1b454 = Some (Load SZ4 true 31 31 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b458 : bv 32 := 0x00042403.
Lemma F_1b458 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b530 : word) = Some W_1b458.
Proof. vm_refl. Qed.
Lemma D_1b458 : decode_any W_1b458 = Some (Load SZ4 true 8 8 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b45c : bv 32 := 0x0004a483.
Lemma F_1b45c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b534 : word) = Some W_1b45c.
Proof. vm_refl. Qed.
Lemma D_1b45c : decode_any W_1b45c = Some (Load SZ4 true 9 9 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b460 : bv 32 := 0x00092903.
Lemma F_1b460 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b538 : word) = Some W_1b460.
Proof. vm_refl. Qed.
Lemma D_1b460 : decode_any W_1b460 = Some (Load SZ4 true 18 18 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b464 : bv 32 := 0x000aaa83.
Lemma F_1b464 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b53c : word) = Some W_1b464.
Proof. vm_refl. Qed.
Lemma D_1b464 : decode_any W_1b464 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b468 : bv 32 := 0x000b2b03.
Lemma F_1b468 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b540 : word) = Some W_1b468.
Proof. vm_refl. Qed.
Lemma D_1b468 : decode_any W_1b468 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b46c : bv 32 := 0x01fa4fb3.
Lemma F_1b46c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b544 : word) = Some W_1b46c.
Proof. vm_refl. Qed.
Lemma D_1b46c : decode_any W_1b46c = Some (Op ALU_XOR 31 20 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b470 : bv 32 := 0x00e75a13.
Lemma F_1b470 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b548 : word) = Some W_1b470.
Proof. vm_refl. Qed.
Lemma D_1b470 : decode_any W_1b470 = Some (ShiftImm ALU_SRL 20 14 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b474 : bv 32 := 0x008ac433.
Lemma F_1b474 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b54c : word) = Some W_1b474.
Proof. vm_refl. Qed.
Lemma D_1b474 : decode_any W_1b474 = Some (Op ALU_XOR 8 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b478 : bv 32 := 0x00e2da93.
Lemma F_1b478 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b550 : word) = Some W_1b478.
Proof. vm_refl. Qed.
Lemma D_1b478 : decode_any W_1b478 = Some (ShiftImm ALU_SRL 21 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b47c : bv 32 := 0x009b44b3.
Lemma F_1b47c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b554 : word) = Some W_1b47c.
Proof. vm_refl. Qed.
Lemma D_1b47c : decode_any W_1b47c = Some (Op ALU_XOR 9 22 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b480 : bv 32 := 0x00e8db13.
Lemma F_1b480 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b558 : word) = Some W_1b480.
Proof. vm_refl. Qed.
Lemma D_1b480 : decode_any W_1b480 = Some (ShiftImm ALU_SRL 22 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b484 : bv 32 := 0x3fcbfb93.
Lemma F_1b484 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b55c : word) = Some W_1b484.
Proof. vm_refl. Qed.
Lemma D_1b484 : decode_any W_1b484 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b488 : bv 32 := 0x3fcc7c13.
Lemma F_1b488 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b560 : word) = Some W_1b488.
Proof. vm_refl. Qed.
Lemma D_1b488 : decode_any W_1b488 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b48c : bv 32 := 0x3fca7a13.
Lemma F_1b48c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b564 : word) = Some W_1b48c.
Proof. vm_refl. Qed.
Lemma D_1b48c : decode_any W_1b48c = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b490 : bv 32 := 0x3fcafa93.
Lemma F_1b490 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b568 : word) = Some W_1b490.
Proof. vm_refl. Qed.
Lemma D_1b490 : decode_any W_1b490 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b494 : bv 32 := 0x017e0bb3.
Lemma F_1b494 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b56c : word) = Some W_1b494.
Proof. vm_refl. Qed.
Lemma D_1b494 : decode_any W_1b494 = Some (Op ALU_ADD 23 28 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b498 : bv 32 := 0x018e0c33.
Lemma F_1b498 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b570 : word) = Some W_1b498.
Proof. vm_refl. Qed.
Lemma D_1b498 : decode_any W_1b498 = Some (Op ALU_ADD 24 28 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b49c : bv 32 := 0x014e8a33.
Lemma F_1b49c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b574 : word) = Some W_1b49c.
Proof. vm_refl. Qed.
Lemma D_1b49c : decode_any W_1b49c = Some (Op ALU_ADD 20 29 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4a0 : bv 32 := 0x015e8ab3.
Lemma F_1b4a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b578 : word) = Some W_1b4a0.
Proof. vm_refl. Qed.
Lemma D_1b4a0 : decode_any W_1b4a0 = Some (Op ALU_ADD 21 29 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4a4 : bv 32 := 0x000bab83.
Lemma F_1b4a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b57c : word) = Some W_1b4a4.
Proof. vm_refl. Qed.
Lemma D_1b4a4 : decode_any W_1b4a4 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4a8 : bv 32 := 0x000c2c03.
Lemma F_1b4a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b580 : word) = Some W_1b4a8.
Proof. vm_refl. Qed.
Lemma D_1b4a8 : decode_any W_1b4a8 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4ac : bv 32 := 0x000a2a03.
Lemma F_1b4ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b584 : word) = Some W_1b4ac.
Proof. vm_refl. Qed.
Lemma D_1b4ac : decode_any W_1b4ac = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4b0 : bv 32 := 0x000aaa83.
Lemma F_1b4b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b588 : word) = Some W_1b4b0.
Proof. vm_refl. Qed.
Lemma D_1b4b0 : decode_any W_1b4b0 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4b4 : bv 32 := 0x012bc933.
Lemma F_1b4b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b58c : word) = Some W_1b4b4.
Proof. vm_refl. Qed.
Lemma D_1b4b4 : decode_any W_1b4b4 = Some (Op ALU_XOR 18 23 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4b8 : bv 32 := 0x00e85b93.
Lemma F_1b4b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b590 : word) = Some W_1b4b8.
Proof. vm_refl. Qed.
Lemma D_1b4b8 : decode_any W_1b4b8 = Some (ShiftImm ALU_SRL 23 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4bc : bv 32 := 0x013c49b3.
Lemma F_1b4bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b594 : word) = Some W_1b4bc.
Proof. vm_refl. Qed.
Lemma D_1b4bc : decode_any W_1b4bc = Some (Op ALU_XOR 19 24 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4c0 : bv 32 := 0x00e7dc13.
Lemma F_1b4c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b598 : word) = Some W_1b4c0.
Proof. vm_refl. Qed.
Lemma D_1b4c0 : decode_any W_1b4c0 = Some (ShiftImm ALU_SRL 24 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4c4 : bv 32 := 0x0187571b.
Lemma F_1b4c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b59c : word) = Some W_1b4c4.
Proof. vm_refl. Qed.
Lemma D_1b4c4 : decode_any W_1b4c4 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4c8 : bv 32 := 0x0182d29b.
Lemma F_1b4c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5a0 : word) = Some W_1b4c8.
Proof. vm_refl. Qed.
Lemma D_1b4c8 : decode_any W_1b4c8 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4cc : bv 32 := 0x0188d89b.
Lemma F_1b4cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5a4 : word) = Some W_1b4cc.
Proof. vm_refl. Qed.
Lemma D_1b4cc : decode_any W_1b4cc = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4d0 : bv 32 := 0x0188581b.
Lemma F_1b4d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5a8 : word) = Some W_1b4d0.
Proof. vm_refl. Qed.
Lemma D_1b4d0 : decode_any W_1b4d0 = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4d4 : bv 32 := 0x0187d79b.
Lemma F_1b4d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5ac : word) = Some W_1b4d4.
Proof. vm_refl. Qed.
Lemma D_1b4d4 : decode_any W_1b4d4 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4d8 : bv 32 := 0x3fcb7b13.
Lemma F_1b4d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5b0 : word) = Some W_1b4d8.
Proof. vm_refl. Qed.
Lemma D_1b4d8 : decode_any W_1b4d8 = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4dc : bv 32 := 0x3fcbfb93.
Lemma F_1b4dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5b4 : word) = Some W_1b4dc.
Proof. vm_refl. Qed.
Lemma D_1b4dc : decode_any W_1b4dc = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4e0 : bv 32 := 0x3fcc7c13.
Lemma F_1b4e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5b8 : word) = Some W_1b4e0.
Proof. vm_refl. Qed.
Lemma D_1b4e0 : decode_any W_1b4e0 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4e4 : bv 32 := 0x00271713.
Lemma F_1b4e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5bc : word) = Some W_1b4e4.
Proof. vm_refl. Qed.
Lemma D_1b4e4 : decode_any W_1b4e4 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4e8 : bv 32 := 0x00229293.
Lemma F_1b4e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5c0 : word) = Some W_1b4e8.
Proof. vm_refl. Qed.
Lemma D_1b4e8 : decode_any W_1b4e8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4ec : bv 32 := 0x00289893.
Lemma F_1b4ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5c4 : word) = Some W_1b4ec.
Proof. vm_refl. Qed.
Lemma D_1b4ec : decode_any W_1b4ec = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4f0 : bv 32 := 0x00281813.
Lemma F_1b4f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5c8 : word) = Some W_1b4f0.
Proof. vm_refl. Qed.
Lemma D_1b4f0 : decode_any W_1b4f0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4f4 : bv 32 := 0x00279793.
Lemma F_1b4f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5cc : word) = Some W_1b4f4.
Proof. vm_refl. Qed.
Lemma D_1b4f4 : decode_any W_1b4f4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4f8 : bv 32 := 0x016e8b33.
Lemma F_1b4f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5d0 : word) = Some W_1b4f8.
Proof. vm_refl. Qed.
Lemma D_1b4f8 : decode_any W_1b4f8 = Some (Op ALU_ADD 22 29 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b4fc : bv 32 := 0x017e8bb3.
Lemma F_1b4fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5d4 : word) = Some W_1b4fc.
Proof. vm_refl. Qed.
Lemma D_1b4fc : decode_any W_1b4fc = Some (Op ALU_ADD 23 29 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b500 : bv 32 := 0x018e8c33.
Lemma F_1b500 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5d8 : word) = Some W_1b500.
Proof. vm_refl. Qed.
Lemma D_1b500 : decode_any W_1b500 = Some (Op ALU_ADD 24 29 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b504 : bv 32 := 0x00ef0733.
Lemma F_1b504 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5dc : word) = Some W_1b504.
Proof. vm_refl. Qed.
Lemma D_1b504 : decode_any W_1b504 = Some (Op ALU_ADD 14 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b508 : bv 32 := 0x005f02b3.
Lemma F_1b508 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5e0 : word) = Some W_1b508.
Proof. vm_refl. Qed.
Lemma D_1b508 : decode_any W_1b508 = Some (Op ALU_ADD 5 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b50c : bv 32 := 0x011f08b3.
Lemma F_1b50c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5e4 : word) = Some W_1b50c.
Proof. vm_refl. Qed.
Lemma D_1b50c : decode_any W_1b50c = Some (Op ALU_ADD 17 30 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b510 : bv 32 := 0x010f0833.
Lemma F_1b510 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5e8 : word) = Some W_1b510.
Proof. vm_refl. Qed.
Lemma D_1b510 : decode_any W_1b510 = Some (Op ALU_ADD 16 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b514 : bv 32 := 0x00ff07b3.
Lemma F_1b514 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5ec : word) = Some W_1b514.
Proof. vm_refl. Qed.
Lemma D_1b514 : decode_any W_1b514 = Some (Op ALU_ADD 15 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b518 : bv 32 := 0x000b2b03.
Lemma F_1b518 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5f0 : word) = Some W_1b518.
Proof. vm_refl. Qed.
Lemma D_1b518 : decode_any W_1b518 = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b51c : bv 32 := 0x000bab83.
Lemma F_1b51c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5f4 : word) = Some W_1b51c.
Proof. vm_refl. Qed.
Lemma D_1b51c : decode_any W_1b51c = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b520 : bv 32 := 0x000c2c03.
Lemma F_1b520 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5f8 : word) = Some W_1b520.
Proof. vm_refl. Qed.
Lemma D_1b520 : decode_any W_1b520 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b524 : bv 32 := 0x00072703.
Lemma F_1b524 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b5fc : word) = Some W_1b524.
Proof. vm_refl. Qed.
Lemma D_1b524 : decode_any W_1b524 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b528 : bv 32 := 0x0002a283.
Lemma F_1b528 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b600 : word) = Some W_1b528.
Proof. vm_refl. Qed.
Lemma D_1b528 : decode_any W_1b528 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b52c : bv 32 := 0x0008a883.
Lemma F_1b52c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b604 : word) = Some W_1b52c.
Proof. vm_refl. Qed.
Lemma D_1b52c : decode_any W_1b52c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b530 : bv 32 := 0x00082803.
Lemma F_1b530 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b608 : word) = Some W_1b530.
Proof. vm_refl. Qed.
Lemma D_1b530 : decode_any W_1b530 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b534 : bv 32 := 0x0007a783.
Lemma F_1b534 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b60c : word) = Some W_1b534.
Proof. vm_refl. Qed.
Lemma D_1b534 : decode_any W_1b534 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b538 : bv 32 := 0x01474733.
Lemma F_1b538 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b610 : word) = Some W_1b538.
Proof. vm_refl. Qed.
Lemma D_1b538 : decode_any W_1b538 = Some (Op ALU_XOR 14 14 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b53c : bv 32 := 0x0152c2b3.
Lemma F_1b53c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b614 : word) = Some W_1b53c.
Proof. vm_refl. Qed.
Lemma D_1b53c : decode_any W_1b53c = Some (Op ALU_XOR 5 5 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b540 : bv 32 := 0x0168c8b3.
Lemma F_1b540 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b618 : word) = Some W_1b540.
Proof. vm_refl. Qed.
Lemma D_1b540 : decode_any W_1b540 = Some (Op ALU_XOR 17 17 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b544 : bv 32 := 0x01784833.
Lemma F_1b544 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b61c : word) = Some W_1b544.
Proof. vm_refl. Qed.
Lemma D_1b544 : decode_any W_1b544 = Some (Op ALU_XOR 16 16 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b548 : bv 32 := 0x0187c7b3.
Lemma F_1b548 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b620 : word) = Some W_1b548.
Proof. vm_refl. Qed.
Lemma D_1b548 : decode_any W_1b548 = Some (Op ALU_XOR 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b54c : bv 32 := 0x01f74733.
Lemma F_1b54c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b624 : word) = Some W_1b54c.
Proof. vm_refl. Qed.
Lemma D_1b54c : decode_any W_1b54c = Some (Op ALU_XOR 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b550 : bv 32 := 0x0082c2b3.
Lemma F_1b550 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b628 : word) = Some W_1b550.
Proof. vm_refl. Qed.
Lemma D_1b550 : decode_any W_1b550 = Some (Op ALU_XOR 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b554 : bv 32 := 0x0098c8b3.
Lemma F_1b554 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b62c : word) = Some W_1b554.
Proof. vm_refl. Qed.
Lemma D_1b554 : decode_any W_1b554 = Some (Op ALU_XOR 17 17 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b558 : bv 32 := 0x01284833.
Lemma F_1b558 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b630 : word) = Some W_1b558.
Proof. vm_refl. Qed.
Lemma D_1b558 : decode_any W_1b558 = Some (Op ALU_XOR 16 16 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b55c : bv 32 := 0x0137c7b3.
Lemma F_1b55c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b634 : word) = Some W_1b55c.
Proof. vm_refl. Qed.
Lemma D_1b55c : decode_any W_1b55c = Some (Op ALU_XOR 15 15 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b560 : bv 32 := 0xe4659ce3.
Lemma F_1b560 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b638 : word) = Some W_1b560.
Proof. vm_refl. Qed.
Lemma D_1b560 : decode_any W_1b560 = Some (Branch BC_NE 11 6 7768, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b564 : bv 32 := 0x00030593.
Lemma F_1b564 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b63c : word) = Some W_1b564.
Proof. vm_refl. Qed.
Lemma D_1b564 : decode_any W_1b564 = Some (OpImm ALU_ADD 11 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b568 : bv 32 := 0x01c0006f.
Lemma F_1b568 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b640 : word) = Some W_1b568.
Proof. vm_refl. Qed.
Lemma D_1b568 : decode_any W_1b568 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b56c : bv 32 := 0x00000513.
Lemma F_1b56c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b644 : word) = Some W_1b56c.
Proof. vm_refl. Qed.
Lemma D_1b56c : decode_any W_1b56c = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b570 : bv 32 := 0x00008067.
Lemma F_1b570 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b648 : word) = Some W_1b570.
Proof. vm_refl. Qed.
Lemma D_1b570 : decode_any W_1b570 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b574 : bv 32 := 0x00000893.
Lemma F_1b574 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b64c : word) = Some W_1b574.
Proof. vm_refl. Qed.
Lemma D_1b574 : decode_any W_1b574 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b578 : bv 32 := 0x00000293.
Lemma F_1b578 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b650 : word) = Some W_1b578.
Proof. vm_refl. Qed.
Lemma D_1b578 : decode_any W_1b578 = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b57c : bv 32 := 0x00000813.
Lemma F_1b57c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b654 : word) = Some W_1b57c.
Proof. vm_refl. Qed.
Lemma D_1b57c : decode_any W_1b57c = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b580 : bv 32 := 0x00000793.
Lemma F_1b580 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b658 : word) = Some W_1b580.
Proof. vm_refl. Qed.
Lemma D_1b580 : decode_any W_1b580 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b584 : bv 32 := 0x0005a303.
Lemma F_1b584 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b65c : word) = Some W_1b584.
Proof. vm_refl. Qed.
Lemma D_1b584 : decode_any W_1b584 = Some (Load SZ4 true 6 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b588 : bv 32 := 0x0045a383.
Lemma F_1b588 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b660 : word) = Some W_1b588.
Proof. vm_refl. Qed.
Lemma D_1b588 : decode_any W_1b588 = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b58c : bv 32 := 0x0085ae03.
Lemma F_1b58c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b664 : word) = Some W_1b58c.
Proof. vm_refl. Qed.
Lemma D_1b58c : decode_any W_1b58c = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b590 : bv 32 := 0x00c5ae83.
Lemma F_1b590 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b668 : word) = Some W_1b590.
Proof. vm_refl. Qed.
Lemma D_1b590 : decode_any W_1b590 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b594 : bv 32 := 0x00e34733.
Lemma F_1b594 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b66c : word) = Some W_1b594.
Proof. vm_refl. Qed.
Lemma D_1b594 : decode_any W_1b594 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b598 : bv 32 := 0x0ff77313.
Lemma F_1b598 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b670 : word) = Some W_1b598.
Proof. vm_refl. Qed.
Lemma D_1b598 : decode_any W_1b598 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b59c : bv 32 := 0x00231313.
Lemma F_1b59c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b674 : word) = Some W_1b59c.
Proof. vm_refl. Qed.
Lemma D_1b59c : decode_any W_1b59c = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5a0 : bv 32 := 0x00650333.
Lemma F_1b5a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b678 : word) = Some W_1b5a0.
Proof. vm_refl. Qed.
Lemma D_1b5a0 : decode_any W_1b5a0 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5a4 : bv 32 := 0x00032303.
Lemma F_1b5a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b67c : word) = Some W_1b5a4.
Proof. vm_refl. Qed.
Lemma D_1b5a4 : decode_any W_1b5a4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5a8 : bv 32 := 0x0087571b.
Lemma F_1b5a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b680 : word) = Some W_1b5a8.
Proof. vm_refl. Qed.
Lemma D_1b5a8 : decode_any W_1b5a8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5ac : bv 32 := 0x00674733.
Lemma F_1b5ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b684 : word) = Some W_1b5ac.
Proof. vm_refl. Qed.
Lemma D_1b5ac : decode_any W_1b5ac = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5b0 : bv 32 := 0x0ff77313.
Lemma F_1b5b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b688 : word) = Some W_1b5b0.
Proof. vm_refl. Qed.
Lemma D_1b5b0 : decode_any W_1b5b0 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5b4 : bv 32 := 0x00231313.
Lemma F_1b5b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b68c : word) = Some W_1b5b4.
Proof. vm_refl. Qed.
Lemma D_1b5b4 : decode_any W_1b5b4 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5b8 : bv 32 := 0x00650333.
Lemma F_1b5b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b690 : word) = Some W_1b5b8.
Proof. vm_refl. Qed.
Lemma D_1b5b8 : decode_any W_1b5b8 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5bc : bv 32 := 0x00032303.
Lemma F_1b5bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b694 : word) = Some W_1b5bc.
Proof. vm_refl. Qed.
Lemma D_1b5bc : decode_any W_1b5bc = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5c0 : bv 32 := 0x0087571b.
Lemma F_1b5c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b698 : word) = Some W_1b5c0.
Proof. vm_refl. Qed.
Lemma D_1b5c0 : decode_any W_1b5c0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5c4 : bv 32 := 0x00674733.
Lemma F_1b5c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b69c : word) = Some W_1b5c4.
Proof. vm_refl. Qed.
Lemma D_1b5c4 : decode_any W_1b5c4 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5c8 : bv 32 := 0x0ff77313.
Lemma F_1b5c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6a0 : word) = Some W_1b5c8.
Proof. vm_refl. Qed.
Lemma D_1b5c8 : decode_any W_1b5c8 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5cc : bv 32 := 0x00231313.
Lemma F_1b5cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6a4 : word) = Some W_1b5cc.
Proof. vm_refl. Qed.
Lemma D_1b5cc : decode_any W_1b5cc = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5d0 : bv 32 := 0x00650333.
Lemma F_1b5d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6a8 : word) = Some W_1b5d0.
Proof. vm_refl. Qed.
Lemma D_1b5d0 : decode_any W_1b5d0 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5d4 : bv 32 := 0x00032303.
Lemma F_1b5d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6ac : word) = Some W_1b5d4.
Proof. vm_refl. Qed.
Lemma D_1b5d4 : decode_any W_1b5d4 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5d8 : bv 32 := 0x0087571b.
Lemma F_1b5d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6b0 : word) = Some W_1b5d8.
Proof. vm_refl. Qed.
Lemma D_1b5d8 : decode_any W_1b5d8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5dc : bv 32 := 0x00674733.
Lemma F_1b5dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6b4 : word) = Some W_1b5dc.
Proof. vm_refl. Qed.
Lemma D_1b5dc : decode_any W_1b5dc = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5e0 : bv 32 := 0x0ff77313.
Lemma F_1b5e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6b8 : word) = Some W_1b5e0.
Proof. vm_refl. Qed.
Lemma D_1b5e0 : decode_any W_1b5e0 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5e4 : bv 32 := 0x00231313.
Lemma F_1b5e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6bc : word) = Some W_1b5e4.
Proof. vm_refl. Qed.
Lemma D_1b5e4 : decode_any W_1b5e4 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5e8 : bv 32 := 0x00650333.
Lemma F_1b5e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6c0 : word) = Some W_1b5e8.
Proof. vm_refl. Qed.
Lemma D_1b5e8 : decode_any W_1b5e8 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5ec : bv 32 := 0x00032303.
Lemma F_1b5ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6c4 : word) = Some W_1b5ec.
Proof. vm_refl. Qed.
Lemma D_1b5ec : decode_any W_1b5ec = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5f0 : bv 32 := 0x0072c2b3.
Lemma F_1b5f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6c8 : word) = Some W_1b5f0.
Proof. vm_refl. Qed.
Lemma D_1b5f0 : decode_any W_1b5f0 = Some (Op ALU_XOR 5 5 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5f4 : bv 32 := 0x0087571b.
Lemma F_1b5f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6cc : word) = Some W_1b5f4.
Proof. vm_refl. Qed.
Lemma D_1b5f4 : decode_any W_1b5f4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5f8 : bv 32 := 0x00e2c733.
Lemma F_1b5f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6d0 : word) = Some W_1b5f8.
Proof. vm_refl. Qed.
Lemma D_1b5f8 : decode_any W_1b5f8 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b5fc : bv 32 := 0x00e34733.
Lemma F_1b5fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6d4 : word) = Some W_1b5fc.
Proof. vm_refl. Qed.
Lemma D_1b5fc : decode_any W_1b5fc = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b600 : bv 32 := 0x0ff77293.
Lemma F_1b600 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6d8 : word) = Some W_1b600.
Proof. vm_refl. Qed.
Lemma D_1b600 : decode_any W_1b600 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b604 : bv 32 := 0x00229293.
Lemma F_1b604 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6dc : word) = Some W_1b604.
Proof. vm_refl. Qed.
Lemma D_1b604 : decode_any W_1b604 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b608 : bv 32 := 0x005502b3.
Lemma F_1b608 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6e0 : word) = Some W_1b608.
Proof. vm_refl. Qed.
Lemma D_1b608 : decode_any W_1b608 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b60c : bv 32 := 0x0002a283.
Lemma F_1b60c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6e4 : word) = Some W_1b60c.
Proof. vm_refl. Qed.
Lemma D_1b60c : decode_any W_1b60c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b610 : bv 32 := 0x0087571b.
Lemma F_1b610 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6e8 : word) = Some W_1b610.
Proof. vm_refl. Qed.
Lemma D_1b610 : decode_any W_1b610 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b614 : bv 32 := 0x00574733.
Lemma F_1b614 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6ec : word) = Some W_1b614.
Proof. vm_refl. Qed.
Lemma D_1b614 : decode_any W_1b614 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b618 : bv 32 := 0x0ff77293.
Lemma F_1b618 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6f0 : word) = Some W_1b618.
Proof. vm_refl. Qed.
Lemma D_1b618 : decode_any W_1b618 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b61c : bv 32 := 0x00229293.
Lemma F_1b61c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6f4 : word) = Some W_1b61c.
Proof. vm_refl. Qed.
Lemma D_1b61c : decode_any W_1b61c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b620 : bv 32 := 0x005502b3.
Lemma F_1b620 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6f8 : word) = Some W_1b620.
Proof. vm_refl. Qed.
Lemma D_1b620 : decode_any W_1b620 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b624 : bv 32 := 0x0002a283.
Lemma F_1b624 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b6fc : word) = Some W_1b624.
Proof. vm_refl. Qed.
Lemma D_1b624 : decode_any W_1b624 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b628 : bv 32 := 0x0087571b.
Lemma F_1b628 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b700 : word) = Some W_1b628.
Proof. vm_refl. Qed.
Lemma D_1b628 : decode_any W_1b628 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b62c : bv 32 := 0x00574733.
Lemma F_1b62c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b704 : word) = Some W_1b62c.
Proof. vm_refl. Qed.
Lemma D_1b62c : decode_any W_1b62c = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b630 : bv 32 := 0x0ff77293.
Lemma F_1b630 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b708 : word) = Some W_1b630.
Proof. vm_refl. Qed.
Lemma D_1b630 : decode_any W_1b630 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b634 : bv 32 := 0x00229293.
Lemma F_1b634 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b70c : word) = Some W_1b634.
Proof. vm_refl. Qed.
Lemma D_1b634 : decode_any W_1b634 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b638 : bv 32 := 0x005502b3.
Lemma F_1b638 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b710 : word) = Some W_1b638.
Proof. vm_refl. Qed.
Lemma D_1b638 : decode_any W_1b638 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b63c : bv 32 := 0x0002a283.
Lemma F_1b63c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b714 : word) = Some W_1b63c.
Proof. vm_refl. Qed.
Lemma D_1b63c : decode_any W_1b63c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b640 : bv 32 := 0x0087571b.
Lemma F_1b640 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b718 : word) = Some W_1b640.
Proof. vm_refl. Qed.
Lemma D_1b640 : decode_any W_1b640 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b644 : bv 32 := 0x00574733.
Lemma F_1b644 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b71c : word) = Some W_1b644.
Proof. vm_refl. Qed.
Lemma D_1b644 : decode_any W_1b644 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b648 : bv 32 := 0x0ff77293.
Lemma F_1b648 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b720 : word) = Some W_1b648.
Proof. vm_refl. Qed.
Lemma D_1b648 : decode_any W_1b648 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b64c : bv 32 := 0x00229293.
Lemma F_1b64c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b724 : word) = Some W_1b64c.
Proof. vm_refl. Qed.
Lemma D_1b64c : decode_any W_1b64c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b650 : bv 32 := 0x005502b3.
Lemma F_1b650 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b728 : word) = Some W_1b650.
Proof. vm_refl. Qed.
Lemma D_1b650 : decode_any W_1b650 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b654 : bv 32 := 0x0002a283.
Lemma F_1b654 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b72c : word) = Some W_1b654.
Proof. vm_refl. Qed.
Lemma D_1b654 : decode_any W_1b654 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b658 : bv 32 := 0x01c8c8b3.
Lemma F_1b658 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b730 : word) = Some W_1b658.
Proof. vm_refl. Qed.
Lemma D_1b658 : decode_any W_1b658 = Some (Op ALU_XOR 17 17 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b65c : bv 32 := 0x0087571b.
Lemma F_1b65c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b734 : word) = Some W_1b65c.
Proof. vm_refl. Qed.
Lemma D_1b65c : decode_any W_1b65c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b660 : bv 32 := 0x00e8c733.
Lemma F_1b660 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b738 : word) = Some W_1b660.
Proof. vm_refl. Qed.
Lemma D_1b660 : decode_any W_1b660 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b664 : bv 32 := 0x00e2c733.
Lemma F_1b664 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b73c : word) = Some W_1b664.
Proof. vm_refl. Qed.
Lemma D_1b664 : decode_any W_1b664 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b668 : bv 32 := 0x0ff77893.
Lemma F_1b668 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b740 : word) = Some W_1b668.
Proof. vm_refl. Qed.
Lemma D_1b668 : decode_any W_1b668 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b66c : bv 32 := 0x00289893.
Lemma F_1b66c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b744 : word) = Some W_1b66c.
Proof. vm_refl. Qed.
Lemma D_1b66c : decode_any W_1b66c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b670 : bv 32 := 0x011508b3.
Lemma F_1b670 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b748 : word) = Some W_1b670.
Proof. vm_refl. Qed.
Lemma D_1b670 : decode_any W_1b670 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b674 : bv 32 := 0x0008a883.
Lemma F_1b674 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b74c : word) = Some W_1b674.
Proof. vm_refl. Qed.
Lemma D_1b674 : decode_any W_1b674 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b678 : bv 32 := 0x0087571b.
Lemma F_1b678 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b750 : word) = Some W_1b678.
Proof. vm_refl. Qed.
Lemma D_1b678 : decode_any W_1b678 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b67c : bv 32 := 0x01174733.
Lemma F_1b67c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b754 : word) = Some W_1b67c.
Proof. vm_refl. Qed.
Lemma D_1b67c : decode_any W_1b67c = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b680 : bv 32 := 0x0ff77893.
Lemma F_1b680 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b758 : word) = Some W_1b680.
Proof. vm_refl. Qed.
Lemma D_1b680 : decode_any W_1b680 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b684 : bv 32 := 0x00289893.
Lemma F_1b684 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b75c : word) = Some W_1b684.
Proof. vm_refl. Qed.
Lemma D_1b684 : decode_any W_1b684 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b688 : bv 32 := 0x011508b3.
Lemma F_1b688 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b760 : word) = Some W_1b688.
Proof. vm_refl. Qed.
Lemma D_1b688 : decode_any W_1b688 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b68c : bv 32 := 0x0008a883.
Lemma F_1b68c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b764 : word) = Some W_1b68c.
Proof. vm_refl. Qed.
Lemma D_1b68c : decode_any W_1b68c = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b690 : bv 32 := 0x0087571b.
Lemma F_1b690 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b768 : word) = Some W_1b690.
Proof. vm_refl. Qed.
Lemma D_1b690 : decode_any W_1b690 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b694 : bv 32 := 0x01174733.
Lemma F_1b694 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b76c : word) = Some W_1b694.
Proof. vm_refl. Qed.
Lemma D_1b694 : decode_any W_1b694 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b698 : bv 32 := 0x0ff77893.
Lemma F_1b698 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b770 : word) = Some W_1b698.
Proof. vm_refl. Qed.
Lemma D_1b698 : decode_any W_1b698 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b69c : bv 32 := 0x00289893.
Lemma F_1b69c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b774 : word) = Some W_1b69c.
Proof. vm_refl. Qed.
Lemma D_1b69c : decode_any W_1b69c = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6a0 : bv 32 := 0x011508b3.
Lemma F_1b6a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b778 : word) = Some W_1b6a0.
Proof. vm_refl. Qed.
Lemma D_1b6a0 : decode_any W_1b6a0 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6a4 : bv 32 := 0x0008a883.
Lemma F_1b6a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b77c : word) = Some W_1b6a4.
Proof. vm_refl. Qed.
Lemma D_1b6a4 : decode_any W_1b6a4 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6a8 : bv 32 := 0x0087571b.
Lemma F_1b6a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b780 : word) = Some W_1b6a8.
Proof. vm_refl. Qed.
Lemma D_1b6a8 : decode_any W_1b6a8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6ac : bv 32 := 0x01174733.
Lemma F_1b6ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b784 : word) = Some W_1b6ac.
Proof. vm_refl. Qed.
Lemma D_1b6ac : decode_any W_1b6ac = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6b0 : bv 32 := 0x0ff77893.
Lemma F_1b6b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b788 : word) = Some W_1b6b0.
Proof. vm_refl. Qed.
Lemma D_1b6b0 : decode_any W_1b6b0 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6b4 : bv 32 := 0x00289893.
Lemma F_1b6b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b78c : word) = Some W_1b6b4.
Proof. vm_refl. Qed.
Lemma D_1b6b4 : decode_any W_1b6b4 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6b8 : bv 32 := 0x011508b3.
Lemma F_1b6b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b790 : word) = Some W_1b6b8.
Proof. vm_refl. Qed.
Lemma D_1b6b8 : decode_any W_1b6b8 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6bc : bv 32 := 0x0008a883.
Lemma F_1b6bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b794 : word) = Some W_1b6bc.
Proof. vm_refl. Qed.
Lemma D_1b6bc : decode_any W_1b6bc = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6c0 : bv 32 := 0x01d84833.
Lemma F_1b6c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b798 : word) = Some W_1b6c0.
Proof. vm_refl. Qed.
Lemma D_1b6c0 : decode_any W_1b6c0 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6c4 : bv 32 := 0x0087571b.
Lemma F_1b6c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b79c : word) = Some W_1b6c4.
Proof. vm_refl. Qed.
Lemma D_1b6c4 : decode_any W_1b6c4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6c8 : bv 32 := 0x00e84733.
Lemma F_1b6c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7a0 : word) = Some W_1b6c8.
Proof. vm_refl. Qed.
Lemma D_1b6c8 : decode_any W_1b6c8 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6cc : bv 32 := 0x00e8c733.
Lemma F_1b6cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7a4 : word) = Some W_1b6cc.
Proof. vm_refl. Qed.
Lemma D_1b6cc : decode_any W_1b6cc = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6d0 : bv 32 := 0x0ff77813.
Lemma F_1b6d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7a8 : word) = Some W_1b6d0.
Proof. vm_refl. Qed.
Lemma D_1b6d0 : decode_any W_1b6d0 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6d4 : bv 32 := 0x00281813.
Lemma F_1b6d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7ac : word) = Some W_1b6d4.
Proof. vm_refl. Qed.
Lemma D_1b6d4 : decode_any W_1b6d4 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6d8 : bv 32 := 0x01050833.
Lemma F_1b6d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7b0 : word) = Some W_1b6d8.
Proof. vm_refl. Qed.
Lemma D_1b6d8 : decode_any W_1b6d8 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6dc : bv 32 := 0x00082803.
Lemma F_1b6dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7b4 : word) = Some W_1b6dc.
Proof. vm_refl. Qed.
Lemma D_1b6dc : decode_any W_1b6dc = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6e0 : bv 32 := 0x0087571b.
Lemma F_1b6e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7b8 : word) = Some W_1b6e0.
Proof. vm_refl. Qed.
Lemma D_1b6e0 : decode_any W_1b6e0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6e4 : bv 32 := 0x01074733.
Lemma F_1b6e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7bc : word) = Some W_1b6e4.
Proof. vm_refl. Qed.
Lemma D_1b6e4 : decode_any W_1b6e4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6e8 : bv 32 := 0x0ff77813.
Lemma F_1b6e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7c0 : word) = Some W_1b6e8.
Proof. vm_refl. Qed.
Lemma D_1b6e8 : decode_any W_1b6e8 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6ec : bv 32 := 0x00281813.
Lemma F_1b6ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7c4 : word) = Some W_1b6ec.
Proof. vm_refl. Qed.
Lemma D_1b6ec : decode_any W_1b6ec = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6f0 : bv 32 := 0x01050833.
Lemma F_1b6f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7c8 : word) = Some W_1b6f0.
Proof. vm_refl. Qed.
Lemma D_1b6f0 : decode_any W_1b6f0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6f4 : bv 32 := 0x00082803.
Lemma F_1b6f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7cc : word) = Some W_1b6f4.
Proof. vm_refl. Qed.
Lemma D_1b6f4 : decode_any W_1b6f4 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6f8 : bv 32 := 0x0087571b.
Lemma F_1b6f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7d0 : word) = Some W_1b6f8.
Proof. vm_refl. Qed.
Lemma D_1b6f8 : decode_any W_1b6f8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b6fc : bv 32 := 0x01074733.
Lemma F_1b6fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7d4 : word) = Some W_1b6fc.
Proof. vm_refl. Qed.
Lemma D_1b6fc : decode_any W_1b6fc = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b700 : bv 32 := 0x0ff77813.
Lemma F_1b700 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7d8 : word) = Some W_1b700.
Proof. vm_refl. Qed.
Lemma D_1b700 : decode_any W_1b700 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b704 : bv 32 := 0x00281813.
Lemma F_1b704 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7dc : word) = Some W_1b704.
Proof. vm_refl. Qed.
Lemma D_1b704 : decode_any W_1b704 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b708 : bv 32 := 0x01050833.
Lemma F_1b708 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7e0 : word) = Some W_1b708.
Proof. vm_refl. Qed.
Lemma D_1b708 : decode_any W_1b708 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b70c : bv 32 := 0x00082803.
Lemma F_1b70c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7e4 : word) = Some W_1b70c.
Proof. vm_refl. Qed.
Lemma D_1b70c : decode_any W_1b70c = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b710 : bv 32 := 0x0105a883.
Lemma F_1b710 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7e8 : word) = Some W_1b710.
Proof. vm_refl. Qed.
Lemma D_1b710 : decode_any W_1b710 = Some (Load SZ4 true 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b714 : bv 32 := 0x0087571b.
Lemma F_1b714 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7ec : word) = Some W_1b714.
Proof. vm_refl. Qed.
Lemma D_1b714 : decode_any W_1b714 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b718 : bv 32 := 0x01074733.
Lemma F_1b718 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7f0 : word) = Some W_1b718.
Proof. vm_refl. Qed.
Lemma D_1b718 : decode_any W_1b718 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b71c : bv 32 := 0x0ff77813.
Lemma F_1b71c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7f4 : word) = Some W_1b71c.
Proof. vm_refl. Qed.
Lemma D_1b71c : decode_any W_1b71c = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b720 : bv 32 := 0x00281813.
Lemma F_1b720 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7f8 : word) = Some W_1b720.
Proof. vm_refl. Qed.
Lemma D_1b720 : decode_any W_1b720 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b724 : bv 32 := 0x01050833.
Lemma F_1b724 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b7fc : word) = Some W_1b724.
Proof. vm_refl. Qed.
Lemma D_1b724 : decode_any W_1b724 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b728 : bv 32 := 0x00082803.
Lemma F_1b728 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b800 : word) = Some W_1b728.
Proof. vm_refl. Qed.
Lemma D_1b728 : decode_any W_1b728 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b72c : bv 32 := 0x0117c7b3.
Lemma F_1b72c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b804 : word) = Some W_1b72c.
Proof. vm_refl. Qed.
Lemma D_1b72c : decode_any W_1b72c = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b730 : bv 32 := 0x0087571b.
Lemma F_1b730 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b808 : word) = Some W_1b730.
Proof. vm_refl. Qed.
Lemma D_1b730 : decode_any W_1b730 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b734 : bv 32 := 0x00e7c733.
Lemma F_1b734 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b80c : word) = Some W_1b734.
Proof. vm_refl. Qed.
Lemma D_1b734 : decode_any W_1b734 = Some (Op ALU_XOR 14 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b738 : bv 32 := 0x00e84733.
Lemma F_1b738 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b810 : word) = Some W_1b738.
Proof. vm_refl. Qed.
Lemma D_1b738 : decode_any W_1b738 = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b73c : bv 32 := 0x0ff77793.
Lemma F_1b73c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b814 : word) = Some W_1b73c.
Proof. vm_refl. Qed.
Lemma D_1b73c : decode_any W_1b73c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b740 : bv 32 := 0x00279793.
Lemma F_1b740 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b818 : word) = Some W_1b740.
Proof. vm_refl. Qed.
Lemma D_1b740 : decode_any W_1b740 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b744 : bv 32 := 0x00f507b3.
Lemma F_1b744 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b81c : word) = Some W_1b744.
Proof. vm_refl. Qed.
Lemma D_1b744 : decode_any W_1b744 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b748 : bv 32 := 0x0007a783.
Lemma F_1b748 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b820 : word) = Some W_1b748.
Proof. vm_refl. Qed.
Lemma D_1b748 : decode_any W_1b748 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b74c : bv 32 := 0x0087571b.
Lemma F_1b74c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b824 : word) = Some W_1b74c.
Proof. vm_refl. Qed.
Lemma D_1b74c : decode_any W_1b74c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b750 : bv 32 := 0x00f74733.
Lemma F_1b750 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b828 : word) = Some W_1b750.
Proof. vm_refl. Qed.
Lemma D_1b750 : decode_any W_1b750 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b754 : bv 32 := 0x0ff77793.
Lemma F_1b754 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b82c : word) = Some W_1b754.
Proof. vm_refl. Qed.
Lemma D_1b754 : decode_any W_1b754 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b758 : bv 32 := 0x00279793.
Lemma F_1b758 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b830 : word) = Some W_1b758.
Proof. vm_refl. Qed.
Lemma D_1b758 : decode_any W_1b758 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b75c : bv 32 := 0x00f507b3.
Lemma F_1b75c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b834 : word) = Some W_1b75c.
Proof. vm_refl. Qed.
Lemma D_1b75c : decode_any W_1b75c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b760 : bv 32 := 0x0007a783.
Lemma F_1b760 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b838 : word) = Some W_1b760.
Proof. vm_refl. Qed.
Lemma D_1b760 : decode_any W_1b760 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b764 : bv 32 := 0x0087571b.
Lemma F_1b764 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b83c : word) = Some W_1b764.
Proof. vm_refl. Qed.
Lemma D_1b764 : decode_any W_1b764 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b768 : bv 32 := 0x00f74733.
Lemma F_1b768 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b840 : word) = Some W_1b768.
Proof. vm_refl. Qed.
Lemma D_1b768 : decode_any W_1b768 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b76c : bv 32 := 0x0ff77793.
Lemma F_1b76c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b844 : word) = Some W_1b76c.
Proof. vm_refl. Qed.
Lemma D_1b76c : decode_any W_1b76c = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b770 : bv 32 := 0x00279793.
Lemma F_1b770 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b848 : word) = Some W_1b770.
Proof. vm_refl. Qed.
Lemma D_1b770 : decode_any W_1b770 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b774 : bv 32 := 0x00f507b3.
Lemma F_1b774 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b84c : word) = Some W_1b774.
Proof. vm_refl. Qed.
Lemma D_1b774 : decode_any W_1b774 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b778 : bv 32 := 0x0007a783.
Lemma F_1b778 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b850 : word) = Some W_1b778.
Proof. vm_refl. Qed.
Lemma D_1b778 : decode_any W_1b778 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b77c : bv 32 := 0x0087571b.
Lemma F_1b77c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b854 : word) = Some W_1b77c.
Proof. vm_refl. Qed.
Lemma D_1b77c : decode_any W_1b77c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b780 : bv 32 := 0x00f74733.
Lemma F_1b780 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b858 : word) = Some W_1b780.
Proof. vm_refl. Qed.
Lemma D_1b780 : decode_any W_1b780 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b784 : bv 32 := 0x0ff77793.
Lemma F_1b784 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b85c : word) = Some W_1b784.
Proof. vm_refl. Qed.
Lemma D_1b784 : decode_any W_1b784 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b788 : bv 32 := 0x00279793.
Lemma F_1b788 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b860 : word) = Some W_1b788.
Proof. vm_refl. Qed.
Lemma D_1b788 : decode_any W_1b788 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b78c : bv 32 := 0x00f507b3.
Lemma F_1b78c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b864 : word) = Some W_1b78c.
Proof. vm_refl. Qed.
Lemma D_1b78c : decode_any W_1b78c = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b790 : bv 32 := 0x0007e783.
Lemma F_1b790 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b868 : word) = Some W_1b790.
Proof. vm_refl. Qed.
Lemma D_1b790 : decode_any W_1b790 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b794 : bv 32 := 0x00c68633.
Lemma F_1b794 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b86c : word) = Some W_1b794.
Proof. vm_refl. Qed.
Lemma D_1b794 : decode_any W_1b794 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b798 : bv 32 := 0x0087571b.
Lemma F_1b798 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b870 : word) = Some W_1b798.
Proof. vm_refl. Qed.
Lemma D_1b798 : decode_any W_1b798 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b79c : bv 32 := 0x00f74733.
Lemma F_1b79c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b874 : word) = Some W_1b79c.
Proof. vm_refl. Qed.
Lemma D_1b79c : decode_any W_1b79c = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7a0 : bv 32 := 0x01458593.
Lemma F_1b7a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b878 : word) = Some W_1b7a0.
Proof. vm_refl. Qed.
Lemma D_1b7a0 : decode_any W_1b7a0 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7a4 : bv 32 := 0x00800793.
Lemma F_1b7a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b87c : word) = Some W_1b7a4.
Proof. vm_refl. Qed.
Lemma D_1b7a4 : decode_any W_1b7a4 = Some (OpImm ALU_ADD 15 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7a8 : bv 32 := 0xfff00693.
Lemma F_1b7a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b880 : word) = Some W_1b7a8.
Proof. vm_refl. Qed.
Lemma D_1b7a8 : decode_any W_1b7a8 = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7ac : bv 32 := 0x10f66a63.
Lemma F_1b7ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b884 : word) = Some W_1b7ac.
Proof. vm_refl. Qed.
Lemma D_1b7ac : decode_any W_1b7ac = Some (Branch BC_LTU 12 15 276, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7b0 : bv 32 := 0x00700793.
Lemma F_1b7b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b888 : word) = Some W_1b7b0.
Proof. vm_refl. Qed.
Lemma D_1b7b0 : decode_any W_1b7b0 = Some (OpImm ALU_ADD 15 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7b4 : bv 32 := 0x0005c803.
Lemma F_1b7b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b88c : word) = Some W_1b7b4.
Proof. vm_refl. Qed.
Lemma D_1b7b4 : decode_any W_1b7b4 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7b8 : bv 32 := 0x0015c883.
Lemma F_1b7b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b890 : word) = Some W_1b7b8.
Proof. vm_refl. Qed.
Lemma D_1b7b8 : decode_any W_1b7b8 = Some (Load SZ1 false 17 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7bc : bv 32 := 0x0025c283.
Lemma F_1b7bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b894 : word) = Some W_1b7bc.
Proof. vm_refl. Qed.
Lemma D_1b7bc : decode_any W_1b7bc = Some (Load SZ1 false 5 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7c0 : bv 32 := 0x0035c303.
Lemma F_1b7c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b898 : word) = Some W_1b7c0.
Proof. vm_refl. Qed.
Lemma D_1b7c0 : decode_any W_1b7c0 = Some (Load SZ1 false 6 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7c4 : bv 32 := 0x00e84833.
Lemma F_1b7c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b89c : word) = Some W_1b7c4.
Proof. vm_refl. Qed.
Lemma D_1b7c4 : decode_any W_1b7c4 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7c8 : bv 32 := 0x0ff87813.
Lemma F_1b7c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8a0 : word) = Some W_1b7c8.
Proof. vm_refl. Qed.
Lemma D_1b7c8 : decode_any W_1b7c8 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7cc : bv 32 := 0x00281813.
Lemma F_1b7cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8a4 : word) = Some W_1b7cc.
Proof. vm_refl. Qed.
Lemma D_1b7cc : decode_any W_1b7cc = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7d0 : bv 32 := 0x01050833.
Lemma F_1b7d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8a8 : word) = Some W_1b7d0.
Proof. vm_refl. Qed.
Lemma D_1b7d0 : decode_any W_1b7d0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7d4 : bv 32 := 0x00086803.
Lemma F_1b7d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8ac : word) = Some W_1b7d4.
Proof. vm_refl. Qed.
Lemma D_1b7d4 : decode_any W_1b7d4 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7d8 : bv 32 := 0x00875713.
Lemma F_1b7d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8b0 : word) = Some W_1b7d8.
Proof. vm_refl. Qed.
Lemma D_1b7d8 : decode_any W_1b7d8 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7dc : bv 32 := 0x01074733.
Lemma F_1b7dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8b4 : word) = Some W_1b7dc.
Proof. vm_refl. Qed.
Lemma D_1b7dc : decode_any W_1b7dc = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7e0 : bv 32 := 0x00e8c833.
Lemma F_1b7e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8b8 : word) = Some W_1b7e0.
Proof. vm_refl. Qed.
Lemma D_1b7e0 : decode_any W_1b7e0 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7e4 : bv 32 := 0x0ff87813.
Lemma F_1b7e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8bc : word) = Some W_1b7e4.
Proof. vm_refl. Qed.
Lemma D_1b7e4 : decode_any W_1b7e4 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7e8 : bv 32 := 0x00281813.
Lemma F_1b7e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8c0 : word) = Some W_1b7e8.
Proof. vm_refl. Qed.
Lemma D_1b7e8 : decode_any W_1b7e8 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7ec : bv 32 := 0x01050833.
Lemma F_1b7ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8c4 : word) = Some W_1b7ec.
Proof. vm_refl. Qed.
Lemma D_1b7ec : decode_any W_1b7ec = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7f0 : bv 32 := 0x00086803.
Lemma F_1b7f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8c8 : word) = Some W_1b7f0.
Proof. vm_refl. Qed.
Lemma D_1b7f0 : decode_any W_1b7f0 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7f4 : bv 32 := 0x00875713.
Lemma F_1b7f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8cc : word) = Some W_1b7f4.
Proof. vm_refl. Qed.
Lemma D_1b7f4 : decode_any W_1b7f4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7f8 : bv 32 := 0x01074733.
Lemma F_1b7f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8d0 : word) = Some W_1b7f8.
Proof. vm_refl. Qed.
Lemma D_1b7f8 : decode_any W_1b7f8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b7fc : bv 32 := 0x00e2c833.
Lemma F_1b7fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8d4 : word) = Some W_1b7fc.
Proof. vm_refl. Qed.
Lemma D_1b7fc : decode_any W_1b7fc = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b800 : bv 32 := 0x0ff87813.
Lemma F_1b800 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8d8 : word) = Some W_1b800.
Proof. vm_refl. Qed.
Lemma D_1b800 : decode_any W_1b800 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b804 : bv 32 := 0x00281813.
Lemma F_1b804 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8dc : word) = Some W_1b804.
Proof. vm_refl. Qed.
Lemma D_1b804 : decode_any W_1b804 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b808 : bv 32 := 0x01050833.
Lemma F_1b808 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8e0 : word) = Some W_1b808.
Proof. vm_refl. Qed.
Lemma D_1b808 : decode_any W_1b808 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b80c : bv 32 := 0x00086803.
Lemma F_1b80c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8e4 : word) = Some W_1b80c.
Proof. vm_refl. Qed.
Lemma D_1b80c : decode_any W_1b80c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b810 : bv 32 := 0x00875713.
Lemma F_1b810 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8e8 : word) = Some W_1b810.
Proof. vm_refl. Qed.
Lemma D_1b810 : decode_any W_1b810 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b814 : bv 32 := 0x01074733.
Lemma F_1b814 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8ec : word) = Some W_1b814.
Proof. vm_refl. Qed.
Lemma D_1b814 : decode_any W_1b814 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b818 : bv 32 := 0x00e34833.
Lemma F_1b818 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8f0 : word) = Some W_1b818.
Proof. vm_refl. Qed.
Lemma D_1b818 : decode_any W_1b818 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b81c : bv 32 := 0x0ff87813.
Lemma F_1b81c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8f4 : word) = Some W_1b81c.
Proof. vm_refl. Qed.
Lemma D_1b81c : decode_any W_1b81c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b820 : bv 32 := 0x00281813.
Lemma F_1b820 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8f8 : word) = Some W_1b820.
Proof. vm_refl. Qed.
Lemma D_1b820 : decode_any W_1b820 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b824 : bv 32 := 0x01050833.
Lemma F_1b824 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b8fc : word) = Some W_1b824.
Proof. vm_refl. Qed.
Lemma D_1b824 : decode_any W_1b824 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b828 : bv 32 := 0x00086803.
Lemma F_1b828 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b900 : word) = Some W_1b828.
Proof. vm_refl. Qed.
Lemma D_1b828 : decode_any W_1b828 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b82c : bv 32 := 0x00875713.
Lemma F_1b82c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b904 : word) = Some W_1b82c.
Proof. vm_refl. Qed.
Lemma D_1b82c : decode_any W_1b82c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b830 : bv 32 := 0x01074733.
Lemma F_1b830 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b908 : word) = Some W_1b830.
Proof. vm_refl. Qed.
Lemma D_1b830 : decode_any W_1b830 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b834 : bv 32 := 0x0045c803.
Lemma F_1b834 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b90c : word) = Some W_1b834.
Proof. vm_refl. Qed.
Lemma D_1b834 : decode_any W_1b834 = Some (Load SZ1 false 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b838 : bv 32 := 0x0055c883.
Lemma F_1b838 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b910 : word) = Some W_1b838.
Proof. vm_refl. Qed.
Lemma D_1b838 : decode_any W_1b838 = Some (Load SZ1 false 17 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b83c : bv 32 := 0x0065c283.
Lemma F_1b83c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b914 : word) = Some W_1b83c.
Proof. vm_refl. Qed.
Lemma D_1b83c : decode_any W_1b83c = Some (Load SZ1 false 5 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b840 : bv 32 := 0x0075c303.
Lemma F_1b840 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b918 : word) = Some W_1b840.
Proof. vm_refl. Qed.
Lemma D_1b840 : decode_any W_1b840 = Some (Load SZ1 false 6 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b844 : bv 32 := 0x00e84833.
Lemma F_1b844 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b91c : word) = Some W_1b844.
Proof. vm_refl. Qed.
Lemma D_1b844 : decode_any W_1b844 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b848 : bv 32 := 0x0ff87813.
Lemma F_1b848 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b920 : word) = Some W_1b848.
Proof. vm_refl. Qed.
Lemma D_1b848 : decode_any W_1b848 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b84c : bv 32 := 0x00281813.
Lemma F_1b84c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b924 : word) = Some W_1b84c.
Proof. vm_refl. Qed.
Lemma D_1b84c : decode_any W_1b84c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b850 : bv 32 := 0x01050833.
Lemma F_1b850 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b928 : word) = Some W_1b850.
Proof. vm_refl. Qed.
Lemma D_1b850 : decode_any W_1b850 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b854 : bv 32 := 0x00086803.
Lemma F_1b854 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b92c : word) = Some W_1b854.
Proof. vm_refl. Qed.
Lemma D_1b854 : decode_any W_1b854 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b858 : bv 32 := 0x00875713.
Lemma F_1b858 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b930 : word) = Some W_1b858.
Proof. vm_refl. Qed.
Lemma D_1b858 : decode_any W_1b858 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b85c : bv 32 := 0x01074733.
Lemma F_1b85c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b934 : word) = Some W_1b85c.
Proof. vm_refl. Qed.
Lemma D_1b85c : decode_any W_1b85c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b860 : bv 32 := 0x00e8c833.
Lemma F_1b860 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b938 : word) = Some W_1b860.
Proof. vm_refl. Qed.
Lemma D_1b860 : decode_any W_1b860 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b864 : bv 32 := 0x0ff87813.
Lemma F_1b864 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b93c : word) = Some W_1b864.
Proof. vm_refl. Qed.
Lemma D_1b864 : decode_any W_1b864 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b868 : bv 32 := 0x00281813.
Lemma F_1b868 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b940 : word) = Some W_1b868.
Proof. vm_refl. Qed.
Lemma D_1b868 : decode_any W_1b868 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b86c : bv 32 := 0x01050833.
Lemma F_1b86c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b944 : word) = Some W_1b86c.
Proof. vm_refl. Qed.
Lemma D_1b86c : decode_any W_1b86c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b870 : bv 32 := 0x00086803.
Lemma F_1b870 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b948 : word) = Some W_1b870.
Proof. vm_refl. Qed.
Lemma D_1b870 : decode_any W_1b870 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b874 : bv 32 := 0x00875713.
Lemma F_1b874 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b94c : word) = Some W_1b874.
Proof. vm_refl. Qed.
Lemma D_1b874 : decode_any W_1b874 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b878 : bv 32 := 0x01074733.
Lemma F_1b878 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b950 : word) = Some W_1b878.
Proof. vm_refl. Qed.
Lemma D_1b878 : decode_any W_1b878 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b87c : bv 32 := 0x00e2c833.
Lemma F_1b87c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b954 : word) = Some W_1b87c.
Proof. vm_refl. Qed.
Lemma D_1b87c : decode_any W_1b87c = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b880 : bv 32 := 0x0ff87813.
Lemma F_1b880 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b958 : word) = Some W_1b880.
Proof. vm_refl. Qed.
Lemma D_1b880 : decode_any W_1b880 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b884 : bv 32 := 0x00281813.
Lemma F_1b884 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b95c : word) = Some W_1b884.
Proof. vm_refl. Qed.
Lemma D_1b884 : decode_any W_1b884 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b888 : bv 32 := 0x01050833.
Lemma F_1b888 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b960 : word) = Some W_1b888.
Proof. vm_refl. Qed.
Lemma D_1b888 : decode_any W_1b888 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b88c : bv 32 := 0x00086803.
Lemma F_1b88c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b964 : word) = Some W_1b88c.
Proof. vm_refl. Qed.
Lemma D_1b88c : decode_any W_1b88c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b890 : bv 32 := 0x00875713.
Lemma F_1b890 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b968 : word) = Some W_1b890.
Proof. vm_refl. Qed.
Lemma D_1b890 : decode_any W_1b890 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b894 : bv 32 := 0x01074733.
Lemma F_1b894 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b96c : word) = Some W_1b894.
Proof. vm_refl. Qed.
Lemma D_1b894 : decode_any W_1b894 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b898 : bv 32 := 0x00e34833.
Lemma F_1b898 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b970 : word) = Some W_1b898.
Proof. vm_refl. Qed.
Lemma D_1b898 : decode_any W_1b898 = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b89c : bv 32 := 0x0ff87813.
Lemma F_1b89c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b974 : word) = Some W_1b89c.
Proof. vm_refl. Qed.
Lemma D_1b89c : decode_any W_1b89c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8a0 : bv 32 := 0x00281813.
Lemma F_1b8a0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b978 : word) = Some W_1b8a0.
Proof. vm_refl. Qed.
Lemma D_1b8a0 : decode_any W_1b8a0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8a4 : bv 32 := 0x01050833.
Lemma F_1b8a4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b97c : word) = Some W_1b8a4.
Proof. vm_refl. Qed.
Lemma D_1b8a4 : decode_any W_1b8a4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8a8 : bv 32 := 0x00086803.
Lemma F_1b8a8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b980 : word) = Some W_1b8a8.
Proof. vm_refl. Qed.
Lemma D_1b8a8 : decode_any W_1b8a8 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8ac : bv 32 := 0xff860613.
Lemma F_1b8ac : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b984 : word) = Some W_1b8ac.
Proof. vm_refl. Qed.
Lemma D_1b8ac : decode_any W_1b8ac = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8b0 : bv 32 := 0x00875713.
Lemma F_1b8b0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b988 : word) = Some W_1b8b0.
Proof. vm_refl. Qed.
Lemma D_1b8b0 : decode_any W_1b8b0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8b4 : bv 32 := 0x00858593.
Lemma F_1b8b4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b98c : word) = Some W_1b8b4.
Proof. vm_refl. Qed.
Lemma D_1b8b4 : decode_any W_1b8b4 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8b8 : bv 32 := 0x01074733.
Lemma F_1b8b8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b990 : word) = Some W_1b8b8.
Proof. vm_refl. Qed.
Lemma D_1b8b8 : decode_any W_1b8b8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8bc : bv 32 := 0xeec7ece3.
Lemma F_1b8bc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b994 : word) = Some W_1b8bc.
Proof. vm_refl. Qed.
Lemma D_1b8bc : decode_any W_1b8bc = Some (Branch BC_LTU 15 12 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8c0 : bv 32 := 0x0206d693.
Lemma F_1b8c0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b998 : word) = Some W_1b8c0.
Proof. vm_refl. Qed.
Lemma D_1b8c0 : decode_any W_1b8c0 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8c4 : bv 32 := 0x02060a63.
Lemma F_1b8c4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b99c : word) = Some W_1b8c4.
Proof. vm_refl. Qed.
Lemma D_1b8c4 : decode_any W_1b8c4 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8c8 : bv 32 := 0x00c58633.
Lemma F_1b8c8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9a0 : word) = Some W_1b8c8.
Proof. vm_refl. Qed.
Lemma D_1b8c8 : decode_any W_1b8c8 = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8cc : bv 32 := 0x0005c783.
Lemma F_1b8cc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9a4 : word) = Some W_1b8cc.
Proof. vm_refl. Qed.
Lemma D_1b8cc : decode_any W_1b8cc = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8d0 : bv 32 := 0x00e7c7b3.
Lemma F_1b8d0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9a8 : word) = Some W_1b8d0.
Proof. vm_refl. Qed.
Lemma D_1b8d0 : decode_any W_1b8d0 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8d4 : bv 32 := 0x0ff7f793.
Lemma F_1b8d4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9ac : word) = Some W_1b8d4.
Proof. vm_refl. Qed.
Lemma D_1b8d4 : decode_any W_1b8d4 = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8d8 : bv 32 := 0x00279793.
Lemma F_1b8d8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9b0 : word) = Some W_1b8d8.
Proof. vm_refl. Qed.
Lemma D_1b8d8 : decode_any W_1b8d8 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8dc : bv 32 := 0x00f507b3.
Lemma F_1b8dc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9b4 : word) = Some W_1b8dc.
Proof. vm_refl. Qed.
Lemma D_1b8dc : decode_any W_1b8dc = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8e0 : bv 32 := 0x0007e783.
Lemma F_1b8e0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9b8 : word) = Some W_1b8e0.
Proof. vm_refl. Qed.
Lemma D_1b8e0 : decode_any W_1b8e0 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8e4 : bv 32 := 0x00875713.
Lemma F_1b8e4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9bc : word) = Some W_1b8e4.
Proof. vm_refl. Qed.
Lemma D_1b8e4 : decode_any W_1b8e4 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8e8 : bv 32 := 0x00158813.
Lemma F_1b8e8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9c0 : word) = Some W_1b8e8.
Proof. vm_refl. Qed.
Lemma D_1b8e8 : decode_any W_1b8e8 = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8ec : bv 32 := 0x00f74733.
Lemma F_1b8ec : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9c4 : word) = Some W_1b8ec.
Proof. vm_refl. Qed.
Lemma D_1b8ec : decode_any W_1b8ec = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8f0 : bv 32 := 0x00080593.
Lemma F_1b8f0 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9c8 : word) = Some W_1b8f0.
Proof. vm_refl. Qed.
Lemma D_1b8f0 : decode_any W_1b8f0 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8f4 : bv 32 := 0xfcc81ce3.
Lemma F_1b8f4 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9cc : word) = Some W_1b8f4.
Proof. vm_refl. Qed.
Lemma D_1b8f4 : decode_any W_1b8f4 = Some (Branch BC_NE 16 12 8152, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8f8 : bv 32 := 0x00d74533.
Lemma F_1b8f8 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9d0 : word) = Some W_1b8f8.
Proof. vm_refl. Qed.
Lemma D_1b8f8 : decode_any W_1b8f8 = Some (Op ALU_XOR 10 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b8fc : bv 32 := 0x04813403.
Lemma F_1b8fc : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9d4 : word) = Some W_1b8fc.
Proof. vm_refl. Qed.
Lemma D_1b8fc : decode_any W_1b8fc = Some (Load SZ8 true 8 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b900 : bv 32 := 0x04013483.
Lemma F_1b900 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9d8 : word) = Some W_1b900.
Proof. vm_refl. Qed.
Lemma D_1b900 : decode_any W_1b900 = Some (Load SZ8 true 9 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b904 : bv 32 := 0x03813903.
Lemma F_1b904 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9dc : word) = Some W_1b904.
Proof. vm_refl. Qed.
Lemma D_1b904 : decode_any W_1b904 = Some (Load SZ8 true 18 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b908 : bv 32 := 0x03013983.
Lemma F_1b908 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9e0 : word) = Some W_1b908.
Proof. vm_refl. Qed.
Lemma D_1b908 : decode_any W_1b908 = Some (Load SZ8 true 19 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b90c : bv 32 := 0x02813a03.
Lemma F_1b90c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9e4 : word) = Some W_1b90c.
Proof. vm_refl. Qed.
Lemma D_1b90c : decode_any W_1b90c = Some (Load SZ8 true 20 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b910 : bv 32 := 0x02013a83.
Lemma F_1b910 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9e8 : word) = Some W_1b910.
Proof. vm_refl. Qed.
Lemma D_1b910 : decode_any W_1b910 = Some (Load SZ8 true 21 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b914 : bv 32 := 0x01813b03.
Lemma F_1b914 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9ec : word) = Some W_1b914.
Proof. vm_refl. Qed.
Lemma D_1b914 : decode_any W_1b914 = Some (Load SZ8 true 22 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b918 : bv 32 := 0x01013b83.
Lemma F_1b918 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9f0 : word) = Some W_1b918.
Proof. vm_refl. Qed.
Lemma D_1b918 : decode_any W_1b918 = Some (Load SZ8 true 23 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b91c : bv 32 := 0x00813c03.
Lemma F_1b91c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9f4 : word) = Some W_1b91c.
Proof. vm_refl. Qed.
Lemma D_1b91c : decode_any W_1b91c = Some (Load SZ8 true 24 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b920 : bv 32 := 0x05010113.
Lemma F_1b920 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9f8 : word) = Some W_1b920.
Proof. vm_refl. Qed.
Lemma D_1b920 : decode_any W_1b920 = Some (OpImm ALU_ADD 2 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b924 : bv 32 := 0x00008067.
Lemma F_1b924 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1b9fc : word) = Some W_1b924.
Proof. vm_refl. Qed.
Lemma D_1b924 : decode_any W_1b924 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b928 : bv 32 := 0x02061613.
Lemma F_1b928 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1ba00 : word) = Some W_1b928.
Proof. vm_refl. Qed.
Lemma D_1b928 : decode_any W_1b928 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b92c : bv 32 := 0x02065613.
Lemma F_1b92c : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1ba04 : word) = Some W_1b92c.
Proof. vm_refl. Qed.
Lemma D_1b92c : decode_any W_1b92c = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1b930 : bv 32 := 0x995ff06f.
Lemma F_1b930 : fetch_word SrcO_zlib_compress_roundtrip_full_fuzzer_repro.M.loaded_segments (0x1ba08 : word) = Some W_1b930.
Proof. vm_refl. Qed.
Lemma D_1b930 : decode_any W_1b930 = Some (Jal 0 2095508, 4%Z).
Proof. vm_refl. Qed.
