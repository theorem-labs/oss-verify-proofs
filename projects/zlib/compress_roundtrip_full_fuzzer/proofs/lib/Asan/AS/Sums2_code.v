(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/AS/Sums2_code.v, SHA-256
   efd493c25cceade32d8135225e0eb261695e340ca0a9cd50a1fbb50f9a1e42dc; one text for this file and
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_ubsan_agrees/AS/Sums2_code.v, SHA-256
   efd493c25cceade32d8135225e0eb261695e340ca0a9cd50a1fbb50f9a1e42dc; only its place in the library is new *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Definition W_64e10 : bv 32 := 0x06060663.
Lemma D_64e10 : decode_any W_64e10 = Some (Branch BC_EQ 12 0 108, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e14 : bv 32 := 0x00000693.
Lemma D_64e14 : decode_any W_64e14 = Some (OpImm ALU_ADD 13 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e18 : bv 32 := 0x00d58733.
Lemma D_64e18 : decode_any W_64e18 = Some (Op ALU_ADD 14 11 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e1c : bv 32 := 0x00074703.
Lemma D_64e1c : decode_any W_64e1c = Some (Load SZ1 false 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e20 : bv 32 := 0x00070c63.
Lemma D_64e20 : decode_any W_64e20 = Some (Branch BC_EQ 14 0 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e24 : bv 32 := 0x00d507b3.
Lemma D_64e24 : decode_any W_64e24 = Some (Op ALU_ADD 15 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e28 : bv 32 := 0x00168693.
Lemma D_64e28 : decode_any W_64e28 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e2c : bv 32 := 0x00e78023.
Lemma D_64e2c : decode_any W_64e2c = Some (Store SZ1 15 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e30 : bv 32 := 0xfed614e3.
Lemma D_64e30 : decode_any W_64e30 = Some (Branch BC_NE 12 13 8168, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e34 : bv 32 := 0x00060693.

Definition W_64e38 : bv 32 := 0x00d505b3.
Lemma D_64e38 : decode_any W_64e38 = Some (Op ALU_ADD 11 10 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e3c : bv 32 := 0x40d6073b.
Lemma D_64e3c : decode_any W_64e3c = Some (Op32 ALU_SUB 14 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e40 : bv 32 := 0x00b76733.
Lemma D_64e40 : decode_any W_64e40 = Some (Op ALU_OR 14 14 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e44 : bv 32 := 0x00f77713.
Lemma D_64e44 : decode_any W_64e44 = Some (OpImm ALU_AND 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e48 : bv 32 := 0x00070e63.
Lemma D_64e48 : decode_any W_64e48 = Some (Branch BC_EQ 14 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e4c : bv 32 := 0x02d60863.
Lemma D_64e4c : decode_any W_64e4c = Some (Branch BC_EQ 12 13 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e50 : bv 32 := 0x00c50633.
Lemma D_64e50 : decode_any W_64e50 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e54 : bv 32 := 0x00058023.
Lemma D_64e54 : decode_any W_64e54 = Some (Store SZ1 11 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e58 : bv 32 := 0x00158593.
Lemma D_64e58 : decode_any W_64e58 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e5c : bv 32 := 0xfec59ce3.
Lemma D_64e5c : decode_any W_64e5c = Some (Branch BC_NE 11 12 8184, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e60 : bv 32 := 0x01c0006f.
Lemma D_64e60 : decode_any W_64e60 = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_64e64 : bv 32 := 0x00d60c63.

Definition W_64e68 : bv 32 := 0x00c50633.

Definition W_64e6c : bv 32 := 0x0005b023.

Definition W_64e70 : bv 32 := 0x0005b423.

Definition W_64e74 : bv 32 := 0x01058593.

Definition W_64e78 : bv 32 := 0xfec5eae3.

Definition W_64e7c : bv 32 := 0x00008067.
Lemma D_64e7c : decode_any W_64e7c = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_524f4 : bv 32 := 0x00200613.

Definition W_524f8 : bv 32 := 0x14c5ea63.

Definition W_524fc : bv 32 := 0x00100613.

Definition W_52500 : bv 32 := 0x00100693.

Definition W_52504 : bv 32 := 0x00c0006f.

Definition W_52508 : bv 32 := 0x00160613.

Definition W_5250c : bv 32 := 0x12b60c63.

Definition W_52510 : bv 32 := 0x00461713.

Definition W_52514 : bv 32 := 0x00e50733.

Definition W_52518 : bv 32 := 0x00072703.

Definition W_5251c : bv 32 := 0x00060893.

Definition W_52520 : bv 32 := 0xfff88793.

Definition W_52524 : bv 32 := 0x0017d813.

Definition W_52528 : bv 32 := 0x00481293.

Definition W_5252c : bv 32 := 0x005502b3.

Definition W_52530 : bv 32 := 0x0002a303.

Definition W_52534 : bv 32 := 0xfce37ae3.

Definition W_52538 : bv 32 := 0x0002b303.

Definition W_5253c : bv 32 := 0x00489893.

Definition W_52540 : bv 32 := 0x011508b3.

Definition W_52544 : bv 32 := 0x0048a383.

Definition W_52548 : bv 32 := 0x0068b023.

Definition W_5254c : bv 32 := 0x0082b303.

Definition W_52550 : bv 32 := 0x0088be03.

Definition W_52554 : bv 32 := 0x0068b423.

Definition W_52558 : bv 32 := 0x00e2a023.

Definition W_5255c : bv 32 := 0x0072a223.

Definition W_52560 : bv 32 := 0x01c2b423.

Definition W_52564 : bv 32 := 0x00080893.

Definition W_52568 : bv 32 := 0xfaf6ece3.

Definition W_5256c : bv 32 := 0xf9dff06f.

Definition W_52570 : bv 32 := 0x00000613.

Definition W_52574 : bv 32 := 0x00459693.

Definition W_52578 : bv 32 := 0x00d506b3.

Definition W_5257c : bv 32 := 0x0006b703.

Definition W_52580 : bv 32 := 0x0086b783.

Definition W_52584 : bv 32 := 0x00053803.

Definition W_52588 : bv 32 := 0x00853883.

Definition W_5258c : bv 32 := 0x00e53023.

Definition W_52590 : bv 32 := 0x00f53423.

Definition W_52594 : bv 32 := 0x0106b023.

Definition W_52598 : bv 32 := 0x0116b423.

Definition W_5259c : bv 32 := 0x00000693.

Definition W_525a0 : bv 32 := 0x00161793.

Definition W_525a4 : bv 32 := 0x00178813.

Definition W_525a8 : bv 32 := 0x00461713.

Definition W_525ac : bv 32 := 0x00b86a63.

Definition W_525b0 : bv 32 := 0x00278793.

Definition W_525b4 : bv 32 := 0x02b7ea63.

Definition W_525b8 : bv 32 := 0x04c69c63.

Definition W_525bc : bv 32 := 0x0880006f.

Definition W_525c0 : bv 32 := 0x00e506b3.

Definition W_525c4 : bv 32 := 0x00481893.

Definition W_525c8 : bv 32 := 0x011508b3.

Definition W_525cc : bv 32 := 0x0006a683.

Definition W_525d0 : bv 32 := 0x0008a883.

Definition W_525d4 : bv 32 := 0x0116e463.

Definition W_525d8 : bv 32 := 0x00060813.

Definition W_525dc : bv 32 := 0x00080693.

Definition W_525e0 : bv 32 := 0x00278793.

Definition W_525e4 : bv 32 := 0xfcb7fae3.

Definition W_525e8 : bv 32 := 0x00469813.

Definition W_525ec : bv 32 := 0x00479893.

Definition W_525f0 : bv 32 := 0x01050833.

Definition W_525f4 : bv 32 := 0x011508b3.

Definition W_525f8 : bv 32 := 0x00082803.

Definition W_525fc : bv 32 := 0x0008a883.

Definition W_52600 : bv 32 := 0x01186463.

Definition W_52604 : bv 32 := 0x00068793.

Definition W_52608 : bv 32 := 0x00078693.

Definition W_5260c : bv 32 := 0x02c78c63.

Definition W_52610 : bv 32 := 0x00469613.

Definition W_52614 : bv 32 := 0x00c50633.

Definition W_52618 : bv 32 := 0x00063783.

Definition W_5261c : bv 32 := 0x00e50733.

Definition W_52620 : bv 32 := 0x00073803.

Definition W_52624 : bv 32 := 0x00873883.

Definition W_52628 : bv 32 := 0x00f73023.

Definition W_5262c : bv 32 := 0x00863783.

Definition W_52630 : bv 32 := 0x00f73423.

Definition W_52634 : bv 32 := 0x01063023.

Definition W_52638 : bv 32 := 0x01163423.

Definition W_5263c : bv 32 := 0x00068613.

Definition W_52640 : bv 32 := 0xf6b6e0e3.

Definition W_52644 : bv 32 := 0xfff58593.

Definition W_52648 : bv 32 := 0xf20594e3.

Definition W_5264c : bv 32 := 0x00008067.

