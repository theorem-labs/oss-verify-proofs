(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.
Definition ENTRY : Z := addr! (AddrAUS.f_dsl_step + 0x2778).
Definition WI : Z := addr! (AddrAUS.f_dsl_step + 0x2784).
Definition BYTE : Z := addr! (AddrAUS.f_dsl_step + 0x2790).
Definition SHORT : Z := addr! (AddrAUS.f_dsl_step + 0x279c).
Definition IP : Z := addr! (AddrAUS.f_dsl_step + 0x27dc).
Definition NOTE : Z := addr! (AddrAUS.f_dsl_step + 0x339c).
Definition FMT : Z := AddrAUS.d___str__62.
Lemma entry : ENTRY=SAU_ARM_ENTRY 19. Proof. reflexivity. Qed.
Lemma mod19 : forall b0, 0 <= b0 < 256 ->
  Z.land (bv_swrap 32 (b0 - (Z.shiftr ((Z.land b0 255 * 27) mod 18446744073709551616) 9 * 19) mod 18446744073709551616)
            mod 18446744073709551616) 255 = b0 mod 19.
Proof.
  intros b0 H.
  pose proof (byte_cases (fun b => Z.land (bv_swrap 32 (b - (Z.shiftr ((Z.land b 255 * 27) mod 18446744073709551616) 9 * 19)
                                                         mod 18446744073709551616) mod 18446744073709551616) 255 =? b mod 19)
                ltac:(vm_compute; reflexivity) b0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Section Run.
Context {rc:runConstT}.
Variables (FR:bvmap 5 word) (fc:bv 32).
Lemma want (Q:machine_state->Prop) (R:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz WI) x2 x3 x4 x5 x6 x7 x8 x9
      x27 (wz 0) x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz ENTRY) fc None m (seg_rom psegsAUS)).
Proof. intro done;unfold ENTRY,WI in *;do 3 zstep;exact done. Qed.
Lemma byte_read (Q:machine_state->Prop) (R:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz BYTE) x2 x3 x4 x5 x6 x7 x8 x9
      x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz WI) fc None m (seg_rom psegsAUS)).
Proof. intro done;unfold WI,BYTE in *;do 3 zstep;exact done. Qed.
Lemma short_read (Q:machine_state->Prop) (R:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz SHORT) x2 x3 x4 x5 x6 x7 x8 x9
      x27 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u16) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz BYTE) fc None m (seg_rom psegsAUS)).
Proof. intro done;unfold BYTE,SHORT in *;do 3 zstep;exact done. Qed.
Lemma branch (Q:machine_state->Prop) (R:footprint) (pv b value:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31:word):
  0<=pv<2^64 -> 0<=b<256 ->
  (pv=0 -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 (wz pv) (wz b) x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
  (pv<>0 -> evtF psegsAUS R Q (MS (mkR (wz IP) x2 x3 x4 x5 x6 x7 x8 x9
      (wz pv) (wz (b mod 19-1)) (wz value) x13 x14 x15 x16 x17 x18 x19
      x20 (wz (b mod 19-1)) (wz value) (wz pv) (wz b) x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_inflatePrime) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 (wz pv) (wz b) x25 x26 x27 x28 x29 x30 x31) FR (wz SHORT) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr byte null live;unfold SHORT,IP,SAU_DEPI in *.
  zstep;destruct (Z.eq_dec pv 0) as [->|nz].
  - brF_f B0;zstep;exact (null eq_refl).
  - brF_t B0;do 14 zstep. rewrite ?(mod19 b byte).
    replace (b mod 19 + -1) with (b mod 19-1) by lia. exact (live nz).
Qed.
Lemma note (Q:machine_state->Prop) (R:footprint)  (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz NOTE) x2 x3 x4 x5 x6 x7 x8 x9
      x27 (wz FMT) x21 x22 x10 x15 x16 x17 x18 x19
      x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz IP) fc None m (seg_rom psegsAUS)).
Proof. intro done;unfold IP,NOTE,FMT in *;do 9 zstep;exact done. Qed.
Lemma exit_status (Q:machine_state->Prop) (R:footprint) (r:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  -2^31<=r<2^31 ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 (wz (if r =? 0 then 0 else 1)) x22 (wz r) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      x20 x21 x22 (wz r) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz NOTE) fc None m (seg_rom psegsAUS)).
Proof. intros rr done;unfold NOTE,SAU_DEPI in *;do 3 zstep;rewrite ?(SU_A09_walk.snez_rcU9 r rr);exact done. Qed.
End Run.
