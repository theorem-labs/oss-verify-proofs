(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts VmRep.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation wz z := (Z_to_bv 64 z).



Definition mod17_expr (bt : Z) : Z :=
  bt + - Z.lor (Z.land (Z.shiftl (Z.land (Z.shiftr (bt * 1085102592571150096) 64) 18446744073709551615) 4) 18446744073709551615)
               (Z.land (Z.shiftr (bt * 1085102592571150096) 64) 18446744073709551615).

Lemma mod17_expr_eq : forall bt, 0 <= bt < 256 -> mod17_expr bt = bt mod 17.
Proof.
  intros bt H.
  assert (C : forallb (fun k : nat => Z.eqb (mod17_expr (Z.of_nat k)) (Z.of_nat k mod 17)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in C. specialize (C (Z.to_nat bt)). rewrite Z2Nat.id in C by lia.
  apply Z.eqb_eq, C. apply in_seq. lia.
Qed.

Section Arm45Choice.

   
  Lemma s_a45_c2z : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m vA v -> u8_pre vA v payload -> mv_frame_end v <= mv_pc v ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz vA) x9 x10 (wz (mv_pc v)) (wz (mv_frame_end v)) x13 x14 x15 x16 x17 x18 x10
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz S45_RD0) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz S45_RET_STAGE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V PRE GE K. unfold S45_RET_STAGE, S45_RD0 in *.
    pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rfe.
    vat_open V.
    zstep. zstep. zstep. zstep. br_f B. clear B. zstep. exact K.
  Qed.

  

  Lemma s_a45_c2b : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m -> u8_pre vA v payload ->
    mv_pc v < mv_frame_end v ->
    (forall (m' : word -> option byte) (y11 y12 : word),
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> VAT psegsS m' vA (set_pc v (u8_pc v)) ->
       evt psegsS Q (MS (mkR (wz S45_RET_FLAG) x2 x3 x4 x5 x6 x7 (wz vA) x9 (wz vA) y11 y12 x13 x14 x15 x16 x17 x18 x10
                             x20 (wz (u8_val v payload mod 17)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz AddrPS.f_dsl_flag) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz vA) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz S45_RET_STAGE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V PB MI PRE LT K. unfold S45_RET_STAGE, S45_RET_FLAG in *.
    pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
    unfold zu64 in Rpc, Rfe, Rpg.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (UV : u8_val v payload = zbyte_at payload (mv_pc v))
      by (unfold u8_val; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    assert (UP : u8_pc v = mv_pc v + 1) by (unfold u8_pc; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    rewrite UV, UP in K.
    vat_open V.
    zstep. zstep. zstep. zstep. br_t B. clear B.
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    zstep. zstep. zstep.
    pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    do 10 zstep.
    lazymatch goal with |- context [Z_to_bv 64 (bv_unsigned b + - ?rest)] =>
      change (bv_unsigned b + - rest) with (mod17_expr (bv_unsigned b)) end.
    rewrite (mod17_expr_eq (bv_unsigned b)) by (rewrite <- ZB; apply zbyte_at_range).
    rewrite <- ZB.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V1 : VAT psegsS mx vA (set_pc v (mv_pc v + 1))) by (vat_close; assumption) end.
    eapply K; eassumption.
  Qed.
End Arm45Choice.
