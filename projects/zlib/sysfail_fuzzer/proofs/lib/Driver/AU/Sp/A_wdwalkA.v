(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.


 
 


From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import U_u8.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition vnx (v : vmc) : vmc := set_pc v (u8_pc v).
 
Definition wdA_lv (v : vmc) (P : list byte) : Z := u8_val v P mod 11 - 1.
Definition wdA_wb (v : vmc) (P : list byte) : Z := wbA (u8_val (vnx v) P mod 8) (u8_val (vnx (vnx v)) P mod 3).
Definition wdA_ml (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx v))) P mod 9 + 1.
Definition wdA_st (v : vmc) (P : list byte) : Z := u8_val (vnx (vnx (vnx (vnx v)))) P mod 5.
 
Definition wdA_v5 (v : vmc) : vmc := vnx (vnx (vnx (vnx (vnx v)))).

 
Lemma wd_shz0_one : forall {rc : runConstT} m x, shz0 psegsAUS m x 1 -> u8ro psegsAUS m (Z.shiftr x 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros rc m x S. unfold shz0, nshz in S. replace (x + 1 - 1) with x in S by lia.
  rewrite Z.sub_diag in S. exact S.
Qed.

Section WantDefW.
  Context {rc : runConstT}.
  Variables (RNG : footprint)
            (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis FSTK : rng RNG lo (sp - lo).

   
  Definition wd_frameW (m : mem) (nloc : word) : Prop :=
    exists j0, rw_cells psegsAUS m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24).

   
  Definition wd_retA (Q : machine_state -> Prop) (m : mem) (res : Z)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : Prop :=
    stk psegsAUS m lo sp ->
      Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz res) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
            F (ret_pc x1) fc None m (seg_rom psegsAUS)).

  Lemma wd_frng : rng RNG (sp + -96) 96.
  Proof. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. Qed.

  Lemma wd_frame_n : forall m j0 nloc,
    rw_cells psegsAUS m (sp + -96) (wd_frameA j0 nloc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24) ->
    rw_cells psegsAUS m (sp + -88) [C8 nloc].
  Proof.
    intros m j0 nloc H. unfold wd_frameA in H.
    change (CB 8 j0 :: C8 nloc :: ?r) with ([CB 8 j0] ++ [C8 nloc] ++ r) in H.
    apply ABytes.rw_cells_app in H as [_ H]. apply ABytes.rw_cells_app in H as [H _].
    cbn [cells_size csize Nat.add] in H. replace (sp + -96 + Z.of_nat 8) with (sp + -88) in H by lia. exact H.
  Qed.

   
  Lemma wd_keep_above : forall m m' nloc a n,
    stk psegsAUS m lo (sp + -96) -> wd_frameW m nloc -> munch [(a, a + n)] m m' -> wmono psegsAUS m m' -> sp <= a ->
    stk psegsAUS m' lo (sp + -96) /\ wd_frameW m' nloc.
  Proof.
    intros m m' nloc a n ST [j0 FR] MU WM HA. split.
    - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
    - exists j0. eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. unfold wd_frameA.
      cbn [cells_size csize Nat.add]. cbn [disjoint_from]. split; [lia| exact I].
  Qed.
End WantDefW.
