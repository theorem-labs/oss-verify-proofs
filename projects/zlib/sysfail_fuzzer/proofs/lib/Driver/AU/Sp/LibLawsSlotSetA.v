(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

 
Definition def_slot_setA (d : DS) (slot : N) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (n : Z) : DS :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d)
       {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |}).



Lemma set_nth_nth_sameA {A} : forall (l : list A) i d, (i < length l)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nth i l (nth i l d) = l.
Proof. induction l as [|x l IH]; intros [|i] d H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity]. Qed.

Lemma wb_clear_usedA : forall n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF (Z.land n (Z.lnot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF n.
Proof.
  intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED. rewrite <- Z.land_assoc.
  replace (Z.land (Z.lnot 256) 255) with 255 by reflexivity. reflexivity.
Qed.

Lemma wb_set_usedA : forall n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF (Z.lor n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF n.
Proof.
  intros n. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.WB_OF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED.
  rewrite Z.land_lor_distr_l. replace (Z.land 256 255) with 0 by reflexivity. rewrite Z.lor_0_r. reflexivity.
Qed.

Lemma used_set_nzA : forall n, Z.land (Z.lor n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED <> 0.
Proof.
  intros n H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED in H.
  assert (B : Z.testbit (Z.land (Z.lor n 256) 256) 8 = true).
  { rewrite Z.land_spec, Z.lor_spec. replace (Z.testbit 256 8) with true by reflexivity. rewrite Bool.orb_true_r. reflexivity. }
  rewrite H in B. discriminate B.
Qed.

 
Definition inf_slot_setA (d : DS) (slot : N) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (n : Z) : DS :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_h d
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d)
       {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF;
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st);
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |}).

Lemma ztinv_slotA : forall (d : DS) i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> (i < length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d))%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d) (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty).
Proof.
  intros d i H Hi. pose proof H as (_ & _ & DG & IH & _ & FT & XL & (RD & RI) & IC & WB & DH & GZ & _).
  pose proof (nth_In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty Hi) as IN.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty)) as [[bs|bs|z ds|z st|g|fd]|] eqn:E; try exact I.
  - split; [| exact (DH _ z ds IN E)].
    destruct (DG _ z ds IN E) as [G0|[Gin GN]]; [left; exact G0| right].
    split; [exact Gin|]. split; [exact GN|]. split; [| exact (RD _ z ds IN E)].
    apply (XL _ z ds IN E). intros G0. rewrite G0 in Gin. pose proof H as ((HF & _) & IB & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.zi_head_posA _ HF 0 Gin). lia.
  - split; [| exact (IC _ z st IN E)].
    destruct (RI _ z st IN E) as [G0|Gv]; [left; exact G0| right]. split; [exact Gv|].
    apply (FT _ z st IN E). intros G0. rewrite G0 in Gv. pose proof H as ((HF & _) & IB & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.zi_head_posA _ HF 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.zi_view_headA _ IB 0 Gv)). lia.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvGzU.GZ_SLOT_MODE_in d _ GZ IN g E).
Qed.

Section LibLawsSlotSetA.
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.

  Definition LR_DEF_HN_CLEAR_lawA : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |} -> 0 <= n < 2^64 ->
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.INIT_STATE
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.GZIP_STATE) ->
      librep m (def_slot_setA d slot z ds (Z.land n (Z.lnot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED))) ps LA LBL.

  Definition LR_DEF_HN_SET_lawA : Prop :=
    forall m d ps LA LBL (slot : N) z ds n, librep m d ps LA LBL -> (slot < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |} ->
      librep m (def_slot_setA d slot z ds (Z.lor n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED)) ps LA LBL.

  Definition LR_INF_HN_SET_lawA : Prop :=
    forall m d ps LA LBL (slot : N) z st n n', librep m d ps LA LBL -> (slot < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF;
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st);
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n |} -> 0 <= n' < 2^64 ->
      librep m (inf_slot_setA d slot z st n') ps LA LBL.
End LibLawsSlotSetA.

Section InstSlotSetA.
  Variable srep_defA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrepA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Hypothesis RL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.rep_lawsA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA.

  #[local] Notation LR := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Theorem LR_DEF_HN_CLEAR_lawA_ok : LR_DEF_HN_CLEAR_lawA LR.
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH NR ST. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in NTHn.
    pose proof LX as (STc & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    unfold def_slot_setA. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth.
    set (e' := {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := Z.land n (Z.lnot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED) |}).
    assert (HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth (N.to_nat slot) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))
      by (rewrite NTHn; reflexivity).
    rewrite <- (set_nth_nth_sameA ps (N.to_nat slot) 0) by lia.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL
             m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT').
    -   rewrite HP. apply Permutation_refl.
    -   apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.keepsA_reflA.
    -  
      pose proof (SL (N.to_nat slot) SLT') as SR. rewrite NTHn in SR.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SR |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in SR |- *.
      exact SR.
    -  
      intros _ a FS TF. apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; left; exists z, ds; reflexivity| exact FS| exact TF].
    -  
      intros _ j Hj Hji Pj. apply (DW j (N.to_nat slot) Hj SLT' Hji Pj).
      + rewrite NTHn. cbn. discriminate.
      + intros (_ & fd & F). rewrite NTHn in F. cbn in F. discriminate F.
    -  
      pose proof (ztinv_slotA d (N.to_nat slot) ZI ltac:(lia)) as OK. rewrite NTHn in OK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA in OK |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in OK |- *.
      destruct OK as (G & D). split; [exact G|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok in D |- *. destruct D as (D1 & D2 & D3).
      split; [exact D1|]. split; [rewrite wb_clear_usedA; exact D2| intros _; exact ST].
    -   subst e'. exact I.
  Qed.

  Theorem LR_DEF_HN_SET_lawA_ok : LR_DEF_HN_SET_lawA LR.
  Proof.
    intros m d ps LA LBL slot z ds n [HA LX] SLT NTH. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in NTHn.
    pose proof LX as (STc & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    unfold def_slot_setA. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth.
    set (e' := {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_DEF;
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_def z ds);
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := Z.lor n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.DEF_USED |}).
    assert (HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth (N.to_nat slot) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))
      by (rewrite NTHn; reflexivity).
    rewrite <- (set_nth_nth_sameA ps (N.to_nat slot) 0) by lia.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL
             m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT').
    - rewrite HP. apply Permutation_refl.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.keepsA_reflA.
    - pose proof (SL (N.to_nat slot) SLT') as SR. rewrite NTHn in SR.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SR |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in SR |- *.
      exact SR.
    - intros _ a FS TF. apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; left; exists z, ds; reflexivity| exact FS| exact TF].
    - intros _ j Hj Hji Pj. apply (DW j (N.to_nat slot) Hj SLT' Hji Pj).
      + rewrite NTHn. cbn. discriminate.
      + intros (_ & fd & F). rewrite NTHn in F. cbn in F. discriminate F.
    - pose proof (ztinv_slotA d (N.to_nat slot) ZI ltac:(lia)) as OK. rewrite NTHn in OK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA in OK |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in OK |- *.
      destruct OK as (G & D). split; [exact G|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok in D |- *. destruct D as (D1 & D2 & D3).
      split; [exact D1|]. split; [rewrite wb_set_usedA; exact D2| intros U; exfalso; exact (used_set_nzA n U)].
    - subst e'. exact I.
  Qed.

  Theorem LR_INF_HN_SET_lawA_ok : LR_INF_HN_SET_lawA LR.
  Proof.
    intros m d ps LA LBL slot z st n n' [HA LX] SLT NTH NR. exists HA.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof NTH as NTHn. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth in NTHn.
    pose proof LX as (STc & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    unfold inf_slot_setA. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.set_nthN_set_nth.
    set (e' := {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF;
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_inf z st);
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n := n' |}).
    assert (HP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (nth (N.to_nat slot) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty))
      by (rewrite NTHn; reflexivity).
    rewrite <- (set_nth_nth_sameA ps (N.to_nat slot) 0) by lia.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_SAME_A_ok srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA RL
             m m d ps LA LBL HA (N.to_nat slot) e' (nth (N.to_nat slot) ps 0) LX SLT').
    - rewrite HP. apply Permutation_refl.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.keepsA_reflA.
    - pose proof (SL (N.to_nat slot) SLT') as SR. rewrite NTHn in SR.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SR |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_kind OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in SR |- *.
      exact SR.
    - intros _ a FS TF. apply (AP (N.to_nat slot) a SLT'); [rewrite NTHn; right; exists z, st; reflexivity| exact FS| exact TF].
    - intros _ j Hj Hji Pj. apply (DW j (N.to_nat slot) Hj SLT' Hji Pj).
      + rewrite NTHn. cbn. discriminate.
      + intros (_ & fd & F). rewrite NTHn in F. cbn in F. discriminate F.
    - pose proof (ztinv_slotA d (N.to_nat slot) ZI ltac:(lia)) as OK. rewrite NTHn in OK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA in OK |- *. subst e'.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n] in OK |- *.
      exact OK.
    - subst e'. exact I.
  Qed.
End InstSlotSetA.
