(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio StepB RSim RSimProg PState PTotal AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA PairA OwnA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.J3 Require Import PhiPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS ZHooksS GzOIPre GzqM GzDirectRunOI SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen DinvKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import J3CapSitesSA J3CapLawsSA RunDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require ZArmsAInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameSlots ReadLog ReadArms SanitizedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A12D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_mut PA_stageS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_mut_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec DinvKeepZ ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsFactsR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import MPaths.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ListNotations.
Open Scope Z_scope.

Import -(notations) DslBytes DslRun.
Definition fields {P} (d : dstate P zt zobj) := (d_h d, d_t d, length (d_blocks d), d_alloc_n d).

Lemma fields_map {P Q} (f : P -> Q) (d : dstate P zt zobj) : fields (dmap f d) = fields d.
Proof. unfold fields. rewrite d_blocks_dmap, length_map. reflexivity. Qed.

Section SlotReads.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).

  Lemma keep_fields {A B} E w (p : MD PState bptr zt zobj A) (a : MD PStateA aptr zt zobj B)
      (ev : dstate bptr zt zobj -> A * dstate bptr zt zobj) Q :
    (forall d s, p d s = mret (ev d) s) -> (forall d, fields (snd (ev d)) = fields d) ->
    RW E w p a Q -> RW E w p a (fun w' x y => Q w' x y /\ fields w' = fields w).
  Proof.
    intros HR F R. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun _ d' => fields d' = fields w); [exact R|].
      intros s mo s2 m2 _ G tr v d' s' mo' HP. rewrite HR in HP. apply (tpath_mret (st:=nstep)) in HP as [Eq _].
      assert (Ed : d' = snd (ev (dmap fst w))) by (injection Eq as Et _; rewrite <- Et; reflexivity).
      rewrite Ed, F, fields_map. reflexivity.
    - intros w' v y [Q' F']. rewrite fields_map in F'. auto.
  Qed.

  Local Lemma pr_fields d d' : PA_model.prstep d d' -> fields d' = fields d.
  Proof. intros (p & r & -> & _). destruct d; reflexivity. Qed.

  Lemma hit_fields E w : LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) ->
    RW E w (dsl_hget (St:=PState) (ptr:=bptr) Lz K_GZ) (dsl_hget (St:=PStateA) (ptr:=aptr) Lz K_GZ)
      (fun w' x y => (x = y /\ LROOM_A (length (d_blocks w')) ARM_ROOM /\ match x with
       | Some (_,e) => GzOIPre.oiE e /\ (In e (d_h w) \/ e = h_empty) | None => True end) /\ fields w' = fields w).
  Proof.
    intros HR HO. eapply keep_fields; [exact (A26D.dsl_hget_run K_GZ)|intros d; apply pr_fields, hgetD_prstep|].
    eapply (dsl_hget_Rk _ _ _ _ _ _ _ _ _ _ (fun e => GzOIPre.oiE e /\ (In e (d_h w) \/ e = h_empty))).
    - apply Forall_forall. intros e He. split; [apply (proj1 (Forall_forall _ _) (GzOIPre.oiE_OKH _ HO) _ He)|now left].
    - split; [exact GzOIPre.oiE_empty|now right].
    - exact HR.
  Qed.

  Lemma bounded_fields cap E w :
    RW E w (dsl_bounded (St:=PState) (ptr:=bptr) Lz cap) (dsl_bounded (St:=PStateA) (ptr:=aptr) Lz cap)
      (fun w' x y => x=y /\ fields w'=fields w).
  Proof.
    eapply keep_fields with (Q:=eqA); [exact (A26D.dsl_bounded_run cap)|intros d; apply pr_fields, PA_stageS.boundedD_prstep|apply dsl_bounded_R].
  Qed.

  Lemma flag_fields E w :
    RW E w (dsl_flag (St:=PState) (ptr:=bptr)) (dsl_flag (St:=PStateA) (ptr:=aptr))
      (fun w' x y => x=y /\ fields w'=fields w).
  Proof.
    eapply keep_fields with (Q:=eqA); [exact A12D.dsl_flag_run| |apply dsl_flag_R].
    intros d. pose proof (A12D.flag_fill_same d) as (_ & _ & _ & H & T & _ & B & _ & N & _).
    unfold A12D.flagD, fields. cbn [snd sd_nbits sd_bits d_alloc_n d_blocks d_h d_t]. now rewrite H, T, B, N.
  Qed.
End SlotReads.
