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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require FrameInput ReadLog SanitizedDispatch.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require MainCode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Import ListNotations.
Open Scope Z_scope.

Section Reads.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation RX := (RXP_A (OWN_A resv PRIM_CAP_A ALLOC_CAP_A CNT_CAP_A)).
  #[local] Abbreviation RW := (RSimD.RSDat (CAP:=CAP_A) nstep nstep PhiP PhiPA RX).
  #[local] Abbreviation wf w := (SysState.sys_wf (zt_sys (d_t w))).

   
  Lemma keeps_sys {A : Type} E w (p : MD PState bptr zt zobj A) (a : MD PStateA aptr zt zobj A) Q :
    DinvKeepS.KB p -> wf w -> RW E w p a Q ->
    RW E w p a (fun w' v b => Q w' v b /\ wf w').
  Proof.
    intros K SW R. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun _ d' => d_t d' = d_t w); [exact R|].
      intros s mo s2 m2 _ G tr v d' s' mo' HP.
      pose proof (MainCode.tall_tpath _ _ _ _ _ _ (K _ (dmap fst w) s eq_refl) HP) as H.
      exact (f_equal snd H).
    - intros w' v b [H Ht]. split; [exact H|]. change (d_t w' = d_t w) in Ht.
      rewrite Ht. exact SW.
  Qed.

  Lemma read_operand {A : Type} E w (p : MD PState bptr zt zobj A) (a : MD PStateA aptr zt zobj A) :
    DinvKeepS.KB p -> LROOM_A (length (d_blocks w)) ARM_ROOM -> wf w -> RW E w p a eqA ->
    RW E w p a (fun w' v b => v = b /\ LROOM_A (length (d_blocks w')) ARM_ROOM /\ wf w').
  Proof.
    intros K HR SW R. eapply RSDat_post.
    - eapply RSDat_conj1 with (I:=fun _ d' => (d_blocks d',d_t d') = (d_blocks (dmap fst w),d_t w)); [exact R|].
      intros s mo s2 m2 _ G tr v d' s' mo' HP.
      exact (MainCode.tall_tpath _ _ _ _ _ _ (K _ (dmap fst w) s eq_refl) HP).
    - intros w' v b [H F]. injection F as B T. rewrite ?d_blocks_dmap in B.
      apply (f_equal (@length _)) in B. rewrite ?length_map in B.
      change (d_t w' = d_t w) in T. rewrite B, T. auto.
  Qed.

  Lemma read_hget E w : LROOM_A (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> wf w ->
    RW E w (dsl_hget (St:=PState) (ptr:=bptr) Lz K_GZ) (dsl_hget (St:=PStateA) (ptr:=aptr) Lz K_GZ)
      (fun w' x y => (x = y /\ LROOM_A (length (d_blocks w')) ARM_ROOM /\
        match x with Some (_,e) => GzOIPre.oiE e | None => True end) /\ wf w').
  Proof.
    intros HR HO SW. eapply keeps_sys; [exact (DinvKeepS.KB_hget K_GZ)|exact SW|].
    eapply dsl_hget_Rk; [exact (GzOIPre.oiE_OKH _ HO)|exact GzOIPre.oiE_empty|exact HR].
  Qed.

  Local Ltac primitive := idtac;
    lazymatch goal with
    | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) _ _ => unfold ZArmsGen.hstore; gropen
    | _ => gratom_prim
    end.

  Lemma direct_bridge : SanitizedDispatch.arm_at resv 55%N.
  Proof.
    intros E w HR HO [[SW _] _].
    change (RW E w (ArmsGzqS.op_gz_direct raw_malloc raw_free ps_so set_so_ps)
      (ArmsGzqS.op_gz_direct (amallocD resv) afreeD psa_so set_so_psa) eqA).
    pose proof (RXA_get resv) as HXget. pose proof (RXA_set resv) as HXset.
    pose proof EquivD.sub1 as Hsub. pose proof EquivD.same1 as Hsame. pose proof EquivD.io1 as Hio.
    unfold ArmsGzqS.op_gz_direct, ArmsGzqS.gzq_handle. apply RSDat_bind_cps.
    eapply RSDat_bind; [exact (read_hget E w HR HO SW)|].
    intros w1 x y [(<- & HR1 & Hhit) SW1]. destruct x as [[slot e]|]; [|cbv beta iota; apply RSDat_retg; split; [reflexivity|apply RSDat_ret]].
    destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
      try solve [cbv beta iota; apply RSDat_retg; split; [reflexivity|apply RSDat_ret]].
    pose proof (GzOIPre.OI_D_of_oiE e g Hp Hhit) as HG.
    cbv beta iota. apply RSDat_retg. split; [reflexivity|].
    eapply RSDat_bind.
    { exact (ReadLog.zliftS_RbW nstep nstep PhiP PhiPA raw_malloc (amallocD resv) raw_free afreeD RX
       (ZArmsAInstSA.RXA_perm resv) (HM_A resv) CL_A (HF_A resv)
       _ _ _ (ReadLog.count_runL _ _ _ _ _ _ (GzDirectRunOI.gzdirect_run_oi g HG))
       E w1 0 ltac:(lia) ltac:(unfold GzDirectRunOI.GZDIRECT_TICKS, ARM_ROOM, LROOM_A in *; lia) SW1). }
    intros w2 r1 r2 [<- _]. destruct r1 as [r g']. cbv beta iota. grchain_with primitive.
  Qed.
End Reads.
