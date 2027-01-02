(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Section SkipLeavesA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation zlA m d := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m d).

   
  Lemma implMDA_leavesA : forall (A : Type) (RNG : footprint)
      (c : DSA -> Monad.M PStateA (A * DSA)) (d : DSA) (s : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (P : A -> DSA -> Prop) (ms : machine_state),
    ImplA.implMDA RNG (c d) s Q ms -> ZcLift.mleaves P c d ->
    ImplA.implMDA RNG (c d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ P (fst r) (snd r)) ms.
  Proof.
    intros A RNG c d s Q P ms H LV.
    rewrite ZliftSKitA.implMDA_is_implMF in H |- *. unfold ZliftSKitF.implMF in *.
    specialize (LV s). revert RNG ms H LV. generalize (c d s). intros t.
    induction t as [r|n k IH]; intros RNG ms H LV; cbn in H, LV |- *.
    - destruct r as [|[[a d'] s']]; cbn in H, LV |- *; [exact H|].
      eapply evtF_mono; [exact H|]. intros ms' HQ. exact (conj HQ LV).
    - eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp RNG' HF. exact (IH rsp RNG' _ (Hk rsp RNG' HF) (LV rsp)).
  Qed.

   
  Lemma sk_leavesA : forall {A : Type} (RNG : footprint) (m : GH -> SMG A) (n : A -> Z) (j : Z) (own : list N)
      (R : A -> list N -> Prop) (d1 : DSA) (st1 : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    GzRunFacts.gz_runLd n j ZHooksD.G0 m own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    0 <= DState.d_alloc_n d1 -> (forall a, DState.d_alloc_n d1 + n a < 2^32) ->
    ImplA.implMDA RNG (zlA m d1) st1 Q ms ->
    ImplA.implMDA RNG (zlA m d1) st1
      (fun r s' RNG' ms' => Q r s' RNG' ms'
         /\ DState.d_sched32 (snd r) = DState.d_sched32 d1 /\ DState.d_cfg (snd r) = DState.d_cfg d1
         /\ DState.d_alloc_n d1 <= DState.d_alloc_n (snd r) <= DState.d_alloc_n d1 + n (fst r)
         /\ (exists kept, R (fst r) kept)) ms.
  Proof.
    intros A RNG m n j own R d1 st1 Q ms RL SW H0 HB H1.
    destruct (RL (ZHooksS.gs0 d1) SW) as (a & gh' & es & E & _ & _ & _ & _ & T & K & _ & _ & _ & R0).
    eapply ImplAKit.implMDA_mono;
      [exact (implMDA_leavesA _ RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m) d1 st1 Q _ ms H1
                (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD RESV) ModelA.afreeD _ ZHooksD.G0 m d1 a gh' E))|].
    intros [r d'] s' RNG' ms' (HQ & EA & S3 & C3 & A3 & _ & _). cbn [fst snd] in *. subst r.
    split; [exact HQ|]. split; [exact S3|]. split; [exact C3|].
    split; [| exists (GzRunS.gz_kept own es); exact R0].
    rewrite A3, T. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs0 ZHooksS.gs_tick].
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq _ _ H0)
      by (specialize (HB a); clear - K HB; lia).
    clear - K. lia.
  Qed.

   
  Lemma sk_leaves_blkA : forall {A : Type} (RNG : footprint) (m : GH -> SMG A) (n : A -> Z) (j : Z) (own : list N)
      (R : A -> list N -> Prop) (d1 : DSA) (st1 : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (ms : machine_state),
    GzRunFacts.gz_runLd n j ZHooksD.G0 m own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    0 <= DState.d_alloc_n d1 -> (forall a, DState.d_alloc_n d1 + n a < 2^31) ->
    List.NoDup (map fst (DState.d_blocks d1)) ->
    (forall y, In y (DState.d_blocks d1) -> Z.of_N (fst y) < DState.d_alloc_n d1) ->
    ImplA.implMDA RNG (zlA m d1) st1 Q ms ->
    ImplA.implMDA RNG (zlA m d1) st1
      (fun r s' RNG' ms' => Q r s' RNG' ms'
         /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
               ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x)
         /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
               ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e \/ In x own)
         /\ (exists kept, R (fst r) kept
               /\ forall b, In b kept -> In b own \/ DState.d_alloc_n d1 <= Z.of_N b)) ms.
  Proof.
    intros A RNG m n j own R d1 st1 Q ms RL SW H0 HB ND IDS H1.
    destruct (RL (ZHooksS.gs0 d1) SW) as (a & gh' & es & E & L & _ & _ & EV & _ & K & _ & _ & _ & R0).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log] in L, EV. rewrite app_nil_r in L.
    assert (ES : rev (ZHooksS.gs_log gh') = es) by (rewrite L; apply rev_involutive).
    assert (GR : forall b, In b (GzRunS.gz_kept own es) -> In b own \/ DState.d_alloc_n d1 <= Z.of_N b).
    { intros b Hb. destruct (GzRunFacts.gz_kept_incl es own b Hb) as [Ho|Hg]; [left; exact Ho| right].
      apply (GzLiftSeqP.gzl_granted_ge es (DState.d_alloc_n d1) own [] EV H0); [| exact Hg].
      specialize (HB a). clear - K HB. lia. }
    rewrite <- ES in EV, K.
    assert (HT : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31)
      by (specialize (HB a); clear - K HB; lia).
    pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m d1 a gh' own E EV H0 HT ND)
      as LF.
    pose proof (GzLiftDropP.gzl_dropped (ModelA.amallocD RESV) ModelA.afreeD A ZHooksD.G0 m d1 a gh' own E EV H0 HT ND
                  IDS) as LD.
    pose proof (implMDA_leavesA _ RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m) d1 st1 Q _ ms H1 LF) as H2.
    pose proof (implMDA_leavesA _ RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m) d1 st1 _ _ ms H2 LD) as H3.
    pose proof (implMDA_leavesA _ RNG (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 m) d1 st1 _ _ ms H3
                  (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD RESV) ModelA.afreeD _ ZHooksD.G0 m d1 a gh' E)) as H4.
    eapply ImplAKit.implMDA_mono; [exact H4|].
    intros [r d'] s' RNG' ms' (((HQ & F1) & F2) & (EA & _)). cbn [fst snd] in *. subst r.
    split; [exact HQ|]. split; [exact F1|]. split; [exact F2|].
    exists (GzRunS.gz_kept own es). exact (conj R0 GR).
  Qed.
End SkipLeavesA.
