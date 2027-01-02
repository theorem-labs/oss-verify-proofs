(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
  InflateHead InfBack InflateSync.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InflateHead InfBack InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmPendP ArmGrowP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require CapsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZWantI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsInf1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf3S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf4S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsInf6S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokPrimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokCapsKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokInfCapsISA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require SlotBudget SlotCopies.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate aptr zt zobj).
Section Glue.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Abbreviation LOGOK := (MokCapsSA.LOGOK REQOK).
  #[local] Abbreviation dspecT := (MokLogicSA.dspecT NMAX).
  #[local] Abbreviation DB := (MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation ZLIFT m := (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_fa ZHooksD.G0 m).
  Hypothesis IOR : MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicSA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis HREQ : MokCapsSA.REQ_ROOM REQOK.
  Hypothesis HAR : MokCapsSA.REQ_ARENA REQOK.
  Variable ceiling : Z.
  Hypothesis ceiling_ok : ceiling < 2^31.
  Definition TKR (j : Z) (d : DS) : Prop := 0 <= d_alloc_n d /\ d_alloc_n d + j <= ceiling.
  Lemma HR_TKR : forall d, TKR 64 d -> TKR 64 d.
  Proof. auto. Qed.
  Lemma TKR_weak : forall j j' d, j' <= j -> TKR j d -> TKR j' d.
  Proof. intros j j' d Hj [H0 H1]. split; lia. Qed.
  Lemma TKR_vm : forall j, MokPrimSA.vstable (TKR j).
  Proof. intros j d d' Hr (_ & _ & _ & _ & Ha & _). unfold TKR in *. rewrite Ha. exact Hr. Qed.
  Lemma rplay_alloc : forall d log ps t, d_alloc_n (MokPrimSA.rplay d log ps t) = t.
  Proof. intros d log ps t. reflexivity. Qed.
  Lemma p31_32 : 2 ^ 31 < 2 ^ 32.
  Proof. vm_compute. reflexivity. Qed.
  Lemma capsp_vm : forall Xdrv P, MokPrimSA.vstable (MokCapsSA.capsp Xdrv P).
  Proof. exact (MokCapsKitSA.flaws_vm MokCapsSA.CAPS_VM_ok). Qed.
  Lemma runN_log : forall n {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs
      t sc cf a g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= t -> t + n < 2 ^ 32 ->
    m (ZHooksD.hooksD req garb) (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.req_okT (rev (ZHooksD.zg_log g)) /\ Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA (rev (ZHooksD.zg_log g))) <= n
    /\ t <= ZHooksD.zg_tick g <= t + n.
  Proof.
    intros n A0 req garb m Rf Rs t sc cf a g RUN H0 Hn E.
    destruct (RUN t sc cf) as (a2 & g2 & E2 & _ & _ & CASES).
    rewrite E2 in E. injection E as <- <-.
    destruct CASES as [[LT _]|(CH & LEN & TK & _)].
    - destruct LT as [_ _ (k & Htk & Hk) Hreq Hnza _]. cbn [ZHooksD.zg_tick] in Htk.
      split; [apply Forall_rev; exact Hreq|]. split; [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev; exact Hnza|].
      rewrite Htk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia. lia.
    - split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.chrono_req _ _ _ CH)|]. split.
      + rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.chrono_nZA _ _ _ CH), length_rev. exact LEN.
      + rewrite TK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq by lia. lia.
  Qed.
  Lemma zlift_runN_DB : forall n {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs
      Xdrv kb c P j (F0 : DS -> Prop) (F' : A0 -> DS -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= c -> 0 <= n <= j -> Z.of_nat (length P) + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM ->
    (forall d, F0 d -> MokCapsSA.capsp Xdrv P d /\ TKR j d) ->
    (forall d0 a g ps, F0 d0 ->
       m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
       TKR (j - n) (MokPrimSA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)) ->
       F' a (MokPrimSA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (DB Xdrv kb (c + n) F0)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros n A0 req garb m Rf Rs Xdrv kb c P j F0 F' RUN Hc Hn Hroom HF0 HF.
    apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq;
      [apply (MokPrimSA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb c n d0
                (F0 d0) F' Hc)| |].
    2: { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s mo RNG A k HB. exact HB. }
    intros Hf a g E. destruct (HF0 d0 Hf) as (C & H0 & Hj).
    pose proof p31_32 as Hp.
    destruct (runN_log n req garb m Rf Rs _ _ _ a g RUN H0 ltac:(lia) E) as (Hreq & Hnza & Htk).
    split; [|split].
    - apply (MokCapsSA.ROOM_ok REQOK HREQ Xdrv P d0 _ C).
      + eapply Forall_impl; [| exact Hreq]. intros [b r|t|b]; cbn; tauto.
      + pose proof (MokCapsSA.capsp_blocks_len _ _ _ C) as Hbl. rewrite MokInfCapsISA.nZA_eq.
        unfold MokCapsSA.LIBROOM; rewrite MokPrimSA.LIBB_SA_val; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM in *. lia.
    - rewrite MokPrimSA.nlarge_rev. pose proof (MokPrimSA.nlarge_le_nZA (ZHooksD.zg_log g)) as Hle.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev in Hnza. lia.
    - intros ps Hl. apply (HF d0 a g ps Hf E Hl). unfold TKR. rewrite rplay_alloc. lia.
  Qed.
  Lemma init2_DB : forall zc wb Xdrv kb c j, 0 <= c -> 1 <= j ->
    dspecT (DB Xdrv kb (c + 1) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => inflateInit2_m ivar_16 hk zc wb))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\
         match fst r with
         | None => MokCapsSA.CAPS Xdrv d
         | Some st => zr_rc (snd r) = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf (zr_strm (snd r)) st)
                      /\ MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) d
         end)).
  Proof.
    intros zc wb Xdrv kb c j Hc Hj.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZWantI.inflateInit2_runN zc wb) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (MokInfCapsISA.init2_caps Xdrv d0 zc wb a g C H0 Hlt E ps Hl).
  Qed.
  Lemma copy_DB : forall z st Xdrv kb c j, 0 <= c -> 2 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 2) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => Api14.inflateCopy14_m hk st))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 2) d /\
         match fst r with
         | None => MokCapsSA.CAPS Xdrv d
         | Some dd => snd r = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z dd) /\ MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks dd) d
         end)).
  Proof.
    intros z st Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 2 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf5S.inflateCopy_runN z st HO) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 2 < 2 ^ 32) by lia.
      exact (MokInfCapsISA.copy_caps Xdrv d0 z st a g HO C H0 Hlt E ps Hl).
  Qed.
  Lemma binit_DB : forall z wb Xdrv kb c j, 0 <= c -> 1 <= j ->
    dspecT (DB Xdrv kb (c + 1) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => inflateBackInit_m hk z wb false))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\
         match fst (fst r) with
         | None => MokCapsSA.CAPS Xdrv d
         | Some st => snd r = Z_OK /\ MokCapsSA.capsp Xdrv [is_self_blk st] d
         end)).
  Proof.
    intros z wb Xdrv kb c j Hc Hj.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf5S.inflateBackInit_runN z wb) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      destruct (MokInfCapsISA.caps_runN 1 _ _ _ _ _ Xdrv [] d0 a g (ZArmsInf5S.inflateBackInit_runN z wb) C H0 Hlt E ps Hl)
        as [[HF G]|[HS G]].
      + unfold ZArmsInf5S.BIf in HF. rewrite HF. exact G.
      + destruct HS as (st & Hst & Hrc & Hids). rewrite Hst. split; [exact Hrc|].
        cbn [app] in G. rewrite <- Hids in G. exact G.
  Qed.
  Lemma bend_DB : forall s z Xdrv kb c j, 0 <= c ->
    dspecT (DB Xdrv kb c (fun d => MokCapsSA.capsp Xdrv [is_self_blk s] d /\ TKR j d))
           (ZLIFT (fun hk => inflateBackEnd_m hk s z)) (fun _ => DB Xdrv kb c (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d)).
  Proof.
    intros s z Xdrv kb c j Hc. apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq;
      [apply (MokPrimSA.zlift_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR _ ZHooksD.req_fa ZHooksD.G0 _
                Xdrv kb c 0 d0 (MokCapsSA.capsp Xdrv [is_self_blk s] d0 /\ TKR j d0)
                (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d) Hc)| |].
    2: { intros d s0 mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s0 mo RNG A k HB. exact HB. }
    intros [C T] a g E.
    pose proof (MokInfCapsISA.bend_caps Xdrv d0 s z a g C E) as HB.
    destruct (ZArmsInf5S.inflateBackEnd_runF s z (d_alloc_n d0) (d_sched32 d0) (d_cfg d0))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & HF).
    rewrite E2 in E. injection E as Ea Eg. rewrite Eg in Hlog,Htk.
    split; [| split; [| intros ps Hl; split; [exact (HB ps Hl)|unfold TKR in *; rewrite rplay_alloc; lia]]].
    - rewrite Hlog, HF. cbn [map rev app]. apply MokCapsSA.LOGOK_frees. repeat constructor.
    - rewrite Hlog, HF. cbn [map rev app MokLogicSA.nlarge]. lia.
  Qed.
  Lemma hm_DB : forall st z zc flush hd slot n Xdrv kb c j, 0 <= c -> 1 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 1) (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflate_hm ivar_16 hk st zc flush hd))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\ forall n',
         MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd (fst r))) (fst (fst r))); h_n := n' |})))).
  Proof.
    intros st z zc flush hd slot n Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf6S.inflate_hm_runN st zc flush hd HO) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - intros d [[C Ht] _]. exact (conj C Ht).
    - intros d0 a g ps [[C [H0 Hj0]] Hs] E Hl HT. split; [exact HT|]. pose proof p31_32. intros n'.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (MokInfCapsISA.hm_store_caps Xdrv d0 slot z st n zc flush hd a g C Hs HO H0 Hlt E ps Hl n').
  Qed.
  #[local] Abbreviation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Local Ltac vmp L := eapply MokLogicSA.dspecT_bind; [eapply L; try eassumption|].
  Theorem arm24_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 24%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvR : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d))
      by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
    assert (HvN : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)) by (apply MokPrimSA.vstable_and; [exact HvC|apply TKR_vm]).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_back, DslZlibD.znote. cbv zeta.
    vmp MokPrimSA.VMP_choice. intros wbc.
    vmp MokPrimSA.VMP_flag. intros prefeed.
    vmp MokPrimSA.VMP_tget. intros t. cbv beta.
    destruct (negb (zt_in_ok t && zt_win_ok t)).
    { eapply MokPrimSA.ret_frame; [lia| intros d [Hc T]; split; [exact Hc|eapply TKR_weak; [|exact T];lia]]. }
    vmp MokPrimSA.VMP_stage. intros inb. cbv zeta.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (binit_DB zstrm0 (8 + Z.of_N wbc) Xdrv kb 7 64); lia| |].
      - intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia|].
        intros [Hc Hr]. split; [exact Hc| exact (HR_TKR _ Hr)].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [[os z1] rc0]. cbn [fst snd].
    destruct os as [st|]; cbv beta iota.
    2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 7 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d));
           [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T Hc]; split; [exact Hc|eapply TKR_weak; [|exact T];lia]]
            | intros a d s mo RNG A k HB; exact HB].
         vmp MokPrimSA.VMP_note. intros u.
         eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 7 (fun d => MokCapsSA.capsp Xdrv [is_self_blk st] d /\ TKR 0 d) d s mo RNG A k /\ rc0 = Z_OK);
      [| intros d s mo RNG A k (HD & (T & Erc & Hc) & H1 & H2);
         split; [split; [exact HD| split; [split; [exact Hc|eapply TKR_weak; [|exact T];lia]| split; assumption]]| exact Erc]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros Erc.
    destruct (Z.eqb_spec rc0 Z_OK) as [_|Nrc]; [|contradiction]. cbn [negb].
    assert (HvB : MokPrimSA.vstable (fun d => MokCapsSA.capsp Xdrv [is_self_blk st] d /\ TKR 0 d)) by (apply MokPrimSA.vstable_and; [apply capsp_vm|apply TKR_vm]).
    vmp MokPrimSA.VMP_tget. intros t1. cbv zeta.
    vmp MokPrimSA.VMP_tput. intros u. cbv beta.
    eapply MokLogicSA.dspecT_bind.
    { lazymatch goal with |- dspecT _ (ZLIFT (fun hk => inflateBackEnd_m hk ?s ?zz)) _ =>
        eapply MokLogicSA.dspecT_conseq; [apply (bend_DB s zz Xdrv kb 7 0); lia| |];
        [ intros d s0 mo RNG A k HB; destruct prefeed; rewrite ZArmsInf5S.ibr_self; exact HB
        | intros a d s0 mo RNG A k HB; exact HB ] end. }
    intros [u' rce]. cbv beta iota.
    vmp MokPrimSA.VMP_note. intros u2.
    vmp MokPrimSA.VMP_note. intros u3.
    eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Lemma flaws_capsP : forall Xdrv P, (length P <= 10)%nat -> MokPrimSA.flaws REQOK LOGOK Xdrv (MokCapsSA.capsp Xdrv P).
  Proof.
    intros Xdrv P HP. eapply MokCapsKitSA.flaws_capsp; [..| exact HP].
    all: first [ exact MokCapsSA.CAPS_VM_ok | exact MokCapsSA.SET_ok | exact MokCapsSA.CLR_ok | exact MokCapsSA.ZLIFT_ok
               | exact (MokCapsSA.ARENA_ok REQOK HAR) | exact HREQ ].
  Qed.
  Lemma arena_capsT X P j : (length P <= 10)%nat ->
    MokPrimSA.alaws REQOK X (fun d => MokCapsSA.capsp X P d /\ TKR j d).
  Proof.
    intro L. apply (SlotBudget.arena_with_count _ _ _ (fun n => 0 <= n /\ n+j <= ceiling)).
    exact (MokPrimSA.flaws_alaws _ _ _ _ (flaws_capsP X P L)).
  Qed.
  Definition WI (r : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh) (d : DS) : Prop :=
    match r with
    | Some (slot, hn, z, st) =>
        nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st)
    | None => True
    end.
  Lemma WI_vm : forall r, MokPrimSA.vstable (WI r).
  Proof.
    intros [[[[slot hn] z] st]|] d d' Hw Hv; [|exact I]. cbn [WI] in Hw |- *.
    destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hw.
  Qed.
  Lemma OKH_nthN : forall (hs : list (handle zobj)) slot o,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH hs -> h_p (nthN slot hs h_empty) = Some o -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D o.
  Proof.
    induction hs as [|e hs IH]; intros slot o HO Hp; cbn [nthN] in Hp; [discriminate Hp|].
    inversion HO as [|e' hs' He Hs]; subst.
    destruct (slot =? 0)%N.
    - rewrite Hp in He. exact He.
    - exact (IH (N.pred slot) o Hs Hp).
  Qed.
  Lemma hscan_kind : forall L k i start kind (hs : list (handle zobj)) slot,
    hscan L k i start kind hs = Some slot -> h_kind (nthN slot hs h_empty) = kind.
  Proof.
    intros L k. induction k as [|k IH]; intros i start kind hs slot E; cbn [hscan] in E; [discriminate E|].
    destruct (Z.eqb_spec (h_kind (nthN ((start + i) mod DSL_HANDLES L)%N hs h_empty)) kind) as [Ek|_].
    - injection E as <-. exact Ek.
    - exact (IH _ _ _ _ _ E).
  Qed.
  Lemma hget_slot : forall L kind Xdrv kb c F, MokPrimSA.vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind)
      (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\
         match r with Some (slot, e) => e = nthN slot (d_h d) h_empty /\ h_kind e = kind | None => True end).
  Proof.
    intros L kind Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hget.
    eapply MokLogicSA.dspecT_bind; [eapply MokPrimSA.VMP_choice; try eassumption|]. intros start.
    apply MokPrimSA.dspecT_pure. intros d s mo RNG A k HB.
    split; [eapply MokPrimSA.DB_acct; exact HB|].
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)) as [slot|] eqn:Es; cbn [fst snd].
    - split; [exact HB|]. split; [reflexivity| exact (hscan_kind _ _ _ _ _ _ _ Es)].
    - split; [exact HB| exact I].
  Qed.
  #[local] Abbreviation WANT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa).
  Theorem want_inf_DB : forall Xdrv kb c j, 0 <= c -> 16 <= j <= 64 ->
    dspecT (DB Xdrv kb (c + 17) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d)) WANT
           (fun r => DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR (j - 16) d) /\ WI r d)).
  Proof.
    intros Xdrv kb c j Hc Hj.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvF : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply (hget_slot _ _ Xdrv kb (c + 17) _ HvF)|].
    intros g. cbv beta. destruct g as [[slot e]|].
    -
      destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|fd|gz]|];
        try (apply MokLogicSA.dspecT_ret; intros d s mo RNG A k [HB _];
             split; [eapply MokPrimSA.DB_acct; exact HB|];
             eapply MokPrimSA.DB_frame; [| | exact HB];
             [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]).
      apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB [He Hk]].
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      destruct HB as (HD & [HC HT] & H1 & H2).
      split; [exact HD|]. split; [| split; lia].
      split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]|].
      cbn [WI]. split.
      + rewrite <- He. destruct e as [ek ep en]. cbn [h_kind h_p h_n] in Hp, Hk |- *. subst ek ep. reflexivity.
      + apply (OKH_nthN (d_h d) slot); [exact (MokCapsSA.cp_okh _ _ _ HC)|]. rewrite <- He. exact Hp.
    -
      eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (c + 17) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d));
        [| intros d s mo RNG A k Hq; exact (proj1 Hq)| intros a d s mo RNG A k Hq; exact Hq].
      assert (Z1 : dspecT (DB Xdrv kb (c + 16 + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                             (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                     (fun _ => DB Xdrv kb (c + 16) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))).
      { eapply MokPrimSA.zalloc_DBa.
        all: first [ eassumption | lia
                   | (apply (arena_capsT Xdrv [] j); cbn [length]; lia) ]. }
      eapply MokLogicSA.dspecT_bind.
      { eapply MokLogicSA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
        intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
        pose proof (MokPrimSA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))). lia. }
      intros ok. cbv beta.
      destruct (negb ok).
      { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
        eapply MokPrimSA.DB_frame; [| | exact HB];
          [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]. }
      vmp MokPrimSA.VMP_choice. intros bs.
      vmp MokPrimSA.VMP_choice. intros md. cbv zeta.
      replace (c + 16) with (c+15+1) by lia.
      eapply MokLogicSA.dspecT_bind; [apply (init2_DB _ _ Xdrv kb (c+15) j ltac:(lia) ltac:(lia))|].
      intros [os zr]. cbv beta iota. cbn [fst snd].
      destruct os as [st|].
      2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (c+15) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR (j - 1) d));
             [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB];
                [lia| intros [HT HC]; exact (conj HC HT)]
              | intros a d s mo RNG A k HB; exact HB].
           assert (HvF1 : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR (j - 1) d))
             by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
           vmp MokPrimSA.VMP_note. intros u.
           apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
           eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [HC HT]; split; [split; [exact HC|eapply TKR_weak; [|exact HT];lia]|exact I]]. }
      eapply MokLogicSA.dspecT_conseq with
        (P := fun d s mo RNG A k =>
                DB Xdrv kb (c+15) (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) d /\ TKR (j - 1) d) d s mo RNG A k
                /\ (zr_rc zr = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf (zr_strm zr) st)));
        [| intros d s mo RNG A k (HD & (HT & Hrc & HO & HC) & H1 & H2);
           split; [split; [exact HD| split; [exact (conj HC HT)| split; assumption]]| exact (conj Hrc HO)]
         | intros a d s mo RNG A k HB; exact HB].
      apply MokPrimSA.dspecT_pure_r. intros [Hrc HO].
      assert (HvP : MokPrimSA.vstable (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) d /\ TKR (j - 1) d))
        by (apply MokPrimSA.vstable_and; [apply capsp_vm| apply TKR_vm]).
      vmp MokPrimSA.VMP_note. intros u.
      rewrite Hrc, Z.eqb_refl. cbv beta iota zeta.
      lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ ?n0] =>
        eapply MokLogicSA.dspecT_bind with
          (Q1 := fun slot => DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\
                   nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) st); h_n := n0 |}) /\ TKR (j-1-15) d))
      end.
      { eapply SlotBudget.install with (ceiling:=ceiling) (j:=j-1); [exact RPR|exact ceiling_ok|exact Hc|lia| |].
        - apply (flaws_capsP Xdrv _).
          pose proof (MokCapsKitSA.obj_blks_len (Some (ZO_inf (zr_strm zr) st))) as Hl5.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in Hl5. lia.
        - intros d i HC Hk0 Hi.
          assert (Hk : K_INF <> 0) by (cbv; discriminate).
          assert (Hl : MokPrimSA.libp (Some (ZO_inf (zr_strm zr) st)) = true) by reflexivity.
          assert (Hpm : Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_inf (zr_strm zr) st))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st))
            by apply Permutation_refl.
          edestruct MokCapsKitSA.put_lib_caps as [HC' Hs]; [exact MokCapsSA.SET_ok| exact HC| exact Hk0| exact Hi| exact Hk
                                                         | exact Hl| exact HO| exact Hpm|].
          exact (conj HC' Hs). }
      intros slot. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      eapply MokPrimSA.DB_frame; [| | exact HB]; [lia|].
      intros [[HC Hs] HT]. split; [split; [exact HC|replace (j-16) with (j-1-15) by lia; exact HT]|]. cbn [WI]. split; [exact Hs| exact HO].
  Qed.

  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Lemma VMP_note_msg : forall z, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg (ptr:=aptr) psa_so set_so_psa z).
  Proof.
    intros z. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg, DslZlibD.znote, DslZlibD.zreport.
    destruct (_ =? _); [eapply MokPrimSA.VMP_note| eapply MokPrimSA.VMP_report]; eassumption.
  Qed.
  Lemma VMP_note_counters : forall z, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters (ptr:=aptr) psa_so set_so_psa z).
  Proof. intros z. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters, DslZlibD.znote. eapply MokPrimSA.VMP_note; eassumption. Qed.
  Lemma VMP_report_ihdr : forall what, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr (ptr:=aptr) psa_so set_so_psa what).
  Proof.
    intros what. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.report_ihdr, DslZlibD.znote, DslZlibD.zreport.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption|]. intros t.
    destruct (zt_ihdr t =? 0); [apply MokPrimSA.VMP_ret'|]. cbv zeta.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_note; eassumption|]. intros u.
    apply MokPrimSA.VMP_bind; [destruct (ib_extra _); [eapply MokPrimSA.VMP_report; eassumption| apply MokPrimSA.VMP_ret']|].
    intros u'.
    apply MokPrimSA.VMP_bind; [destruct (ib_name _); [eapply MokPrimSA.VMP_report; eassumption| apply MokPrimSA.VMP_ret']|].
    intros u''. destruct (ib_comm _); [eapply MokPrimSA.VMP_report; eassumption| apply MokPrimSA.VMP_ret'].
  Qed.
  Lemma VMP_hd_get : forall id, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption| intros t; apply MokPrimSA.VMP_ret'].
  Qed.
  Lemma VMP_hd_put : forall id h, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put (St:=PStateA) (ptr:=aptr) id h).
  Proof.
    intros id h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption| intros t; eapply MokPrimSA.VMP_tput; eassumption].
  Qed.
  Lemma VMP_ib_put : forall id b, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_put (St:=PStateA) (ptr:=aptr) id b).
  Proof.
    intros id b. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_put.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption| intros t; eapply MokPrimSA.VMP_tput; eassumption].
  Qed.
  Lemma VMP_hd_new : forall h, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new (St:=PStateA) (ptr:=aptr) h).
  Proof.
    intros h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption|]. intros t.
    destruct (zt_new_head t h) as [id t']. cbv beta iota.
    apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tput; eassumption| intros u; apply MokPrimSA.VMP_ret'].
  Qed.
  Lemma VMP_hd_put_sync : forall id h, VMP (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptr) id h).
  Proof.
    intros id h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put_sync, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put.
    destruct (id =? 0); [apply MokPrimSA.VMP_ret'|].
    apply MokPrimSA.VMP_bind.
    - apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption| intros t; eapply MokPrimSA.VMP_tput; eassumption].
    - intros u. apply MokPrimSA.VMP_bind; [eapply MokPrimSA.VMP_tget; eassumption| intros t; eapply MokPrimSA.VMP_tput; eassumption].
  Qed.
  Lemma hstore_DB2 : forall slot kind o n Xdrv kb c (F F' : DS -> Prop),
    (forall d, F d -> F' (sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore (St:=PStateA) (ptr:=aptr) slot kind o n) (fun _ => DB Xdrv kb c F').
  Proof.
    intros slot kind o n Xdrv kb c F F' HS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply MokLogicSA.dspecT_modify.
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [eapply MokPrimSA.DINV_acct; exact HD|].
    split; [eapply MokPrimSA.DINV_blocks; [exact HD| reflexivity| reflexivity]|].
    split; [exact (HS d Hf)| split; assumption].
  Qed.
  Lemma vstable_slot : forall (F : DS -> Prop) slot e, MokPrimSA.vstable F ->
    MokPrimSA.vstable (fun d => F d /\ nthN slot (d_h d) h_empty = e).
  Proof.
    intros F slot e HF d d' [Hf Hs] Hv. split; [exact (HF d d' Hf Hv)|].
    destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hs.
  Qed.
  Lemma vstable_store : forall Xdrv slot (e : Z -> handle zobj),
    MokPrimSA.vstable (fun d => forall n', MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d) (e n')))).
  Proof.
    intros Xdrv slot e d d' Hd Hv n'.
    destruct Hv as (Ha & Hl & Hb & Hh & Hn & Hp). rewrite Hh.
    apply (capsp_vm Xdrv [] (sd_h d (set_nthN slot (d_h d) (e n'))) _ (Hd n')).
    unfold MokPrimSA.vmeq. destruct d, d'. cbn in *. repeat split; assumption.
  Qed.
  Lemma want_23 X kb :
    dspecT (DB X kb 23 (fun d => MokCapsSA.CAPS X d /\ TKR 64 d)) WANT
      (fun r => DB X kb 6 (fun d => (MokCapsSA.CAPS X d /\ TKR 48 d) /\ WI r d)).
  Proof. exact (want_inf_DB X kb 6 64 ltac:(lia) ltac:(lia)). Qed.
  Lemma want_38 X kb :
    dspecT (DB X kb 38 (fun d => MokCapsSA.CAPS X d /\ TKR 64 d)) WANT
      (fun r => DB X kb 21 (fun d => (MokCapsSA.CAPS X d /\ TKR 48 d) /\ WI r d)).
  Proof. exact (want_inf_DB X kb 21 64 ltac:(lia) ltac:(lia)). Qed.
  Lemma end_vm X : MokPrimSA.vstable (fun d => MokCapsSA.CAPS X d /\ TKR 0 d).
  Proof. apply MokPrimSA.vstable_and; [apply capsp_vm|apply TKR_vm]. Qed.
  Lemma vstable_W : forall Xdrv w, MokPrimSA.vstable (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\ WI w d).
  Proof.
    intros Xdrv w. apply MokPrimSA.vstable_and; [apply MokPrimSA.vstable_and; [exact (capsp_vm Xdrv [])| apply TKR_vm]| apply WI_vm].
  Qed.
  Theorem arm21_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 21%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_query_r2, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    cbv zeta.
    vmp MokPrimSA.VMP_note. intros u'.
    eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Lemma alaws_h : forall Xdrv F (G : list (handle zobj) -> Prop), MokPrimSA.alaws REQOK Xdrv F ->
    MokPrimSA.alaws REQOK Xdrv (fun d => F d /\ G (d_h d)).
  Proof.
    intros Xdrv F G HF. constructor.
    - intros d d' [Hf Hg] Hv. split; [exact (MokPrimSA.al_vm _ _ _ HF d d' Hf Hv)|].
      destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hg.
    - intros n p d X [Hf Hg] HX Hn Hl. destruct (MokPrimSA.al_arena _ _ _ HF n p d X Hf HX Hn Hl) as [HR Hf'].
      split; [exact HR| split; [exact Hf'| exact Hg]].
  Qed.
  Lemma zalloc_DB1 : forall n Xdrv kb c F, 0 <= c -> MokPrimSA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF.
    eapply MokLogicSA.dspecT_conseq; [eapply MokPrimSA.zalloc_DBa| |intros a d s mo RNG A k HB; exact HB].
    all: try eassumption.
    intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
    pose proof (MokPrimSA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))). lia.
  Qed.
  Lemma alaws_capsT X j : MokPrimSA.alaws REQOK X (fun d => MokCapsSA.CAPS X d /\ TKR j d).
  Proof. apply (arena_capsT X [] j); cbn; lia. Qed.
  Theorem arm19_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 19%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_prime, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_choice. intros b.
    vmp MokPrimSA.VMP_u16. intros value. cbv beta zeta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (inflatePrime_m st (-1 + Z.of_N b) value) as [st' rc0] eqn:Ep. cbv beta iota.
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HC & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf1.ikp_facts z z st st' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf1.iprime_ikp _ _ _ _ _ Ep) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.CARq_rqk _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf1.iprime_rq _ _ _ _ _ Ep)) HOI) as [Hbl HO'].
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z st') hn Xdrv kb 6 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
      intros d [[HC T] Hs]. split; [|change (TKR 0 d); eapply TKR_weak; [|exact T];lia]. apply (MokInfCapsISA.store_caps Xdrv [] [] d slot z st hn z st' hn); [exact HC| exact Hs| |exact HO'].
      rewrite Hbl. apply Permutation_refl. }
    intros u. pose proof (end_vm Xdrv) as HvE. vmp MokPrimSA.VMP_note. intros u'.
    eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.

  Lemma rplay_sd_h : forall (d : DS) log ps t h, sd_h (MokPrimSA.rplay d log ps t) h = MokPrimSA.rplay (sd_h d h) log ps t.
  Proof. intros d log ps t h. destruct d; reflexivity. Qed.
  Lemma nlarge_ZF : forall F, MokLogicSA.nlarge (map ZHooksD.ZF F) = 0.
  Proof. intros F. induction F as [|b F IH]; [reflexivity| exact IH]. Qed.
  Definition RFW {A} (pst : A -> inflate_state) (st : inflate_state) (a : A) (F : list N) : Prop :=
    Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) (F ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks (pst a)) /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.gmodeW st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.gmodeW (pst a)).
  Lemma freeW_caps : forall TA m (pst : TA -> inflate_state) (pz : TA -> zstrm) Xdrv (d : DS) slot z st n a g ps n',
    ArmGrowW.run_lemmaF ZHooksD.req_fa ZHooksD.G0 m (RFW pst st) ->
    MokCapsSA.CAPS Xdrv d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0)
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
    MokCapsSA.CAPS Xdrv (sd_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
      (set_nthN slot (d_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
         {| h_kind := K_INF; h_p := Some (ZO_inf (pz a) (pst a)); h_n := n' |})).
  Proof.
    intros TA m pst pz Xdrv d slot z st n a g ps n' RUN C Hs HO E Hl.
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & [Hperm HG]).
    rewrite E2 in E. injection E as <- <-.
    change (d_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g2)) ps (ZHooksD.zg_tick g2))) with (d_h d).
    rewrite rplay_sd_h.
    assert (Hlt : (N.to_nat slot < 16)%nat) by (eapply MokInfCapsISA.slot_lt16; [exact C| exact Hs| cbv; discriminate]).
    assert (C1 : MokCapsSA.capsp Xdrv F (sd_h d (set_nthN slot (d_h d)
                   {| h_kind := K_INF; h_p := Some (ZO_inf (pz a2) (pst a2)); h_n := n' |}))).
    { apply (MokCapsSA.SET_ok Xdrv [] F d slot _ C Hlt).
      - cbv. discriminate.
      - exact (HG HO).
      - intros bs [E0|E0]; discriminate E0.
      - unfold MokCapsSA.slotA. rewrite Hs. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks]. rewrite app_nil_r.
        eapply Permutation_trans; [apply Permutation_app_comm| apply Permutation_sym; exact Hperm]. }
    rewrite Hlog, <- map_rev. rewrite Hlog, <- map_rev in Hl.
    unfold MokPrimSA.rplay. rewrite Htk.
    apply (MokCapsSA.ZLIFT_ok Xdrv F [] _ _ ps (d_alloc_n d) C1 Hl).
    - apply MokCapsKitSA.za_conds_ZF.
    - rewrite MokCapsKitSA.za_ids_ZF. constructor.
    - apply Z.le_refl.
    - rewrite app_nil_r. apply MokCapsKitSA.kill_perm.
      + exact (proj1 (proj2 (MokCapsSA.cp_ids _ _ _ C1))).
      + eapply perm_trans; [exact (MokCapsSA.cp_slots _ _ _ C1)|]. apply Permutation_app_head, Permutation_rev.
  Qed.
  Lemma reset2_caps : forall Xdrv (d : DS) slot z st n nwb a g ps n',
    MokCapsSA.CAPS Xdrv d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    inflateReset2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st z nwb
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
    MokCapsSA.CAPS Xdrv (sd_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
      (set_nthN slot (d_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
         {| h_kind := K_INF; h_p := Some (ZO_inf (snd (fst a)) (fst (fst a))); h_n := n' |})).
  Proof.
    intros Xdrv d slot z st n nwb a g ps n' C Hs HO E Hl.
    exact (freeW_caps _ (fun hk => inflateReset2_m hk st z nwb) (fun x => fst (fst x)) (fun x => snd (fst x))
             Xdrv d slot z st n a g ps n' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInf2S.inflateReset2_runF st z nwb) C Hs HO E Hl).
  Qed.
  Lemma freeW_DB : forall TA m (pst : TA -> inflate_state) (pz : TA -> zstrm) st z slot n Xdrv kb c j, 0 <= c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) -> ArmGrowW.run_lemmaF ZHooksD.req_fa ZHooksD.G0 m (RFW pst st) ->
    dspecT (DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT m)
      (fun x => DB Xdrv kb c (fun d => TKR j d /\ forall n',
         MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (pz x) (pst x)); h_n := n' |})))).
  Proof.
    intros TA m pst pz st z slot n Xdrv kb c j Hc HO RUN. apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq;
      [eapply (MokPrimSA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR _ ZHooksD.req_fa ZHooksD.G0 _
                 Xdrv kb c 0 d0 _ _ Hc)| |].
    2: { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s mo RNG A k HB. exact HB. }
    intros [[C HT] Hs] a g E.
    destruct (RUN (d_alloc_n d0) (d_sched32 d0) (d_cfg d0))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & _).
    assert (Eg : g = g2) by (rewrite E2 in E; injection E as _ <-; reflexivity). subst g.
    split; [| split].
    - rewrite Hlog, <- map_rev. apply MokCapsSA.LOGOK_frees, MokCapsKitSA.frees_only_ZF.
    - rewrite Hlog, MokPrimSA.nlarge_rev, nlarge_ZF. lia.
    - intros ps Hl. split.
      + unfold TKR. rewrite rplay_alloc, Htk. exact HT.
      + intros n'. exact (freeW_caps TA m pst pz Xdrv d0 slot z st n a g2 ps n' RUN C Hs HO E Hl).
  Qed.
  Lemma reset2_DB : forall st z nwb slot n Xdrv kb c j, 0 <= c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflateReset2_m hk st z nwb))
      (fun x => DB Xdrv kb c (fun d => TKR j d /\ forall n',
         MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (snd (fst x)) (fst (fst x))); h_n := n' |})))).
  Proof.
    intros st z nwb slot n Xdrv kb c j Hc HO.
    exact (freeW_DB _ (fun hk => inflateReset2_m hk st z nwb) (fun x => fst (fst x)) (fun x => snd (fst x))
             st z slot n Xdrv kb c j Hc HO (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInf2S.inflateReset2_runF st z nwb)).
  Qed.
  Lemma setdict_store_caps : forall Xdrv (d : DS) slot z st n zc dict a g,
    MokCapsSA.capsp Xdrv [] d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsInf2.gmodeW st -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^32 ->
    inflateSetDictionary_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc dict
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    forall ps, length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) -> forall n',
    MokCapsSA.capsp Xdrv []
      (sd_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
         (set_nthN slot (d_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd a)) (fst a)); h_n := n' |})).
  Proof.
    intros Xdrv d slot z st n zc dict a g C Hs HW H0 Hn E ps Hl n'.
    assert (Hs' : nthN slot (d_h (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) h_empty
                  = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}) by (destruct d; exact Hs).
    destruct (MokInfCapsISA.caps_runN 1 _ _ _ _ _ Xdrv [] d a g (ZArmsInf3S.inflateSetDictionary_runN st zc dict HW)
                C H0 Hn E ps Hl) as [[HF G]|[HS G]].
    - destruct HF as [Hbl HG].
      apply (MokInfCapsISA.store_caps Xdrv [] [] _ slot z st n _ _ n'); [rewrite app_nil_r; exact G| exact Hs'| |].
      + rewrite Hbl. reflexivity.
      + exact (HG HW).
    - destruct HS as [Hbl HG].
      apply (MokInfCapsISA.store_caps Xdrv [] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.za_ids (rev (ZHooksD.zg_log g))) _ slot z st n _ _ n');
        [exact G| exact Hs'| exact Hbl|].
      exact (HG HW).
  Qed.
  Lemma setdict_DB : forall st z dict slot n Xdrv kb c j, 0 <= c -> 1 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 1) (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflateSetDictionary_m hk st (mkZCall [] 0 z) dict))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\ forall n',
         MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd r)) (fst r)); h_n := n' |})))).
  Proof.
    intros st z dict slot n Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _
             (ZArmsInf3S.inflateSetDictionary_runN st (mkZCall [] 0 z) dict HO) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - intros d [[C Ht] _]. exact (conj C Ht).
    - intros d0 a g ps [[C [H0 Hj0]] Hs] E Hl HT. split; [exact HT|]. pose proof p31_32. intros n'.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (setdict_store_caps Xdrv d0 slot z st n _ dict a g C Hs HO H0 Hlt E ps Hl n').
  Qed.
  Theorem arm18_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 18%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    pose proof (end_vm Xdrv) as HvE.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    set (G := fun hs : list (handle zobj) =>
                nthN slot hs h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}).
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\ G (d_h d)) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    pose proof (alaws_h Xdrv _ G (alaws_capsT Xdrv 48)) as HAL.
    pose proof (MokPrimSA.al_vm _ _ _ HAL) as HvG.
    eapply MokLogicSA.dspecT_bind; [eapply MokLogicSA.dspecT_conseq; [apply (zalloc_DB1 _ Xdrv kb 5 _ ltac:(lia) HAL)| |]|].
    { intros d s mo RNG A k HB. exact HB. }
    { intros a d s mo RNG A k HB. exact HB. }
    intros ok. cbv beta.
    destruct (negb ok).
    { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    vmp MokPrimSA.VMP_bounded. intros em.
    vmp MokPrimSA.VMP_bounded. intros nm.
    vmp MokPrimSA.VMP_bounded. intros cm.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 4 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\ G (d_h d))).
    { destruct (em =? 0)%N; [eapply MokPrimSA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 4 _ ltac:(lia) HAL)]. }
    intros eok.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 3 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\ G (d_h d))).
    { destruct (nm =? 0)%N; [eapply MokPrimSA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 3 _ ltac:(lia) HAL)]. }
    intros nok.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 2 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\ G (d_h d))).
    { destruct (cm =? 0)%N; [eapply MokPrimSA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 2 _ ltac:(lia) HAL)]. }
    intros cok. cbv zeta.
    vmp VMP_hd_new. intros hid0.
    vmp VMP_ib_put. intros u1.
    lazymatch goal with |- context [inflateGetHeader_m st hid0 ?hh] =>
      destruct (inflateGetHeader_m st hid0 hh) as [[st' rc0] h'] eqn:Eg end.
    cbv beta iota.
    vmp VMP_hd_put. intros u2.
    destruct (ZArmsInf4S.igethdr_facts _ _ _ _ _ _ Eg HOI) as [Hbl GW'].
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z st') hn Xdrv kb 2 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
      intros d [[HC T] Hs]. split; [|change (TKR 0 d); eapply TKR_weak; [|exact T];lia]. apply (MokInfCapsISA.store_caps Xdrv [] [] d slot z st hn z st' hn); [exact HC| exact Hs| |exact GW'].
      rewrite Hbl. apply Permutation_refl. }
    intros u3. vmp MokPrimSA.VMP_note. intros u4.
    lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end.
    - vmp MokPrimSA.VMP_tget. intros t3.
      vmp MokPrimSA.VMP_tput. intros u5.
      eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
    - eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm15_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 15%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    pose proof (end_vm Xdrv) as HvE.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_reset_r2, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_choice. intros which. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI. cbv zeta.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (MokPrimSA.vstable_and _ _ HvC (TKR_vm 48))) as HvS.
    eapply MokLogicSA.dspecT_bind with
      (Q1 := fun r => DB Xdrv kb 6 (fun d =>
               match r with (st', z', _, _, hn') => TKR 0 d /\
                 MokCapsSA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn' |}))
               end)).
    { destruct (which =? 0)%N.
      -
        eapply MokLogicSA.dspecT_bind;
          [apply (freeW_DB _ (fun hk => InflateSync.inflateResetH_m hk st z) (fun x => fst (fst x)) (fun x => snd (fst x))
                    st z slot hn Xdrv kb 6 48 ltac:(lia) HOI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInf2S.inflateResetH_runF st z))|].
        intros [[st' z'] rc0]. cbn [fst snd]. cbv beta iota.
        apply MokLogicSA.dspecT_ret; intros d s mo RNG A k HB; split; [eapply MokPrimSA.DB_acct; exact HB|];
          eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HS]; cbv beta iota; split; [eapply TKR_weak; [|exact T];lia|apply HS]].
      - vmp MokPrimSA.VMP_choice. intros bs.
        vmp MokPrimSA.VMP_choice. intros md. cbv zeta.
        eapply MokLogicSA.dspecT_bind; [apply (reset2_DB st z _ slot hn Xdrv kb 6 48 ltac:(lia) HOI)|].
        intros [[st' z'] rc0]. cbn [fst snd]. cbv beta iota.
        lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end;
          (apply MokLogicSA.dspecT_ret; intros d s mo RNG A k HB; split; [eapply MokPrimSA.DB_acct; exact HB|];
           eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HS]; cbv beta iota; split; [eapply TKR_weak; [|exact T];lia|apply HS]]). }
    intros [[[[st' z'] rc0] wb'] hn']. cbv beta iota.
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z' st') hn' Xdrv kb 6 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)). intros d [T HS]. exact (conj HS T). }
    intros u. vmp MokPrimSA.VMP_note. intros u'.
    eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm22_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 22%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    pose proof (end_vm Xdrv) as HvE.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_sync_r2, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (negb (zt_in_ok t)).
    { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (MokPrimSA.vstable_and _ _ HvC (TKR_vm 48))) as HvS.
    vmp MokPrimSA.VMP_stage. intros inb. cbv beta zeta.
    eapply MokLogicSA.dspecT_bind;
      [apply (freeW_DB _ (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk st (mkZCall inb 0 z)) (fun x => fst x)
                (fun x => zr_strm (snd x)) st z slot hn Xdrv kb 6 48 ltac:(lia) HOI
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsInf2S.inflateSync14_runF st (mkZCall inb 0 z)))|].
    intros [st' zr]. cbn [fst snd]. cbv beta iota.
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 6 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
      intros d [T HS]. split; [exact (HS hn)|change (TKR 0 d); eapply TKR_weak; [|exact T];lia]. }
    intros u. vmp MokPrimSA.VMP_note. intros u'.
    vmp VMP_note_msg. intros u2.
    eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm16_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 16%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    pose proof (end_vm Xdrv) as HvE.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_setdict, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_23|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (negb (zt_dict_ok t)).
    { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (MokPrimSA.vstable_and _ _ HvC (TKR_vm 48))) as HvS.
    vmp MokPrimSA.VMP_stage. intros dct. cbv beta.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (setdict_DB st z dct slot hn Xdrv kb 5 48); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [st' zr]. cbn [fst snd]. cbv beta iota.
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 5 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
      intros d [T HS]. split; [exact (HS hn)|change (TKR 0 d); eapply TKR_weak; [|exact T];lia]. }
    intros u. vmp MokPrimSA.VMP_note. intros u'.
    vmp VMP_note_msg. intros u2.
    eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Lemma install_inf z st n X kb c j : 0<=c -> 15<=j<=64 -> OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB X kb (c+15) (fun d => MokCapsSA.capsp X (LibInvD.inf_blks st) d /\ TKR j d))
      (dsl_hput Lz (MokPrimSA.KILLD_SA RESV) K_INF (Some (ZO_inf z st)) n)
      (fun _=>DB X kb c (fun d => MokCapsSA.CAPS X d /\ TKR (j-15) d)).
  Proof.
    intros C J O. eapply SlotBudget.install with (ceiling:=ceiling) (j:=j); [exact RPR|exact ceiling_ok|exact C|exact J| |].
    - apply flaws_capsP. pose proof (MokCapsKitSA.obj_blks_len (Some (ZO_inf z st))) as L. cbn [LibInvD.obj_blks] in L. lia.
    - intros d i HC Hk Hi. eapply (proj1 (MokCapsKitSA.put_lib_caps MokCapsSA.SET_ok X (LibInvD.inf_blks st) d i K_INF (ZO_inf z st) n HC Hk Hi
        ltac:(cbv; discriminate) eq_refl O (Permutation_refl _))).
  Qed.
  Lemma keep_raw p X kb c j : 0<=c -> 15<=j<=64 ->
    dspecT (DB X kb (c+16) (fun d=>MokCapsSA.CAPS X d /\ TKR j d))
      (ZArmsD.keepD (amallocD RESV) afreeD K_RAW p)
      (fun _=>DB X kb c (fun d=>MokCapsSA.CAPS X d /\ TKR (j-15) d)).
  Proof.
    intros C J. eapply SlotCopies.keep; [exact RPR|exact AMR|exact ceiling_ok|exact C|exact J| |cbv;discriminate].
    apply (flaws_capsP X []); cbn; lia.
  Qed.
  Lemma count_vm X j : MokPrimSA.vstable (fun d=>MokCapsSA.CAPS X d /\ TKR j d).
  Proof. apply MokPrimSA.vstable_and; [apply capsp_vm|apply TKR_vm]. Qed.
  Theorem arm14_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 14%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvR : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d))
      by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_new, DslZlibD.znote. cbv zeta.
    vmp MokPrimSA.VMP_choice. intros bs.
    vmp MokPrimSA.VMP_choice. intros md. cbv zeta.
    vmp MokPrimSA.VMP_flag. intros plain.
    eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (22 + 1) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d));
      [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [HC Hr]; exact (conj HC (HR_TKR _ Hr))]
       | intros a d s mo RNG A k HB; exact HB].
    eapply MokLogicSA.dspecT_bind; [apply (zalloc_DB1 _ Xdrv kb 22 _ ltac:(lia) (alaws_capsT Xdrv 64))|]. intros ok. cbv beta.
    destruct (negb ok).
    { eapply MokPrimSA.ret_frame; [lia| intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    cbv zeta.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (init2_DB _ _ Xdrv kb 21 64); lia| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf]. }
    intros [os zr]. cbv beta iota. cbn [fst snd].
    destruct os as [st|].
    2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 21 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d));
           [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HC]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]
            | intros a d s mo RNG A k HB; exact HB].
         vmp MokPrimSA.VMP_note. intros u.
         vmp VMP_note_msg. intros u'.
         eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 21 (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) d /\ TKR 63 d) d s mo RNG A k
            /\ (zr_rc zr = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf (zr_strm zr) st)));
      [| intros d s mo RNG A k (HD & (T & Hrc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC T)| split; assumption]]| exact (conj Hrc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros [Hrc HO].
    pose proof (MokPrimSA.vstable_and _ _ (capsp_vm Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st)) (TKR_vm 63)) as HvP.
    vmp MokPrimSA.VMP_note. intros u.
    rewrite Hrc, Z.eqb_refl. cbv beta iota.
    eapply MokLogicSA.dspecT_bind; [apply (install_inf _ _ _ Xdrv kb 6 63 ltac:(lia) ltac:(lia) HO)|].
    intros u'. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm23_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 23%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_copy, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_38|]. intros w. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 21 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 48 d) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & _ & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact HCT| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    assert (Z1 : dspecT (DB Xdrv kb (20 + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                           (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 48 d))
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                   (fun _ => DB Xdrv kb 20 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 48 d))).
    { eapply MokPrimSA.zalloc_DBa.
      all: first [ eassumption | lia
                 | (apply alaws_capsT) ]. }
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
      pose proof (MokPrimSA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))). lia. }
    intros ok. cbv beta.
    destruct (negb ok).
    { eapply MokPrimSA.ret_frame; [lia| intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (copy_DB z st Xdrv kb 18 48); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbn [fst snd]. cbv beta iota.
    destruct od as [dd|].
    2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 18 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d));
           [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HC]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]
            | intros a d s mo RNG A k HB; exact HB].
         vmp MokPrimSA.VMP_note. intros u.
         eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 18 (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks dd) d /\ TKR 46 d) d s mo RNG A k
            /\ (rc0 = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z dd)));
      [| intros d s mo RNG A k (HD & (T & Erc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC T)| split; assumption]]| exact (conj Erc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros [Erc HO].
    pose proof (MokPrimSA.vstable_and _ _ (capsp_vm Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks dd)) (TKR_vm 46)) as HvP.
    vmp MokPrimSA.VMP_note. intros u.
    rewrite Erc, Z.eqb_refl. cbv beta iota.
    eapply MokLogicSA.dspecT_bind; [apply (install_inf _ _ _ Xdrv kb 3 46 ltac:(lia) ltac:(lia) HO)|].
    intros u'. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm17_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 17%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_getdict, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_38|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (negb (zt_dict_ok t)).
    { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (inflateGetDictionary_m st) as [rc0 dct]. cbv beta iota.
    eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 21 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 48 d));
      [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [CT0 _]; exact CT0]
       | intros a d s mo RNG A k HB; exact HB].
    pose proof (count_vm Xdrv 48) as Hv48. vmp MokPrimSA.VMP_note. intros u.
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 5 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 33 d)).
    { lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end.
      - vmp MokPrimSA.VMP_report. intros u'.
        apply (keep_raw dct Xdrv kb 5 48 ltac:(lia) ltac:(lia)).
      - eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    intros u'. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm20_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 20%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_push, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_38|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp MokPrimSA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 21 (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR 48 d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (MokPrimSA.vstable_and _ _ HvC (TKR_vm 48))) as HvS.
    vmp MokPrimSA.VMP_stage. intros inb.
    vmp MokPrimSA.VMP_bounded. intros oc.
    vmp MokPrimSA.VMP_choice. intros fl. cbv zeta.
    vmp VMP_hd_get. intros hd.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (hm_DB st z _ _ hd slot hn Xdrv kb 20 48); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [[st' zr] hd']. cbn [fst snd]. cbv beta iota zeta.
    pose proof (MokPrimSA.vstable_and _ _ (TKR_vm 47)
                  (vstable_store Xdrv slot (fun n' => {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) st'); h_n := n' |})))
      as HvT.
    vmp VMP_hd_put_sync. intros u.
    eapply MokLogicSA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 20 _ (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 47 d)).
      intros d [T HS]. exact (conj (HS hn) T). }
    intros u1. pose proof (count_vm Xdrv 47) as Hv47.
    vmp MokPrimSA.VMP_note. intros u2.
    vmp MokPrimSA.VMP_report. intros u3.
    vmp VMP_note_counters. intros u4.
    vmp VMP_note_msg. intros u5.
    vmp VMP_report_ihdr. intros u6.
    eapply MokLogicSA.dspecT_bind; [apply (keep_raw _ Xdrv kb 4 47 ltac:(lia) ltac:(lia))|].
    intros u7. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
End Glue.
