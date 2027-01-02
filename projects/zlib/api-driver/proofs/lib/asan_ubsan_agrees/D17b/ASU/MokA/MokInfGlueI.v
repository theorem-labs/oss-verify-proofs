From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
  InflateHead InfBack InflateSync.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InflateHead InfBack InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokPrimA MokCapsKitA MokInfCapsI.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation DS := (dstate aptr zt zobj).
Section Glue.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Local Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  Local Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  Local Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Local Notation ZLIFT m := (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_fa ZHooksD.G0 m).
  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis HREQ : D17b.ASU.MokA.MokCapsA.REQ_ROOM REQOK.
  Hypothesis HAR : D17b.ASU.MokA.MokCapsA.REQ_ARENA REQOK.
  Definition TKR (j : Z) (d : DS) : Prop := 0 <= d_alloc_n d /\ d_alloc_n d + j < 2 ^ 31.
  Lemma HR_TKR : forall d, D17b.ASU.MokA.MokPrimA.HR d -> TKR 64 d.
  Proof. intros d Hr. exact Hr. Qed.
  Lemma TKR_weak : forall j j' d, j' <= j -> TKR j d -> TKR j' d.
  Proof. intros j j' d Hj [H0 H1]. split; lia. Qed.
  Lemma TKR_vm : forall j, D17b.ASU.MokA.MokPrimA.vstable (TKR j).
  Proof. intros j d d' Hr (_ & _ & _ & _ & Ha & _). unfold TKR in *. rewrite Ha. exact Hr. Qed.
  Lemma rplay_alloc : forall d log ps t, d_alloc_n (D17b.ASU.MokA.MokPrimA.rplay d log ps t) = t.
  Proof. intros d log ps t. reflexivity. Qed.
  Lemma p31_32 : 2 ^ 31 < 2 ^ 32.
  Proof. vm_compute. reflexivity. Qed.
  Lemma capsp_vm : forall Xdrv P, D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.capsp Xdrv P).
  Proof. exact (D17b.ASU.MokA.MokCapsKitA.flaws_vm D17b.ASU.MokA.MokCapsA.CAPS_VM_ok). Qed.
  Lemma runN_log : forall n {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs
      t sc cf a g,
    ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= t -> t + n < 2 ^ 32 ->
    m (ZHooksD.hooksD req garb) (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g) ->
    Forall ZLiftFacts.req_okT (rev (ZHooksD.zg_log g)) /\ Z.of_nat (ZLiftFacts.nZA (rev (ZHooksD.zg_log g))) <= n
    /\ t <= ZHooksD.zg_tick g <= t + n.
  Proof.
    intros n A0 req garb m Rf Rs t sc cf a g RUN H0 Hn E.
    destruct (RUN t sc cf) as (a2 & g2 & E2 & _ & _ & CASES).
    rewrite E2 in E. injection E as <- <-.
    destruct CASES as [[LT _]|(CH & LEN & TK & _)].
    - destruct LT as [_ _ (k & Htk & Hk) Hreq Hnza _]. cbn [ZHooksD.zg_tick] in Htk.
      split; [apply Forall_rev; exact Hreq|]. split; [rewrite ZLiftFacts.nZA_rev; exact Hnza|].
      rewrite Htk, ZLiftFacts.ticks_eq by lia. lia.
    - split; [exact (ArmPendP.chrono_req _ _ _ CH)|]. split.
      + rewrite (ArmPendP.chrono_nZA _ _ _ CH), length_rev. exact LEN.
      + rewrite TK, ZLiftFacts.ticks_eq by lia. lia.
  Qed.
  Lemma zlift_runN_DB : forall n {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs
      Xdrv kb c P j (F0 : DS -> Prop) (F' : A0 -> DS -> Prop),
    ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= c -> 0 <= n <= j -> Z.of_nat (length P) + n <= RSimD.ARM_ROOM ->
    (forall d, F0 d -> D17b.ASU.MokA.MokCapsA.capsp Xdrv P d /\ TKR j d) ->
    (forall d0 a g ps, F0 d0 ->
       m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
       TKR (j - n) (D17b.ASU.MokA.MokPrimA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)) ->
       F' a (D17b.ASU.MokA.MokPrimA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (DB Xdrv kb (c + n) F0)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros n A0 req garb m Rf Rs Xdrv kb c P j F0 F' RUN Hc Hn Hroom HF0 HF.
    apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb c n d0
                (F0 d0) F' Hc)| |].
    2: { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s mo RNG A k HB. exact HB. }
    intros Hf a g E. destruct (HF0 d0 Hf) as (C & H0 & Hj).
    pose proof p31_32 as Hp.
    destruct (runN_log n req garb m Rf Rs _ _ _ a g RUN H0 ltac:(lia) E) as (Hreq & Hnza & Htk).
    split; [|split].
    - apply (D17b.ASU.MokA.MokCapsA.ROOM_ok REQOK HREQ Xdrv P d0 _ C).
      + eapply Forall_impl; [| exact Hreq]. intros [b r|t|b]; cbn; tauto.
      + pose proof (D17b.ASU.MokA.MokCapsA.capsp_blocks_len _ _ _ C) as Hbl. rewrite D17b.ASU.MokA.MokInfCapsI.nZA_eq.
        unfold D17b.ASU.MokA.MokCapsA.LIBROOM, CapsD.LIB_CAP, RSimD.ARM_ROOM in *. lia.
    - rewrite D17b.ASU.MokA.MokPrimA.nlarge_rev. pose proof (D17b.ASU.MokA.MokPrimA.nlarge_le_nZA (ZHooksD.zg_log g)) as Hle.
      rewrite ZLiftFacts.nZA_rev in Hnza. lia.
    - intros ps Hl. apply (HF d0 a g ps Hf E Hl). unfold TKR. rewrite rplay_alloc. lia.
  Qed.
  Lemma init2_DB : forall zc wb Xdrv kb c j, 0 <= c -> 1 <= j ->
    dspecT (DB Xdrv kb (c + 1) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => inflateInit2_m ivar_16 hk zc wb))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\
         match fst r with
         | None => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d
         | Some st => zr_rc (snd r) = Z_OK /\ OIdef.OI_D (ZO_inf (zr_strm (snd r)) st)
                      /\ D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks st) d
         end)).
  Proof.
    intros zc wb Xdrv kb c j Hc Hj.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (ZWantI.inflateInit2_runN zc wb) Hc ltac:(lia)).
    - cbn [length]. unfold RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (D17b.ASU.MokA.MokInfCapsI.init2_caps Xdrv d0 zc wb a g C H0 Hlt E ps Hl).
  Qed.
  Lemma copy_DB : forall z st Xdrv kb c j, 0 <= c -> 2 <= j -> OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 2) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => Api14.inflateCopy14_m hk st))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 2) d /\
         match fst r with
         | None => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d
         | Some dd => snd r = Z_OK /\ OIdef.OI_D (ZO_inf z dd) /\ D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks dd) d
         end)).
  Proof.
    intros z st Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 2 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf5.inflateCopy_runN z st HO) Hc ltac:(lia)).
    - cbn [length]. unfold RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 2 < 2 ^ 32) by lia.
      exact (D17b.ASU.MokA.MokInfCapsI.copy_caps Xdrv d0 z st a g HO C H0 Hlt E ps Hl).
  Qed.
  Lemma binit_DB : forall z wb Xdrv kb c j, 0 <= c -> 1 <= j ->
    dspecT (DB Xdrv kb (c + 1) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => inflateBackInit_m hk z wb false))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\
         match fst (fst r) with
         | None => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d
         | Some st => snd r = Z_OK /\ D17b.ASU.MokA.MokCapsA.capsp Xdrv [is_self_blk st] d
         end)).
  Proof.
    intros z wb Xdrv kb c j Hc Hj.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf5.inflateBackInit_runN z wb) Hc ltac:(lia)).
    - cbn [length]. unfold RSimD.ARM_ROOM. lia.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof p31_32.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      destruct (D17b.ASU.MokA.MokInfCapsI.caps_runN 1 _ _ _ _ _ Xdrv [] d0 a g (ZArmsInf5.inflateBackInit_runN z wb) C H0 Hlt E ps Hl)
        as [[HF G]|[HS G]].
      + unfold ZArmsInf5.BIf in HF. rewrite HF. exact G.
      + destruct HS as (st & Hst & Hrc & Hids). rewrite Hst. split; [exact Hrc|].
        cbn [app] in G. rewrite <- Hids in G. exact G.
  Qed.
  Lemma bend_DB : forall s z Xdrv kb c, 0 <= c ->
    dspecT (DB Xdrv kb c (D17b.ASU.MokA.MokCapsA.capsp Xdrv [is_self_blk s]))
           (ZLIFT (fun hk => inflateBackEnd_m hk s z)) (fun _ => DB Xdrv kb c (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros s z Xdrv kb c Hc. apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokPrimA.zlift_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR _ ZHooksD.req_fa ZHooksD.G0 _
                Xdrv kb c 0 d0 (D17b.ASU.MokA.MokCapsA.capsp Xdrv [is_self_blk s] d0) (D17b.ASU.MokA.MokCapsA.CAPS Xdrv) Hc)| |].
    2: { intros d s0 mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s0 mo RNG A k HB. exact HB. }
    intros C a g E.
    pose proof (D17b.ASU.MokA.MokInfCapsI.bend_caps Xdrv d0 s z a g C E) as HB.
    destruct (ZArmsInf5.inflateBackEnd_runF s z (d_alloc_n d0) (d_sched32 d0) (d_cfg d0))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & HF).
    rewrite E2 in E. injection E as Ea Eg. rewrite Eg in Hlog.
    split; [| split; [| intros ps Hl; exact (HB ps Hl)]].
    - rewrite Hlog, HF. cbn [map rev app]. apply D17b.ASU.MokA.MokCapsA.LOGOK_frees. repeat constructor.
    - rewrite Hlog, HF. cbn [map rev app D17b.ASU.MokA.MokLogicA.nlarge]. lia.
  Qed.
  Lemma hm_DB : forall st z zc flush hd slot n Xdrv kb c j, 0 <= c -> 1 <= j -> OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 1) (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflate_hm ivar_16 hk st zc flush hd))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\ forall n',
         D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd (fst r))) (fst (fst r))); h_n := n' |})))).
  Proof.
    intros st z zc flush hd slot n Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsInf6.inflate_hm_runN st zc flush hd HO) Hc ltac:(lia)).
    - cbn [length]. unfold RSimD.ARM_ROOM. lia.
    - intros d [[C Ht] _]. exact (conj C Ht).
    - intros d0 a g ps [[C [H0 Hj0]] Hs] E Hl HT. split; [exact HT|]. pose proof p31_32. intros n'.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (D17b.ASU.MokA.MokInfCapsI.hm_store_caps Xdrv d0 slot z st n zc flush hd a g C Hs HO H0 Hlt E ps Hl n').
  Qed.
  Local Notation ZSTEP := (ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Local Ltac vmp L := eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [eapply L; try eassumption|].
  Theorem arm24_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 24%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvR : D17b.ASU.MokA.MokPrimA.vstable (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d))
      by (apply D17b.ASU.MokA.MokPrimA.vstable_and; [exact HvC| apply D17b.ASU.MokA.MokPrimA.HR_vm]).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_back, DslZlibD.znote. cbv zeta.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros wbc.
    vmp D17b.ASU.MokA.MokPrimA.VMP_flag. intros prefeed.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t. cbv beta.
    destruct (negb (zt_in_ok t && zt_win_ok t)).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [Hc _]; exact Hc]. }
    vmp D17b.ASU.MokA.MokPrimA.VMP_stage. intros inb. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (binit_DB zstrm0 (8 + Z.of_N wbc) Xdrv kb 7 64); lia| |].
      - intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia|].
        intros [Hc Hr]. split; [exact Hc| exact (HR_TKR _ Hr)].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [[os z1] rc0]. cbn [fst snd].
    destruct os as [st|]; cbv beta iota.
    2: { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb 7 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv));
           [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [_ Hc]; exact Hc]
            | intros a d s mo RNG A k HB; exact HB].
         vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
         eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 7 (D17b.ASU.MokA.MokCapsA.capsp Xdrv [is_self_blk st]) d s mo RNG A k /\ rc0 = Z_OK);
      [| intros d s mo RNG A k (HD & (_ & Erc & Hc) & H1 & H2);
         split; [split; [exact HD| split; [exact Hc| split; assumption]]| exact Erc]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros Erc.
    destruct (Z.eqb_spec rc0 Z_OK) as [_|Nrc]; [|contradiction]. cbn [negb].
    assert (HvB : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.capsp Xdrv [is_self_blk st])) by exact (capsp_vm Xdrv _).
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t1. cbv zeta.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tput. intros u. cbv beta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { lazymatch goal with |- dspecT _ (ZLIFT (fun hk => inflateBackEnd_m hk ?s ?zz)) _ =>
        eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (bend_DB s zz Xdrv kb 7); lia| |];
        [ intros d s0 mo RNG A k HB; destruct prefeed; rewrite ZArmsInf5.ibr_self; exact HB
        | intros a d s0 mo RNG A k HB; exact HB ] end. }
    intros [u' rce]. cbv beta iota.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u2.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u3.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem ARM_T_24 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 24%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR RPR OWNA_so HREQ.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm24_DB]. Qed.
  Lemma flaws_capsP : forall Xdrv P, (length P <= 10)%nat -> D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (D17b.ASU.MokA.MokCapsA.capsp Xdrv P).
  Proof.
    intros Xdrv P HP. eapply D17b.ASU.MokA.MokCapsKitA.flaws_capsp; [..| exact HP].
    all: first [ exact D17b.ASU.MokA.MokCapsA.CAPS_VM_ok | exact D17b.ASU.MokA.MokCapsA.SET_ok | exact D17b.ASU.MokA.MokCapsA.CLR_ok | exact D17b.ASU.MokA.MokCapsA.ZLIFT_ok
               | exact (D17b.ASU.MokA.MokCapsA.ARENA_ok REQOK HAR) ].
  Qed.
  Lemma flaws_tick : forall Xdrv F (Pt : Z -> Prop), D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv F ->
    D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (fun d => F d /\ Pt (d_alloc_n d)).
  Proof.
    intros Xdrv F Pt HF. constructor.
    - intros d d' [Hf Hp] Hv. split; [exact (D17b.ASU.MokA.MokPrimA.fl_vm _ _ _ _ HF d d' Hf Hv)|].
      destruct Hv as (_ & _ & _ & _ & Ha & _). rewrite Ha. exact Hp.
    - intros n p d X [Hf Hp] HX Hn Hl. destruct (D17b.ASU.MokA.MokPrimA.fl_arena _ _ _ _ HF n p d X Hf HX Hn Hl) as [HR Hf'].
      split; [exact HR| split; [exact Hf'| exact Hp]].
    - intros d i [Hf Hp] Hl. split; [exact (D17b.ASU.MokA.MokPrimA.fl_clr _ _ _ _ HF d i Hf Hl)| exact Hp].
    - intros d i e [Hf Hp] Hk0 Hl Hk Hb. split; [exact (D17b.ASU.MokA.MokPrimA.fl_put _ _ _ _ HF d i e Hf Hk0 Hl Hk Hb)| exact Hp].
    - intros d i z ds a g [Hf Hp] Hpi E.
      destruct (D17b.ASU.MokA.MokPrimA.fl_kill_def _ _ _ _ HF d i z ds a g Hf Hpi E) as [HLo HLF].
      split; [exact HLo|]. intros ps Hlen. split; [exact (HLF ps Hlen)|]. rewrite rplay_alloc.
      destruct (ZLogFacts.deflateEnd_log ZHooksD.req_fa ZHooksD.G0 ds (mkZCall [] 0 z)
                  (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) []))
        as [r Hr].
      rewrite Hr in E. injection E as Ea Eg. subst g. destruct (deflateStateCheck ds); exact Hp.
    - intros d i z st a g [Hf Hp] Hpi E.
      destruct (D17b.ASU.MokA.MokPrimA.fl_kill_inf _ _ _ _ HF d i z st a g Hf Hpi E) as [HLo HLF].
      split; [exact HLo|]. intros ps Hlen. split; [exact (HLF ps Hlen)|]. rewrite rplay_alloc.
      destruct (ZLogFacts.inflateEnd_log ZHooksD.req_fa ZHooksD.G0 st (mkZCall [] 0 z)
                  (ZHooksD.mkG (d_alloc_n (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_sched32 (D17b.ASU.MokA.MokPrimA.hclr i d)) (d_cfg (D17b.ASU.MokA.MokPrimA.hclr i d)) []))
        as [r Hr].
      rewrite Hr in E. injection E as Ea Eg. subst g. destruct (inflateStateCheck st); exact Hp.
  Qed.
  Lemma flaws_capsT : forall Xdrv P j, (length P <= 10)%nat ->
    D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK Xdrv (fun d => D17b.ASU.MokA.MokCapsA.capsp Xdrv P d /\ TKR j d).
  Proof.
    intros Xdrv P j HP. exact (flaws_tick Xdrv _ (fun t => 0 <= t /\ t + j < 2 ^ 31) (flaws_capsP Xdrv P HP)).
  Qed.
  Definition WI (r : option ZArmsGen.infh) (d : DS) : Prop :=
    match r with
    | Some (slot, hn, z, st) =>
        nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
        /\ OIdef.OI_D (ZO_inf z st)
    | None => True
    end.
  Lemma WI_vm : forall r, D17b.ASU.MokA.MokPrimA.vstable (WI r).
  Proof.
    intros [[[[slot hn] z] st]|] d d' Hw Hv; [|exact I]. cbn [WI] in Hw |- *.
    destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hw.
  Qed.
  Lemma OKH_nthN : forall (hs : list (handle zobj)) slot o,
    RSimD.OKH hs -> h_p (nthN slot hs h_empty) = Some o -> OIdef.OI_D o.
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
  Lemma hget_slot : forall L kind Xdrv kb c F, D17b.ASU.MokA.MokPrimA.vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) L kind)
      (fun r d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\
         match r with Some (slot, e) => e = nthN slot (d_h d) h_empty /\ h_kind e = kind | None => True end).
  Proof.
    intros L kind Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_choice; try eassumption|]. intros start.
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure. intros d s mo RNG A k HB.
    split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|].
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d)) as [slot|] eqn:Es; cbn [fst snd].
    - split; [exact HB|]. split; [reflexivity| exact (hscan_kind _ _ _ _ _ _ _ Es)].
    - split; [exact HB| exact I].
  Qed.
  Local Notation WANT := (ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa).
  Theorem want_inf_DB : forall Xdrv kb c j, 0 <= c -> 1 <= j ->
    dspecT (DB Xdrv kb (c + 2) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d)) WANT
           (fun r => DB Xdrv kb c (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (j - 1) d) /\ WI r d)).
  Proof.
    intros Xdrv kb c j Hc Hj.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvF : D17b.ASU.MokA.MokPrimA.vstable (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))
      by (apply D17b.ASU.MokA.MokPrimA.vstable_and; [exact HvC| apply TKR_vm]).
    unfold ZArmsGen.want_inf, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (hget_slot _ _ Xdrv kb (c + 2) _ HvF)|].
    intros g. cbv beta. destruct g as [[slot e]|].
    -
      destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st]|];
        try (apply D17b.ASU.MokA.MokLogicA.dspecT_ret; intros d s mo RNG A k [HB _];
             split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|];
             eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB];
             [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]).
      apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k [HB [He Hk]].
      split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|].
      destruct HB as (HD & [HC HT] & H1 & H2).
      split; [exact HD|]. split; [| split; lia].
      split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]|].
      cbn [WI]. split.
      + rewrite <- He. destruct e as [ek ep en]. cbn [h_kind h_p h_n] in Hp, Hk |- *. subst ek ep. reflexivity.
      + apply (OKH_nthN (d_h d) slot); [exact (D17b.ASU.MokA.MokCapsA.cp_okh _ _ _ HC)|]. rewrite <- He. exact Hp.
    -
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb (c + 2) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d));
        [| intros d s mo RNG A k Hq; exact (proj1 Hq)| intros a d s mo RNG A k Hq; exact Hq].
      assert (Z1 : dspecT (DB Xdrv kb (c + 1 + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                             (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                     (fun _ => DB Xdrv kb (c + 1) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d))).
      { eapply D17b.ASU.MokA.MokPrimA.zalloc_DBa.
        all: first [ eassumption | lia
                   | (eapply D17b.ASU.MokA.MokPrimA.flaws_alaws; apply (flaws_capsT Xdrv [] j); cbn [length]; lia) ]. }
      eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
      { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
        intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
        pose proof (D17b.ASU.MokA.MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))). lia. }
      intros ok. cbv beta.
      destruct (negb ok).
      { apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|].
        eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB];
          [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]. }
      vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros bs.
      vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros md. cbv zeta.
      eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (init2_DB _ _ Xdrv kb c j Hc Hj)|].
      intros [os zr]. cbv beta iota. cbn [fst snd].
      destruct os as [st|].
      2: { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb c (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (j - 1) d));
             [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB];
                [lia| intros [HT HC]; exact (conj HC HT)]
              | intros a d s mo RNG A k HB; exact HB].
           assert (HvF1 : D17b.ASU.MokA.MokPrimA.vstable (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (j - 1) d))
             by (apply D17b.ASU.MokA.MokPrimA.vstable_and; [exact HvC| apply TKR_vm]).
           vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
           apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|].
           eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; split; [exact Hf| exact I]]. }
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
        (P := fun d s mo RNG A k =>
                DB Xdrv kb c (fun d => D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks st) d /\ TKR (j - 1) d) d s mo RNG A k
                /\ (zr_rc zr = Z_OK /\ OIdef.OI_D (ZO_inf (zr_strm zr) st)));
        [| intros d s mo RNG A k (HD & (HT & Hrc & HO & HC) & H1 & H2);
           split; [split; [exact HD| split; [exact (conj HC HT)| split; assumption]]| exact (conj Hrc HO)]
         | intros a d s mo RNG A k HB; exact HB].
      apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros [Hrc HO].
      assert (HvP : D17b.ASU.MokA.MokPrimA.vstable (fun d => D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks st) d /\ TKR (j - 1) d))
        by (apply D17b.ASU.MokA.MokPrimA.vstable_and; [apply capsp_vm| apply TKR_vm]).
      vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
      rewrite Hrc, Z.eqb_refl. cbv beta iota zeta.
      lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ ?n0] =>
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with
          (Q1 := fun slot => DB Xdrv kb c (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (j - 1) d) /\
                   nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) st); h_n := n0 |}))
      end.
      { eapply D17b.ASU.MokA.MokPrimA.hput_lib_DB; [exact RPR| exact Hc| |].
        - apply (flaws_capsT Xdrv _ (j - 1)).
          pose proof (D17b.ASU.MokA.MokCapsKitA.obj_blks_len (Some (ZO_inf (zr_strm zr) st))) as Hl5.
          cbn [LibInvD.obj_blks] in Hl5. lia.
        - intros d i [HC HT] Hk0 Hi.
          assert (Hk : K_INF <> 0) by (cbv; discriminate).
          assert (Hl : D17b.ASU.MokA.MokPrimA.libp (Some (ZO_inf (zr_strm zr) st)) = true) by reflexivity.
          assert (Hpm : Permutation (LibInvD.obj_blks (Some (ZO_inf (zr_strm zr) st))) (LibInvD.inf_blks st))
            by apply Permutation_refl.
          edestruct D17b.ASU.MokA.MokCapsKitA.put_lib_caps as [HC' Hs]; [exact D17b.ASU.MokA.MokCapsA.SET_ok| exact HC| exact Hk0| exact Hi| exact Hk
                                                         | exact Hl| exact HO| exact Hpm|].
          split; [split; [exact HC'| exact HT]| exact Hs]. }
      intros slot. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
      split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|].
      eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia|].
      intros [[HC HT] Hs]. split; [split; [exact HC| exact HT]|]. cbn [WI]. split; [exact Hs| exact HO].
  Qed.
  Local Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  Lemma VMP_note_msg : forall z, VMP (ZArmsGen.note_msg (ptr:=aptr) psa_so set_so_psa z).
  Proof.
    intros z. unfold ZArmsGen.note_msg, DslZlibD.znote, DslZlibD.zreport.
    destruct (_ =? _); [eapply D17b.ASU.MokA.MokPrimA.VMP_note| eapply D17b.ASU.MokA.MokPrimA.VMP_report]; eassumption.
  Qed.
  Lemma VMP_note_counters : forall z, VMP (ZArmsGen.note_counters (ptr:=aptr) psa_so set_so_psa z).
  Proof. intros z. unfold ZArmsGen.note_counters, DslZlibD.znote. eapply D17b.ASU.MokA.MokPrimA.VMP_note; eassumption. Qed.
  Lemma VMP_report_ihdr : forall what, VMP (ZArmsGen.report_ihdr (ptr:=aptr) psa_so set_so_psa what).
  Proof.
    intros what. unfold ZArmsGen.report_ihdr, DslZlibD.znote, DslZlibD.zreport.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption|]. intros t.
    destruct (zt_ihdr t =? 0); [apply D17b.ASU.MokA.MokPrimA.VMP_ret'|]. cbv zeta.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_note; eassumption|]. intros u.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [destruct (ib_extra _); [eapply D17b.ASU.MokA.MokPrimA.VMP_report; eassumption| apply D17b.ASU.MokA.MokPrimA.VMP_ret']|].
    intros u'.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [destruct (ib_name _); [eapply D17b.ASU.MokA.MokPrimA.VMP_report; eassumption| apply D17b.ASU.MokA.MokPrimA.VMP_ret']|].
    intros u''. destruct (ib_comm _); [eapply D17b.ASU.MokA.MokPrimA.VMP_report; eassumption| apply D17b.ASU.MokA.MokPrimA.VMP_ret'].
  Qed.
  Lemma VMP_hd_get : forall id, VMP (ZArmsGen.hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold ZArmsGen.hd_get.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption| intros t; apply D17b.ASU.MokA.MokPrimA.VMP_ret'].
  Qed.
  Lemma VMP_hd_put : forall id h, VMP (ZArmsGen.hd_put (St:=PStateA) (ptr:=aptr) id h).
  Proof.
    intros id h. unfold ZArmsGen.hd_put.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption| intros t; eapply D17b.ASU.MokA.MokPrimA.VMP_tput; eassumption].
  Qed.
  Lemma VMP_ib_put : forall id b, VMP (ZArmsGen.ib_put (St:=PStateA) (ptr:=aptr) id b).
  Proof.
    intros id b. unfold ZArmsGen.ib_put.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption| intros t; eapply D17b.ASU.MokA.MokPrimA.VMP_tput; eassumption].
  Qed.
  Lemma VMP_hd_new : forall h, VMP (ZArmsGen.hd_new (St:=PStateA) (ptr:=aptr) h).
  Proof.
    intros h. unfold ZArmsGen.hd_new.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption|]. intros t.
    destruct (zt_new_head t h) as [id t']. cbv beta iota.
    apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tput; eassumption| intros u; apply D17b.ASU.MokA.MokPrimA.VMP_ret'].
  Qed.
  Lemma VMP_hd_put_sync : forall id h, VMP (ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptr) id h).
  Proof.
    intros id h. unfold ZArmsGen.hd_put_sync, ZArmsGen.hd_put.
    destruct (id =? 0); [apply D17b.ASU.MokA.MokPrimA.VMP_ret'|].
    apply D17b.ASU.MokA.MokPrimA.VMP_bind.
    - apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption| intros t; eapply D17b.ASU.MokA.MokPrimA.VMP_tput; eassumption].
    - intros u. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [eapply D17b.ASU.MokA.MokPrimA.VMP_tget; eassumption| intros t; eapply D17b.ASU.MokA.MokPrimA.VMP_tput; eassumption].
  Qed.
  Lemma hstore_DB2 : forall slot kind o n Xdrv kb c (F F' : DS -> Prop),
    (forall d, F d -> F' (sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some o; h_n := n |}))) ->
    dspecT (DB Xdrv kb c F) (ZArmsGen.hstore (St:=PStateA) (ptr:=aptr) slot kind o n) (fun _ => DB Xdrv kb c F').
  Proof.
    intros slot kind o n Xdrv kb c F F' HS. unfold ZArmsGen.hstore. apply D17b.ASU.MokA.MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [eapply D17b.ASU.MokA.MokPrimA.DINV_acct; exact HD|].
    split; [eapply D17b.ASU.MokA.MokPrimA.DINV_blocks; [exact HD| reflexivity| reflexivity]|].
    split; [exact (HS d Hf)| split; assumption].
  Qed.
  Lemma vstable_slot : forall (F : DS -> Prop) slot e, D17b.ASU.MokA.MokPrimA.vstable F ->
    D17b.ASU.MokA.MokPrimA.vstable (fun d => F d /\ nthN slot (d_h d) h_empty = e).
  Proof.
    intros F slot e HF d d' [Hf Hs] Hv. split; [exact (HF d d' Hf Hv)|].
    destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hs.
  Qed.
  Lemma vstable_store : forall Xdrv slot (e : Z -> handle zobj),
    D17b.ASU.MokA.MokPrimA.vstable (fun d => forall n', D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d) (e n')))).
  Proof.
    intros Xdrv slot e d d' Hd Hv n'.
    destruct Hv as (Ha & Hl & Hb & Hh & Hn & Hp). rewrite Hh.
    apply (capsp_vm Xdrv [] (sd_h d (set_nthN slot (d_h d) (e n'))) _ (Hd n')).
    unfold D17b.ASU.MokA.MokPrimA.vmeq. destruct d, d'. cbn in *. repeat split; assumption.
  Qed.
  Lemma want_inf_8 : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) WANT
           (fun r => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ WI r d)).
  Proof.
    intros Xdrv kb. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (want_inf_DB Xdrv kb 6 64); lia| |intros a d s mo RNG A k HB; exact HB].
    intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [HC Hr]; exact (conj HC (HR_TKR _ Hr))].
  Qed.
  Lemma vstable_W : forall Xdrv w, D17b.ASU.MokA.MokPrimA.vstable (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ WI w d).
  Proof.
    intros Xdrv w. apply D17b.ASU.MokA.MokPrimA.vstable_and; [apply D17b.ASU.MokA.MokPrimA.vstable_and; [exact (capsp_vm Xdrv [])| apply TKR_vm]| apply WI_vm].
  Qed.
  Theorem arm21_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 21%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_query_r2, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    cbv zeta.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u'.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC].
  Qed.
  Theorem arm20_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 20%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_push, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (negb (zt_in_ok t && zt_out_ok t)).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (D17b.ASU.MokA.MokPrimA.vstable_and _ _ HvC (TKR_vm (64 - 1)))) as HvS.
    vmp D17b.ASU.MokA.MokPrimA.VMP_stage. intros inb.
    vmp D17b.ASU.MokA.MokPrimA.VMP_bounded. intros oc.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros fl. cbv zeta.
    vmp VMP_hd_get. intros hd.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (hm_DB st z _ _ hd slot hn Xdrv kb 5 (64 - 1)); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [[st' zr] hd']. cbn [fst snd]. cbv beta iota zeta.
    pose proof (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (TKR_vm (64 - 1 - 1))
                  (vstable_store Xdrv slot (fun n' => {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) st'); h_n := n' |})))
      as HvT.
    vmp VMP_hd_put_sync. intros u.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 5 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
      intros d [_ HS]. exact (HS hn). }
    intros u1.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u2.
    vmp D17b.ASU.MokA.MokPrimA.VMP_report. intros u3.
    vmp VMP_note_counters. intros u4.
    vmp VMP_note_msg. intros u5.
    vmp VMP_report_ihdr. intros u6.
    assert (KP : dspecT (DB Xdrv kb (4 + 1) (D17b.ASU.MokA.MokCapsA.CAPS Xdrv))
                        (ZArmsD.keepD (amallocD RESV) afreeD K_RAW (zr_output zr))
                        (fun _ => DB Xdrv kb 4 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv))).
    { eapply D17b.ASU.MokA.MokPrimA.keep_DB.
      all: first [ eassumption | lia | exact (flaws_capsP Xdrv [] ltac:(cbn [length]; lia)) | (cbv; discriminate) ]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact KP| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf]. }
    intros u7. eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm23_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 23%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_copy, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & _ & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact HCT| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    assert (Z1 : dspecT (DB Xdrv kb (5 + D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                           (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d))
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                   (fun _ => DB Xdrv kb 5 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d))).
    { eapply D17b.ASU.MokA.MokPrimA.zalloc_DBa.
      all: first [ eassumption | lia
                 | (eapply D17b.ASU.MokA.MokPrimA.flaws_alaws; apply (flaws_capsT Xdrv [] (64 - 1)); cbn [length]; lia) ]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
      pose proof (D17b.ASU.MokA.MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))). lia. }
    intros ok. cbv beta.
    destruct (negb ok).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [HC _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (copy_DB z st Xdrv kb 3 (64 - 1)); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbn [fst snd]. cbv beta iota.
    destruct od as [dd|].
    2: { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb 3 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv));
           [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [_ HC]; exact HC]
            | intros a d s mo RNG A k HB; exact HB].
         vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
         eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 3 (D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks dd)) d s mo RNG A k
            /\ (rc0 = Z_OK /\ OIdef.OI_D (ZO_inf z dd)));
      [| intros d s mo RNG A k (HD & (_ & Erc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact HC| split; assumption]]| exact (conj Erc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros [Erc HO].
    pose proof (capsp_vm Xdrv (LibInvD.inf_blks dd)) as HvP.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
    rewrite Erc, Z.eqb_refl. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 3 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
    { eapply D17b.ASU.MokA.MokPrimA.hput_lib_DB; [exact RPR| lia| |].
      - apply flaws_capsP.
        pose proof (D17b.ASU.MokA.MokCapsKitA.obj_blks_len (Some (ZO_inf z dd))) as Hl5. cbn [LibInvD.obj_blks] in Hl5. lia.
      - intros d i HC Hk0 Hi.
        assert (Hk : K_INF <> 0) by (cbv; discriminate).
        assert (Hl : D17b.ASU.MokA.MokPrimA.libp (Some (ZO_inf z dd)) = true) by reflexivity.
        assert (Hpm : Permutation (LibInvD.obj_blks (Some (ZO_inf z dd))) (LibInvD.inf_blks dd)) by apply Permutation_refl.
        edestruct D17b.ASU.MokA.MokCapsKitA.put_lib_caps as [HC' _]; [exact D17b.ASU.MokA.MokCapsA.SET_ok| exact HC| exact Hk0| exact Hi| exact Hk
                                                       | exact Hl| exact HO| exact Hpm|].
        exact HC'. }
    intros u'. eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem ARM_T_20 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 20%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm20_DB]. Qed.
  Theorem ARM_T_21 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 21%N.
  Proof using rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm21_DB]. Qed.
  Theorem ARM_T_23 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 23%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm23_DB]. Qed.
  Lemma rplay_sd_h : forall (d : DS) log ps t h, sd_h (D17b.ASU.MokA.MokPrimA.rplay d log ps t) h = D17b.ASU.MokA.MokPrimA.rplay (sd_h d h) log ps t.
  Proof. intros d log ps t h. destruct d; reflexivity. Qed.
  Lemma nlarge_ZF : forall F, D17b.ASU.MokA.MokLogicA.nlarge (map ZHooksD.ZF F) = 0.
  Proof. intros F. induction F as [|b F IH]; [reflexivity| exact IH]. Qed.
  Definition RFW {A} (pst : A -> inflate_state) (st : inflate_state) (a : A) (F : list N) : Prop :=
    Permutation (LibInvD.inf_blks st) (F ++ LibInvD.inf_blks (pst a)) /\ (ZArmsInf2.gmodeW st -> ZArmsInf2.gmodeW (pst a)).
  Lemma freeW_caps : forall TA m (pst : TA -> inflate_state) (pz : TA -> zstrm) Xdrv (d : DS) slot z st n a g ps n',
    ArmGrowP.run_lemmaF ZHooksD.req_fa ZHooksD.G0 m (RFW pst st) ->
    D17b.ASU.MokA.MokCapsA.CAPS Xdrv d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    OIdef.OI_D (ZO_inf z st) ->
    m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0)
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
    D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
      (set_nthN slot (d_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
         {| h_kind := K_INF; h_p := Some (ZO_inf (pz a) (pst a)); h_n := n' |})).
  Proof.
    intros TA m pst pz Xdrv d slot z st n a g ps n' RUN C Hs HO E Hl.
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & [Hperm HG]).
    rewrite E2 in E. injection E as <- <-.
    change (d_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g2)) ps (ZHooksD.zg_tick g2))) with (d_h d).
    rewrite rplay_sd_h.
    assert (Hlt : (N.to_nat slot < 16)%nat) by (eapply D17b.ASU.MokA.MokInfCapsI.slot_lt16; [exact C| exact Hs| cbv; discriminate]).
    assert (C1 : D17b.ASU.MokA.MokCapsA.capsp Xdrv F (sd_h d (set_nthN slot (d_h d)
                   {| h_kind := K_INF; h_p := Some (ZO_inf (pz a2) (pst a2)); h_n := n' |}))).
    { apply (D17b.ASU.MokA.MokCapsA.SET_ok Xdrv [] F d slot _ C Hlt).
      - cbv. discriminate.
      - exact (HG HO).
      - intros bs [E0|E0]; discriminate E0.
      - unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite Hs. cbn [h_p LibInvD.obj_blks]. rewrite app_nil_r.
        eapply Permutation_trans; [apply Permutation_app_comm| apply Permutation_sym; exact Hperm]. }
    rewrite Hlog, <- map_rev. rewrite Hlog, <- map_rev in Hl.
    unfold D17b.ASU.MokA.MokPrimA.rplay. rewrite Htk.
    apply (D17b.ASU.MokA.MokCapsA.ZLIFT_ok Xdrv F [] _ _ ps (d_alloc_n d) C1 Hl).
    - apply D17b.ASU.MokA.MokCapsKitA.za_conds_ZF.
    - rewrite D17b.ASU.MokA.MokCapsKitA.za_ids_ZF. constructor.
    - apply Z.le_refl.
    - rewrite app_nil_r. apply D17b.ASU.MokA.MokCapsKitA.kill_perm.
      + exact (proj1 (proj2 (D17b.ASU.MokA.MokCapsA.cp_ids _ _ _ C1))).
      + eapply perm_trans; [exact (D17b.ASU.MokA.MokCapsA.cp_slots _ _ _ C1)|]. apply Permutation_app_head, Permutation_rev.
  Qed.
  Lemma reset2_caps : forall Xdrv (d : DS) slot z st n nwb a g ps n',
    D17b.ASU.MokA.MokCapsA.CAPS Xdrv d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    OIdef.OI_D (ZO_inf z st) ->
    inflateReset2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st z nwb
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) ->
    D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
      (set_nthN slot (d_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
         {| h_kind := K_INF; h_p := Some (ZO_inf (snd (fst a)) (fst (fst a))); h_n := n' |})).
  Proof.
    intros Xdrv d slot z st n nwb a g ps n' C Hs HO E Hl.
    exact (freeW_caps _ (fun hk => inflateReset2_m hk st z nwb) (fun x => fst (fst x)) (fun x => snd (fst x))
             Xdrv d slot z st n a g ps n' (ZArmsInf2.inflateReset2_runF st z nwb) C Hs HO E Hl).
  Qed.
  Lemma freeW_DB : forall TA m (pst : TA -> inflate_state) (pz : TA -> zstrm) st z slot n Xdrv kb c j, 0 <= c ->
    OIdef.OI_D (ZO_inf z st) -> ArmGrowP.run_lemmaF ZHooksD.req_fa ZHooksD.G0 m (RFW pst st) ->
    dspecT (DB Xdrv kb c (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT m)
      (fun x => DB Xdrv kb c (fun d => TKR j d /\ forall n',
         D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (pz x) (pst x)); h_n := n' |})))).
  Proof.
    intros TA m pst pz st z slot n Xdrv kb c j Hc HO RUN. apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR _ ZHooksD.req_fa ZHooksD.G0 _
                 Xdrv kb c 0 d0 _ _ Hc)| |].
    2: { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s mo RNG A k HB. exact HB. }
    intros [[C HT] Hs] a g E.
    destruct (RUN (d_alloc_n d0) (d_sched32 d0) (d_cfg d0))
      as (a2 & g2 & F & E2 & _ & _ & Htk & Hlog & _).
    assert (Eg : g = g2) by (rewrite E2 in E; injection E as _ <-; reflexivity). subst g.
    split; [| split].
    - rewrite Hlog, <- map_rev. apply D17b.ASU.MokA.MokCapsA.LOGOK_frees, D17b.ASU.MokA.MokCapsKitA.frees_only_ZF.
    - rewrite Hlog, D17b.ASU.MokA.MokPrimA.nlarge_rev, nlarge_ZF. lia.
    - intros ps Hl. split.
      + unfold TKR. rewrite rplay_alloc, Htk. exact HT.
      + intros n'. exact (freeW_caps TA m pst pz Xdrv d0 slot z st n a g2 ps n' RUN C Hs HO E Hl).
  Qed.
  Lemma reset2_DB : forall st z nwb slot n Xdrv kb c j, 0 <= c -> OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb c (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflateReset2_m hk st z nwb))
      (fun x => DB Xdrv kb c (fun d => TKR j d /\ forall n',
         D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (snd (fst x)) (fst (fst x))); h_n := n' |})))).
  Proof.
    intros st z nwb slot n Xdrv kb c j Hc HO.
    exact (freeW_DB _ (fun hk => inflateReset2_m hk st z nwb) (fun x => fst (fst x)) (fun x => snd (fst x))
             st z slot n Xdrv kb c j Hc HO (ZArmsInf2.inflateReset2_runF st z nwb)).
  Qed.
  Lemma setdict_store_caps : forall Xdrv (d : DS) slot z st n zc dict a g,
    D17b.ASU.MokA.MokCapsA.capsp Xdrv [] d ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |} ->
    ZArmsInf2.gmodeW st -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^32 ->
    inflateSetDictionary_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st zc dict
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (ZHooksD.zg_log g)) -> forall n',
    D17b.ASU.MokA.MokCapsA.capsp Xdrv []
      (sd_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
         (set_nthN slot (d_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)))
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd a)) (fst a)); h_n := n' |})).
  Proof.
    intros Xdrv d slot z st n zc dict a g C Hs HW H0 Hn E ps Hl n'.
    assert (Hs' : nthN slot (d_h (D17b.ASU.MokA.MokPrimA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) h_empty
                  = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}) by (destruct d; exact Hs).
    destruct (D17b.ASU.MokA.MokInfCapsI.caps_runN 1 _ _ _ _ _ Xdrv [] d a g (ZArmsInf3.inflateSetDictionary_runN st zc dict HW)
                C H0 Hn E ps Hl) as [[HF G]|[HS G]].
    - destruct HF as [Hbl HG].
      apply (D17b.ASU.MokA.MokInfCapsI.store_caps Xdrv [] [] _ slot z st n _ _ n'); [rewrite app_nil_r; exact G| exact Hs'| |].
      + rewrite Hbl. reflexivity.
      + exact (HG HW).
    - destruct HS as [Hbl HG].
      apply (D17b.ASU.MokA.MokInfCapsI.store_caps Xdrv [] (ArmPendP.za_ids (rev (ZHooksD.zg_log g))) _ slot z st n _ _ n');
        [exact G| exact Hs'| exact Hbl|].
      exact (HG HW).
  Qed.
  Lemma setdict_DB : forall st z dict slot n Xdrv kb c j, 0 <= c -> 1 <= j -> OIdef.OI_D (ZO_inf z st) ->
    dspecT (DB Xdrv kb (c + 1) (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := n |}))
      (ZLIFT (fun hk => inflateSetDictionary_m hk st (mkZCall [] 0 z) dict))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 1) d /\ forall n',
         D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d)
            {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm (snd r)) (fst r)); h_n := n' |})))).
  Proof.
    intros st z dict slot n Xdrv kb c j Hc Hj HO.
    apply (zlift_runN_DB 1 _ _ _ _ _ Xdrv kb c [] j _ _
             (ZArmsInf3.inflateSetDictionary_runN st (mkZCall [] 0 z) dict HO) Hc ltac:(lia)).
    - cbn [length]. unfold RSimD.ARM_ROOM. lia.
    - intros d [[C Ht] _]. exact (conj C Ht).
    - intros d0 a g ps [[C [H0 Hj0]] Hs] E Hl HT. split; [exact HT|]. pose proof p31_32. intros n'.
      assert (Hlt : d_alloc_n d0 + 1 < 2 ^ 32) by lia.
      exact (setdict_store_caps Xdrv d0 slot z st n _ dict a g C Hs HO H0 Hlt E ps Hl n').
  Qed.
  Lemma alaws_h : forall Xdrv F (G : list (handle zobj) -> Prop), D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv F ->
    D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv (fun d => F d /\ G (d_h d)).
  Proof.
    intros Xdrv F G HF. constructor.
    - intros d d' [Hf Hg] Hv. split; [exact (D17b.ASU.MokA.MokPrimA.al_vm _ _ _ HF d d' Hf Hv)|].
      destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hg.
    - intros n p d X [Hf Hg] HX Hn Hl. destruct (D17b.ASU.MokA.MokPrimA.al_arena _ _ _ HF n p d X Hf HX Hn Hl) as [HR Hf'].
      split; [exact HR| split; [exact Hf'| exact Hg]].
  Qed.
  Lemma zalloc_DB1 : forall n Xdrv kb c F, 0 <= c -> D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [eapply D17b.ASU.MokA.MokPrimA.zalloc_DBa| |intros a d s mo RNG A k HB; exact HB].
    all: try eassumption.
    intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
    pose proof (D17b.ASU.MokA.MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))). lia.
  Qed.
  Lemma alaws_capsT : forall Xdrv j, D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR j d).
  Proof. intros Xdrv j. eapply D17b.ASU.MokA.MokPrimA.flaws_alaws. apply (flaws_capsT Xdrv [] j). cbn [length]. lia. Qed.
  Theorem arm19_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 19%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_prime, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros b.
    vmp D17b.ASU.MokA.MokPrimA.VMP_u16. intros value. cbv beta zeta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (inflatePrime_m st (-1 + Z.of_N b) value) as [st' rc0] eqn:Ep. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & ((HC & _) & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    destruct (ZArmsInf1.ikp_facts z z st st' (ZArmsInf1.iprime_ikp _ _ _ _ _ Ep) (OIdef.CARq_rqk _ _ (ZArmsInf1.iprime_rq _ _ _ _ _ Ep)) HOI) as [Hbl HO'].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z st') hn Xdrv kb 6 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
      intros d [HC Hs]. apply (D17b.ASU.MokA.MokInfCapsI.store_caps Xdrv [] [] d slot z st hn z st' hn); [exact HC| exact Hs| |exact HO'].
      rewrite Hbl. apply Permutation_refl. }
    intros u. vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u'.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm17_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 17%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_getdict, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (negb (zt_dict_ok t)).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (inflateGetDictionary_m st) as [rc0 dct]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb 6 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv));
      [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [[HC _] _]; exact HC]
       | intros a d s mo RNG A k HB; exact HB].
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 5 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
    { lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end.
      - vmp D17b.ASU.MokA.MokPrimA.VMP_report. intros u'.
        assert (KP : dspecT (DB Xdrv kb (5 + 1) (D17b.ASU.MokA.MokCapsA.CAPS Xdrv))
                            (ZArmsD.keepD (amallocD RESV) afreeD K_RAW dct) (fun _ => DB Xdrv kb 5 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv))).
        { eapply D17b.ASU.MokA.MokPrimA.keep_DB.
          all: first [ eassumption | lia | exact (flaws_capsP Xdrv [] ltac:(cbn [length]; lia)) | (cbv; discriminate) ]. }
        eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact KP| |intros a d s mo RNG A k HB; exact HB].
        intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc]. }
    intros u'. eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm18_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 18%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_header, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    set (G := fun hs : list (handle zobj) =>
                nthN slot hs h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ G (d_h d)) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    pose proof (alaws_h Xdrv _ G (alaws_capsT Xdrv (64 - 1))) as HAL.
    pose proof (D17b.ASU.MokA.MokPrimA.al_vm _ _ _ HAL) as HvG.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (zalloc_DB1 _ Xdrv kb 5 _ ltac:(lia) HAL)| |]|].
    { intros d s mo RNG A k HB. exact HB. }
    { intros a d s mo RNG A k HB. exact HB. }
    intros ok. cbv beta.
    destruct (negb ok).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    vmp D17b.ASU.MokA.MokPrimA.VMP_bounded. intros em.
    vmp D17b.ASU.MokA.MokPrimA.VMP_bounded. intros nm.
    vmp D17b.ASU.MokA.MokPrimA.VMP_bounded. intros cm.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 4 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ G (d_h d))).
    { destruct (em =? 0)%N; [eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 4 _ ltac:(lia) HAL)]. }
    intros eok.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 3 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ G (d_h d))).
    { destruct (nm =? 0)%N; [eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 3 _ ltac:(lia) HAL)]. }
    intros nok.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 2 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\ G (d_h d))).
    { destruct (cm =? 0)%N; [eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hf; exact Hf]| apply (zalloc_DB1 _ Xdrv kb 2 _ ltac:(lia) HAL)]. }
    intros cok. cbv zeta.
    vmp VMP_hd_new. intros hid0.
    vmp VMP_ib_put. intros u1.
    lazymatch goal with |- context [inflateGetHeader_m st hid0 ?hh] =>
      destruct (inflateGetHeader_m st hid0 hh) as [[st' rc0] h'] eqn:Eg end.
    cbv beta iota.
    vmp VMP_hd_put. intros u2.
    destruct (ZArmsInf4.igethdr_facts _ _ _ _ _ _ Eg HOI) as [Hbl GW'].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z st') hn Xdrv kb 2 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
      intros d [[HC _] Hs]. apply (D17b.ASU.MokA.MokInfCapsI.store_caps Xdrv [] [] d slot z st hn z st' hn); [exact HC| exact Hs| |exact GW'].
      rewrite Hbl. apply Permutation_refl. }
    intros u3. vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u4.
    lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end.
    - vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t3.
      vmp D17b.ASU.MokA.MokPrimA.VMP_tput. intros u5.
      eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
    - eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm14_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 14%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvR : D17b.ASU.MokA.MokPrimA.vstable (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d))
      by (apply D17b.ASU.MokA.MokPrimA.vstable_and; [exact HvC| apply D17b.ASU.MokA.MokPrimA.HR_vm]).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_new, DslZlibD.znote. cbv zeta.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros bs.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros md. cbv zeta.
    vmp D17b.ASU.MokA.MokPrimA.VMP_flag. intros plain.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb (7 + 1) (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR 64 d));
      [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [HC Hr]; exact (conj HC (HR_TKR _ Hr))]
       | intros a d s mo RNG A k HB; exact HB].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (zalloc_DB1 _ Xdrv kb 7 _ ltac:(lia) (alaws_capsT Xdrv 64))|]. intros ok. cbv beta.
    destruct (negb ok).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [HC _]; exact HC]. }
    cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (init2_DB _ _ Xdrv kb 6 64); lia| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf]. }
    intros [os zr]. cbv beta iota. cbn [fst snd].
    destruct os as [st|].
    2: { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := DB Xdrv kb 6 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv));
           [| intros d s mo RNG A k HB; eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [_ HC]; exact HC]
            | intros a d s mo RNG A k HB; exact HB].
         vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
         vmp VMP_note_msg. intros u'.
         eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.inf_blks st)) d s mo RNG A k
            /\ (zr_rc zr = Z_OK /\ OIdef.OI_D (ZO_inf (zr_strm zr) st)));
      [| intros d s mo RNG A k (HD & (_ & Hrc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact HC| split; assumption]]| exact (conj Hrc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros [Hrc HO].
    pose proof (capsp_vm Xdrv (LibInvD.inf_blks st)) as HvP.
    vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u.
    rewrite Hrc, Z.eqb_refl. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 6 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
    { eapply D17b.ASU.MokA.MokPrimA.hput_lib_DB; [exact RPR| lia| |].
      - apply flaws_capsP.
        pose proof (D17b.ASU.MokA.MokCapsKitA.obj_blks_len (Some (ZO_inf (zr_strm zr) st))) as Hl5. cbn [LibInvD.obj_blks] in Hl5. lia.
      - intros d i HC Hk0 Hi.
        assert (Hk : K_INF <> 0) by (cbv; discriminate).
        assert (Hl : D17b.ASU.MokA.MokPrimA.libp (Some (ZO_inf (zr_strm zr) st)) = true) by reflexivity.
        assert (Hpm : Permutation (LibInvD.obj_blks (Some (ZO_inf (zr_strm zr) st))) (LibInvD.inf_blks st))
          by apply Permutation_refl.
        edestruct D17b.ASU.MokA.MokCapsKitA.put_lib_caps as [HC' _]; [exact D17b.ASU.MokA.MokCapsA.SET_ok| exact HC| exact Hk0| exact Hi| exact Hk
                                                       | exact Hl| exact HO| exact Hpm|].
        exact HC'. }
    intros slot. eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm15_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 15%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_reset_r2, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros which. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI. cbv zeta.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (D17b.ASU.MokA.MokPrimA.vstable_and _ _ HvC (TKR_vm (64 - 1)))) as HvS.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with
      (Q1 := fun r => DB Xdrv kb 6 (fun d =>
               match r with (st', z', _, _, hn') =>
                 D17b.ASU.MokA.MokCapsA.CAPS Xdrv (sd_h d (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' st'); h_n := hn' |}))
               end)).
    { destruct (which =? 0)%N.
      -
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
          [apply (freeW_DB _ (fun hk => InflateSync.inflateResetH_m hk st z) (fun x => fst (fst x)) (fun x => snd (fst x))
                    st z slot hn Xdrv kb 6 (64 - 1) ltac:(lia) HOI (ZArmsInf2.inflateResetH_runF st z))|].
        intros [[st' z'] rc0]. cbn [fst snd]. cbv beta iota.
        apply D17b.ASU.MokA.MokLogicA.dspecT_ret; intros d s mo RNG A k HB; split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|];
          eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [_ HS]; cbv beta iota; apply HS].
      - vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros bs.
        vmp D17b.ASU.MokA.MokPrimA.VMP_choice. intros md. cbv zeta.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (reset2_DB st z _ slot hn Xdrv kb 6 (64 - 1) ltac:(lia) HOI)|].
        intros [[st' z'] rc0]. cbn [fst snd]. cbv beta iota.
        lazymatch goal with |- context [if ?bb then _ else _] => destruct bb end;
          (apply D17b.ASU.MokA.MokLogicA.dspecT_ret; intros d s mo RNG A k HB; split; [eapply D17b.ASU.MokA.MokPrimA.DB_acct; exact HB|];
           eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros [_ HS]; cbv beta iota; apply HS]). }
    intros [[[[st' z'] rc0] wb'] hn']. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf z' st') hn' Xdrv kb 6 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)). intros d HS. exact HS. }
    intros u. vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u'.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm22_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 22%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_sync_r2, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (negb (zt_in_ok t)).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (D17b.ASU.MokA.MokPrimA.vstable_and _ _ HvC (TKR_vm (64 - 1)))) as HvS.
    vmp D17b.ASU.MokA.MokPrimA.VMP_stage. intros inb. cbv beta zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (freeW_DB _ (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk st (mkZCall inb 0 z)) (fun x => fst x)
                (fun x => zr_strm (snd x)) st z slot hn Xdrv kb 6 (64 - 1) ltac:(lia) HOI
                (ZArmsInf2.inflateSync14_runF st (mkZCall inb 0 z)))|].
    intros [st' zr]. cbn [fst snd]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 6 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
      intros d [_ HS]. exact (HS hn). }
    intros u. vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u'.
    vmp VMP_note_msg. intros u2.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem arm16_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (ZSTEP 16%N)
           (fun _ => DB Xdrv kb 0 (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
  Proof.
    intros Xdrv kb.
    assert (HvC : D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_setdict, DslZlibD.znote. cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_inf_8|]. intros w. cbv beta.
    pose proof (vstable_W Xdrv w) as HvW.
    vmp D17b.ASU.MokA.MokPrimA.VMP_tget. intros t. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    destruct (negb (zt_dict_ok t)).
    { eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d [[HC _] _]; exact HC]. }
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 6 (fun d => (D17b.ASU.MokA.MokCapsA.CAPS Xdrv d /\ TKR (64 - 1) d) /\
              nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}) d s mo RNG A k
            /\ OIdef.OI_D (ZO_inf z st));
      [| intros d s mo RNG A k (HD & (HCT & Hs & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HCT Hs)| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_r. intros HOI.
    pose proof (vstable_slot _ slot {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hn |}
                  (D17b.ASU.MokA.MokPrimA.vstable_and _ _ HvC (TKR_vm (64 - 1)))) as HvS.
    vmp D17b.ASU.MokA.MokPrimA.VMP_stage. intros dct. cbv beta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (setdict_DB st z dct slot hn Xdrv kb 5 (64 - 1)); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [st' zr]. cbn [fst snd]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (hstore_DB2 slot K_INF (ZO_inf (zr_strm zr) st') hn Xdrv kb 5 _ (D17b.ASU.MokA.MokCapsA.CAPS Xdrv)).
      intros d [_ HS]. exact (HS hn). }
    intros u. vmp D17b.ASU.MokA.MokPrimA.VMP_note. intros u'.
    vmp VMP_note_msg. intros u2.
    eapply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| intros d Hc; exact Hc].
  Qed.
  Theorem ARM_T_14 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 14%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm14_DB]. Qed.
  Theorem ARM_T_15 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 15%N.
  Proof using rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm15_DB]. Qed.
  Theorem ARM_T_16 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 16%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm16_DB]. Qed.
  Theorem ARM_T_17 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 17%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm17_DB]. Qed.
  Theorem ARM_T_18 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 18%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm18_DB]. Qed.
  Theorem ARM_T_19 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 19%N.
  Proof using NMAX rc RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm19_DB]. Qed.
  Theorem ARM_T_22 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA D17b.ASU.MokA.MokCapsA.CAPS 8 ZSTEP 22%N.
  Proof using rc NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR RPR OWNA_so HREQ HAR.
    eapply D17b.ASU.MokA.MokPrimA.ARM_T_of_DB with (c := 0); [lia| lia| exact arm22_DB]. Qed.
End Glue.
