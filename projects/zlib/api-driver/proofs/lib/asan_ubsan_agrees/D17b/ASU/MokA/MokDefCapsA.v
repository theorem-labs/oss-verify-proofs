From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokCapsA MokPrimA MokInfCapsI MokWantD2 MokArmsDef2.
Import ListNotations.
Open Scope Z_scope.
Section DefCaps.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Hypothesis HREQ : D17b.ASU.MokA.MokCapsA.REQ_ROOM REQOK.
  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  Lemma logok_run5 : forall Xdrv (d : DS) log, D17b.ASU.MokA.MokCapsA.CAPS Xdrv d ->
    Forall ZLiftFacts.req_okT log -> (D17b.ASU.MokA.MokLogicA.nZA log <= 5)%nat -> LOGOK Xdrv d log.
  Proof.
    intros Xdrv d log C HF Hn.
    apply (D17b.ASU.MokA.MokCapsA.ROOM_ok REQOK HREQ Xdrv [] d log C).
    - eapply Forall_impl; [| exact HF]. intros [b r|t|b] He; exact He.
    - pose proof (D17b.ASU.MokA.MokCapsA.capsp_blocks_len _ _ _ C) as BL. cbn [length] in BL.
      assert (LR : D17b.ASU.MokA.MokCapsA.LIBROOM = 90) by reflexivity. rewrite LR. lia.
  Qed.
  Lemma run5_logok : forall {A} (m : zhooks zghost -> SM zghost A) Rf Rs Xdrv (d : DS) a g,
    ArmPendP.run_lemmaN 5 req_fa G0 m Rf Rs -> D17b.ASU.MokA.MokCapsA.CAPS Xdrv d -> 0 <= d_alloc_n d -> d_alloc_n d + 5 < 2 ^ 32 ->
    m (hooksD req_fa G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g)).
  Proof.
    intros A m Rf Rs Xdrv d a g RUN C H0 Hn E.
    destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a2 & g2 & E2 & _ & _ & CASES).
    rewrite E2 in E. injection E as <- <-.
    destruct CASES as [[LT _]|(CH & LEN & _ & _)].
    - destruct LT as [_ _ _ Hreq Hnza _].
      apply logok_run5; [exact C| apply Forall_rev; exact Hreq|].
      rewrite D17b.ASU.MokA.MokInfCapsI.nZA_eq, ZLiftFacts.nZA_rev. lia.
    - apply logok_run5; [exact C| |].
      + pose proof (D17b.ASU.MokA.MokInfCapsI.chrono_zlift _ 0 _ CH H0 ltac:(rewrite length_rev; cbn [Z.of_nat]; lia)) as F.
        eapply Forall_impl; [| exact F]. intros [b r|t|b] He; try exact I. exact (proj1 He).
      + rewrite D17b.ASU.MokA.MokInfCapsI.nZA_eq, (ArmPendP.chrono_nZA _ 0 _ CH), length_rev. lia.
  Qed.
  Theorem init_def_A : forall Xdrv (d : DS) lvl wb ml st a g, D17b.ASU.MokA.MokCapsA.CAPS Xdrv d -> D17b.ASU.MokA.MokPrimA.HR d ->
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) ->
         D17b.ASU.MokA.MokWantD2.IDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).
  Proof using REQOK HREQ.
    intros Xdrv d lvl wb ml st a g C (H0 & Hh) E.
    change (0 <= d_alloc_n d) in H0. change (d_alloc_n d + 64 < 2147483648) in Hh.
    assert (H5 : d_alloc_n d + 5 < 2 ^ 32) by (change (2 ^ 32) with 4294967296; lia).
    pose proof (ZWant.deflateInit2_runN (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st) as RUN.
    split; [exact (run5_logok _ _ _ Xdrv d a g RUN C H0 H5 E)|].
    intros ps Hl.
    destruct (D17b.ASU.MokA.MokInfCapsI.caps_runN 5 _ _ _ _ _ Xdrv [] d a g RUN C H0 H5 E ps Hl) as [[HF G]|[HS G]].
    - unfold D17b.ASU.MokA.MokWantD2.IDF. unfold ZWant.RDf in HF. rewrite HF. exact G.
    - destruct HS as (Hbad & Hs & Hrc & Hbl & Hdl & Hdz). unfold D17b.ASU.MokA.MokWantD2.IDF. rewrite Hs.
      split; [exact Hrc|]. split; [split; [exact Hdl| exact Hdz]|]. cbn [app] in G. rewrite Hbl. exact G.
  Qed.
  Theorem copy_def_A : forall Xdrv (d : DS) z ds a g, D17b.ASU.MokA.MokCapsA.CAPS Xdrv d -> D17b.ASU.MokA.MokWantD2.TB d ->
    OIdef.OI_D (ZO_def z ds) ->
    Api14.deflateCopy14_m (hooksD req_fa G0) ds (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) ->
         D17b.ASU.MokA.MokArmsDef2.CDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).
  Proof using REQOK HREQ.
    intros Xdrv d z ds a g C HT (Hd & Hz) E. unfold D17b.ASU.MokA.MokWantD2.TB in HT.
    change (0 <= d_alloc_n d <= 2147483648 - 60) in HT.
    assert (H0 : 0 <= d_alloc_n d) by lia.
    assert (H5 : d_alloc_n d + 5 < 2 ^ 32) by (change (2 ^ 32) with 4294967296; lia).
    pose proof (ZArmsDef4.deflateCopy_runN ds Hd Hz) as RUN.
    split; [exact (run5_logok _ _ _ Xdrv d a g RUN C H0 H5 E)|].
    intros ps Hl.
    destruct (D17b.ASU.MokA.MokInfCapsI.caps_runN 5 _ _ _ _ _ Xdrv [] d a g RUN C H0 H5 E ps Hl) as [[HF G]|[HS G]].
    - unfold D17b.ASU.MokA.MokArmsDef2.CDF. unfold ZArmsDef4.CRf in HF. rewrite HF. exact G.
    - destruct HS as (dd & Hs & Hrc & Hbl & Hdl & Hdz). unfold D17b.ASU.MokA.MokArmsDef2.CDF. rewrite Hs.
      split; [exact Hrc|]. split; [split; [exact Hdl| exact Hdz]|]. cbn [app] in G. rewrite Hbl. exact G.
  Qed.
End DefCaps.
