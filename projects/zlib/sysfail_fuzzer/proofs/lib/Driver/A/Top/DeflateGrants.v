(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokDefLogA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require InflateGrants DeflateCost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZWant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsDef4S ZArmsDef3S ZArmsDef2S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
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
  #[local] Abbreviation TKR := (InflateGrants.TKR ceiling).
  #[local] Abbreviation TKR_vm := (InflateGrants.TKR_vm ceiling).
  #[local] Abbreviation TKR_weak := (InflateGrants.TKR_weak ceiling).
  #[local] Abbreviation arena_capsT := (InflateGrants.arena_capsT REQOK HREQ HAR ceiling).
  #[local] Abbreviation flaws_capsP := (InflateGrants.flaws_capsP REQOK HREQ HAR).
  #[local] Abbreviation zlift_runN_DB := (InflateGrants.zlift_runN_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK RPR HREQ ceiling ceiling_ok).
  #[local] Abbreviation hget_slot := (InflateGrants.hget_slot NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation capsp_vm := (InflateGrants.capsp_vm ).
  #[local] Abbreviation OKH_nthN := (InflateGrants.OKH_nthN ).
  #[local] Abbreviation end_vm := (InflateGrants.end_vm ceiling).
  #[local] Abbreviation count_vm := (InflateGrants.count_vm ceiling).
  Lemma zlift_limited : forall n charge {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs
      Xdrv kb c P j (F0 : DS -> Prop) (F' : A0 -> DS -> Prop),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= c -> 0 <= n <= j -> Z.of_nat (length P) + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM ->
    (forall t sc cf a g, m (ZHooksD.hooksD req garb) (ZHooksD.mkG t sc cf []) = Prog.MRet (a,g) -> MokLogicSA.nlarge (ZHooksD.zg_log g)<=charge) ->
    (forall d, F0 d -> MokCapsSA.capsp Xdrv P d /\ TKR j d) ->
    (forall d0 a g ps, F0 d0 ->
       m (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       length ps = MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
       TKR (j - n) (MokPrimSA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g)) ->
       F' a (MokPrimSA.rplay d0 (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))) ->
    dspecT (DB Xdrv kb (c + charge) F0)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb c (F' a)).
  Proof.
    intros n charge A0 req garb m Rf Rs Xdrv kb c P j F0 F' RUN Hc Hn Hroom CH HF0 HF.
    apply MokPrimSA.dspecT_pt. intros d0.
    eapply MokLogicSA.dspecT_conseq;
      [apply (MokPrimSA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb c charge d0
                (F0 d0) F' Hc)| |].
    2: { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
         split; [exact HD| split; lia]. }
    2: { intros x d s mo RNG A k HB. exact HB. }
    intros Hf a g E. destruct (HF0 d0 Hf) as (C & H0 & Hj).
    pose proof InflateGrants.p31_32 as Hp.
    destruct (InflateGrants.runN_log n req garb m Rf Rs _ _ _ a g RUN H0 ltac:(lia) E) as (Hreq & Hnza & Htk).
    split; [|split].
    - apply (MokCapsSA.ROOM_ok REQOK HREQ Xdrv P d0 _ C).
      + eapply Forall_impl; [| exact Hreq]. intros [b r|t|b]; cbn; tauto.
      + pose proof (MokCapsSA.capsp_blocks_len _ _ _ C) as Hbl. rewrite MokInfCapsISA.nZA_eq.
        unfold MokCapsSA.LIBROOM; rewrite MokPrimSA.LIBB_SA_val; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.CapsD.LIB_CAP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM in *. lia.
    - rewrite MokPrimSA.nlarge_rev. exact (CH _ _ _ _ _ E).
    - intros ps Hl. apply (HF d0 a g ps Hf E Hl). unfold TKR. rewrite InflateGrants.rplay_alloc. lia.
  Qed.
  Lemma init_caps X (d : DS) zc lvl md wb ml strategy a g :
    MokCapsSA.CAPS X d -> 0<=d_alloc_n d -> d_alloc_n d+5<2^32 ->
    deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl md wb ml strategy
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])=Prog.MRet (a,g) ->
    forall ps, length ps=MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
    match fst a with
    | None=>MokCapsSA.CAPS X (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
    | Some st=>zr_rc (snd a)=Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def (zr_strm (snd a)) st) /\
      MokCapsSA.capsp X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
    end.
  Proof.
    intros C L U E ps I. destruct (MokInfCapsISA.caps_runN 5 _ _ _ _ _ X [] d a g
      (ZWant.deflateInit2_runN zc lvl md wb ml strategy) C L U E ps I) as [[N P]|[Q P]].
    - unfold ZWant.RDf in N. rewrite N. exact P.
    - destruct Q as (_ & N & RC & Bl & O). rewrite N. split; [exact RC|]. split; [exact O|].
      cbn [app] in P. rewrite <- Bl in P. exact P.
  Qed.
  Lemma copy_caps X (d : DS) st z a g :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z st) -> MokCapsSA.CAPS X d -> 0<=d_alloc_n d -> d_alloc_n d+5<2^32 ->
    Api14.deflateCopy14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) st
      (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])=Prog.MRet (a,g) ->
    forall ps, length ps=MokLogicSA.nZA (rev (ZHooksD.zg_log g)) ->
    match fst a with
    | None=>MokCapsSA.CAPS X (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
    | Some dd=>snd a=Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def zstrm0 dd) /\
      MokCapsSA.capsp X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks dd) (MokPrimSA.rplay d (rev (ZHooksD.zg_log g)) ps (ZHooksD.zg_tick g))
    end.
  Proof.
    intros O C L U E ps I. destruct (MokInfCapsISA.caps_runN 5 _ _ _ _ _ X [] d a g
      (ZArmsDef4S.deflateCopy_runN st (proj1 O) (proj2 O)) C L U E ps I) as [[N P]|[Q P]].
    - unfold ZArmsDef4S.CRf in N. rewrite N. exact P.
    - destruct Q as (dd & N & RC & Bl & O'). rewrite N. split; [exact RC|]. split; [exact O'|].
      cbn [app] in P. rewrite <- Bl in P. exact P.
  Qed.
  Lemma init2_DB : forall zc lvl md wb ml strategy Xdrv kb c j, 0 <= c -> 5 <= j ->
    dspecT (DB Xdrv kb (c + 4) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => deflateInit2_m hk zc lvl md wb ml strategy))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 5) d /\
         match fst r with
         | None => MokCapsSA.CAPS Xdrv d
         | Some st => zr_rc (snd r) = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def (zr_strm (snd r)) st)
                      /\ MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d
         end)).
  Proof.
    intros zc lvl md wb ml strategy Xdrv kb c j Hc Hj.
    apply (zlift_limited 5 4 _ _ _ _ _ Xdrv kb c [] j _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZWant.deflateInit2_runN zc lvl md wb ml strategy) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - apply DeflateCost.init.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof InflateGrants.p31_32.
      assert (Hlt : d_alloc_n d0 + 5 < 2 ^ 32) by lia.
      exact (init_caps Xdrv d0 zc lvl md wb ml strategy a g C H0 Hlt E ps Hl).
  Qed.
  Lemma copy_DB : forall z st Xdrv kb c j, 0 <= c -> 5 <= j -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z st) ->
    dspecT (DB Xdrv kb (c + 4) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      (ZLIFT (fun hk => Api14.deflateCopy14_m hk st))
      (fun r => DB Xdrv kb c (fun d => TKR (j - 5) d /\
         match fst r with
         | None => MokCapsSA.CAPS Xdrv d
         | Some dd => snd r = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def zstrm0 dd) /\ MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks dd) d
         end)).
  Proof.
    intros z st Xdrv kb c j Hc Hj HO.
    apply (zlift_limited 5 4 _ _ _ _ _ Xdrv kb c [] j _ _ (ZArmsDef4S.deflateCopy_runN st (proj1 HO) (proj2 HO)) Hc ltac:(lia)).
    - cbn [length]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.ARM_ROOM. lia.
    - apply MokDefLogA.deflateCopy_nlarge.
    - intros d [C Ht]. exact (conj C Ht).
    - intros d0 a g ps [C [H0 Hj0]] E Hl HT. split; [exact HT|]. pose proof InflateGrants.p31_32.
      assert (Hlt : d_alloc_n d0 + 5 < 2 ^ 32) by lia.
      exact (copy_caps Xdrv d0 st z a g HO C H0 Hlt E ps Hl).
  Qed.
  Definition WD (r : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.defh) (d : DS) : Prop :=
    match r with
    | Some (slot, hn, z, st) =>
        nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z st); h_n := hn |}
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z st)
    | None => True
    end.
  Lemma WD_vm : forall r, MokPrimSA.vstable (WD r).
  Proof.
    intros [[[[slot hn] z] st]|] d d' Hw Hv; [|exact I]. cbn [WD] in Hw |- *.
    destruct Hv as (_ & _ & _ & Hh & _). rewrite Hh. exact Hw.
  Qed.
  Local Ltac vmp L := eapply MokLogicSA.dspecT_bind; [eapply L; try eassumption|].
  #[local] Abbreviation WANT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def (amallocD RESV) afreeD psa_so set_so_psa).
  Theorem want_def_DB : forall Xdrv kb c j, 0 <= c -> 20 <= j <= 64 ->
    dspecT (DB Xdrv kb (c + 19) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d)) WANT
           (fun r => DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\ TKR (j - 20) d) /\ WD r d)).
  Proof.
    intros Xdrv kb c j Hc Hj.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvF : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
      by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_def, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply (hget_slot _ _ Xdrv kb (c + 19) _ HvF)|].
    intros g. cbv beta. destruct g as [[slot e]|].
    -
      destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z st|z is0|fd|gz]|];
        try (apply MokLogicSA.dspecT_ret; intros d s mo RNG A k [HB _];
             split; [eapply MokPrimSA.DB_acct; exact HB|];
             eapply MokPrimSA.DB_frame; [| | exact HB];
             [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]).
      apply MokLogicSA.dspecT_ret. intros d s mo RNG A k [HB [He Hk]].
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      destruct HB as (HD & [HC HT] & H1 & H2).
      split; [exact HD|]. split; [| split; lia].
      split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]|].
      cbn [WD]. split.
      + rewrite <- He. destruct e as [ek ep en]. cbn [h_kind h_p h_n] in Hp, Hk |- *. subst ek ep. reflexivity.
      + apply (OKH_nthN (d_h d) slot); [exact (MokCapsSA.cp_okh _ _ _ HC)|]. rewrite <- He. exact Hp.
    -
      eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (c + 19) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d));
        [| intros d s mo RNG A k Hq; exact (proj1 Hq)| intros a d s mo RNG A k Hq; exact Hq].
      assert (Z1 : dspecT (DB Xdrv kb (c + 19 + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                             (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                     (fun _ => DB Xdrv kb (c + 19) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR j d))).
      { eapply MokPrimSA.zalloc_DBa.
        all: first [ eassumption | lia
                   | (apply (arena_capsT Xdrv [] j); cbn [length]; lia) ]. }
      eapply MokLogicSA.dspecT_bind.
      { eapply MokLogicSA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
        intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
        assert (S0:MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))=0) by reflexivity. lia. }
      intros ok. cbv beta.
      destruct (negb ok).
      { apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
        eapply MokPrimSA.DB_frame; [| | exact HB];
          [lia| intros [HC HT]; split; [split; [exact HC| eapply TKR_weak; [|exact HT]; lia]| exact I]]. }
      vmp MokPrimSA.VMP_choice. intros lv. vmp MokPrimSA.VMP_choice. intros bs. vmp MokPrimSA.VMP_choice. intros wrap. cbv zeta.
      vmp MokPrimSA.VMP_choice. intros memLevel. vmp MokPrimSA.VMP_choice. intros strategy. cbv zeta.
      replace (c + 19) with (c+15+4) by lia.
      eapply MokLogicSA.dspecT_bind; [apply (init2_DB _ _ _ _ _ _ Xdrv kb (c+15) j ltac:(lia) ltac:(lia))|].
      intros [os zr]. cbv beta iota. cbn [fst snd].
      destruct os as [st|].
      2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (c+15) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR (j - 5) d));
             [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB];
                [lia| intros [HT HC]; exact (conj HC HT)]
              | intros a d s mo RNG A k HB; exact HB].
           assert (HvF1 : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR (j - 5) d))
             by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
           vmp MokPrimSA.VMP_note. intros u.
           apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB. split; [eapply MokPrimSA.DB_acct; exact HB|].
           eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [HC HT]; split; [split; [exact HC|eapply TKR_weak; [|exact HT];lia]|exact I]]. }
      eapply MokLogicSA.dspecT_conseq with
        (P := fun d s mo RNG A k =>
                DB Xdrv kb (c+15) (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d /\ TKR (j - 5) d) d s mo RNG A k
                /\ (zr_rc zr = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def (zr_strm zr) st)));
        [| intros d s mo RNG A k (HD & (HT & Hrc & HO & HC) & H1 & H2);
           split; [split; [exact HD| split; [exact (conj HC HT)| split; assumption]]| exact (conj Hrc HO)]
         | intros a d s mo RNG A k HB; exact HB].
      apply MokPrimSA.dspecT_pure_r. intros [Hrc HO].
      assert (HvP : MokPrimSA.vstable (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d /\ TKR (j - 5) d))
        by (apply MokPrimSA.vstable_and; [apply capsp_vm| apply TKR_vm]).
      vmp MokPrimSA.VMP_note. intros u.
      rewrite Hrc, Z.eqb_refl. cbv beta iota zeta.
      lazymatch goal with |- context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hput _ _ _ _ ?n0] =>
        eapply MokLogicSA.dspecT_bind with
          (Q1 := fun slot => DB Xdrv kb c (fun d => (MokCapsSA.CAPS Xdrv d /\
                   nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) st); h_n := n0 |}) /\ TKR (j-5-15) d))
      end.
      { eapply SlotBudget.install with (ceiling:=ceiling) (j:=j-5); [exact RPR|exact ceiling_ok|exact Hc|lia| |].
        - apply (flaws_capsP Xdrv _).
          pose proof (MokCapsKitSA.obj_blks_len (Some (ZO_def (zr_strm zr) st))) as Hl5.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in Hl5. lia.
        - intros d i HC Hk0 Hi.
          assert (Hk : K_DEF <> 0) by (cbv; discriminate).
          assert (Hl : MokPrimSA.libp (Some (ZO_def (zr_strm zr) st)) = true) by reflexivity.
          assert (Hpm : Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some (ZO_def (zr_strm zr) st))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st))
            by apply Permutation_refl.
          edestruct MokCapsKitSA.put_lib_caps as [HC' Hs]; [exact MokCapsSA.SET_ok| exact HC| exact Hk0| exact Hi| exact Hk
                                                         | exact Hl| exact HO| exact Hpm|].
          exact (conj HC' Hs). }
      intros slot. apply MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
      split; [eapply MokPrimSA.DB_acct; exact HB|].
      eapply MokPrimSA.DB_frame; [| | exact HB]; [lia|].
      intros [[HC Hs] HT]. split; [split; [exact HC|replace (j-20) with (j-5-15) by lia; exact HT]|]. cbn [WD]. split; [exact Hs| exact HO].
  Qed.

  Lemma install_def z st n X kb c j : 0<=c -> 15<=j<=64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z st) ->
    dspecT (DB X kb (c+15) (fun d => MokCapsSA.capsp X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d /\ TKR j d))
      (dsl_hput Lz (MokPrimSA.KILLD_SA RESV) K_DEF (Some (ZO_def z st)) n)
      (fun _=>DB X kb c (fun d => MokCapsSA.CAPS X d /\ TKR (j-15) d)).
  Proof.
    intros C J O. eapply SlotBudget.install with (ceiling:=ceiling) (j:=j); [exact RPR|exact ceiling_ok|exact C|exact J| |].
    - apply flaws_capsP. pose proof (MokCapsKitSA.obj_blks_len (Some (ZO_def z st))) as L. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in L. lia.
    - intros d i HC Hk Hi. eapply (proj1 (MokCapsKitSA.put_lib_caps MokCapsSA.SET_ok X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d i K_DEF (ZO_def z st) n HC Hk Hi
        ltac:(cbv; discriminate) eq_refl O (Permutation_refl _))).
  Qed.
  Lemma want_23 X kb :
    dspecT (DB X kb 23 (fun d => MokCapsSA.CAPS X d /\ TKR 64 d)) WANT
      (fun r => DB X kb 4 (fun d => (MokCapsSA.CAPS X d /\ TKR 44 d) /\ WD r d)).
  Proof. exact (want_def_DB X kb 4 64 ltac:(lia) ltac:(lia)). Qed.
  Lemma want_38 X kb :
    dspecT (DB X kb 38 (fun d => MokCapsSA.CAPS X d /\ TKR 64 d)) WANT
      (fun r => DB X kb 19 (fun d => (MokCapsSA.CAPS X d /\ TKR 44 d) /\ WD r d)).
  Proof. exact (want_def_DB X kb 19 64 ltac:(lia) ltac:(lia)). Qed.
Lemma nthN_set_in {A} : forall (l : list A) i v d, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros l i v d Hi. transitivity (nthN i (set_nthN i l v) v); [|apply MokPrimSA.nthN_set_same].
  rewrite !KitFacts.nthN_nth. apply nth_indep. rewrite KitFacts.length_set_nthN. exact Hi.
Qed.

  #[local] Abbreviation CX X := (fun d=>MokCapsSA.CAPS X d /\ TKR 44 d).
  #[local] Abbreviation FW X w := (fun d=>CX X d /\ WD w d).
  #[local] Abbreviation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Abbreviation VMP := (MokPrimSA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Abbreviation ZSTEP := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Lemma CAPS_vm X : MokPrimSA.vstable (CX X).
  Proof. apply InflateGrants.count_vm. Qed.
  Lemma FW_vm X w : MokPrimSA.vstable (FW X w).
  Proof. apply MokPrimSA.vstable_and; [apply CAPS_vm|apply WD_vm]. Qed.
  Lemma WD_oid X slot hn z ds d : CX X d -> WD (Some (slot,hn,z,ds)) d -> OIdef.OI_D (ZO_def z ds).
  Proof. intros C W. exact (proj2 W). Qed.
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> MokLogicSA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

   
  Lemma pre_frame {X} (m : MD X) Xdrv kb c (F F' : DS -> Prop) Q : (forall d, F d -> F' d) ->
    dspecT (DB Xdrv kb c F') m Q -> dspecT (DB Xdrv kb c F) m Q.
  Proof.
    intros HF Hm. eapply MokLogicSA.dspecT_conseq; [exact Hm| |intros x d s mo RNG A k H0; exact H0].
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HF d Hf)| split; assumption]].
  Qed.

  Lemma store_W : forall slot hn z ds z' ds' hn' Xdrv kb c,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (FW Xdrv (Some (slot, hn', z', ds')))).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply MokLogicSA.dspecT_modify.
    intros d s mo RNG A k (HD & ([HC TK] & [HW _]) & H1 & H2). split; [exact (MokPrimSA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (MokPrimSA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
 destruct (MokCapsKitSA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    split; [split; [|exact TK]|].
    - apply (MokCapsSA.SET_ok Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
      + intros Hk. cbn in Hk. discriminate Hk.
      + exact Ho.
      + intros bs [E|E]; discriminate E.
      + unfold MokCapsSA.slotA. rewrite HW. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
    - split; [|exact Ho]. cbn [WD d_h sd_h]. apply nthN_set_in.
      pose proof (MokCapsSA.cp_h _ _ _ HC) as [Hlen _]. rewrite Hlen. exact Hi.
  Qed.

   
  Lemma store_same_T slot hn z ds z' ds' hn' X kb c :
    LibInvD.def_blks ds'=LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB X kb c (FW X (Some (slot,hn,z,ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
      (fun _ => DB X kb c (CX X)).
  Proof.
    intros B O. eapply MokLogicSA.dspecT_conseq; [apply (store_W slot hn z ds z' ds' hn' X kb c B O)|intros;assumption|].
    intros _ d s mo R A n (D & [C _] & K). exact (conj D (conj C K)).
  Qed.
  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget|]. intros t. apply MokPrimSA.VMP_ret'.
  Qed.
  Lemma VMP_hd_new : forall h, VMP (hd_new (St:=PStateA) (ptr:=aptr) h).
  Proof.
    intros h. unfold hd_new. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tget|]. intros t.
    destruct (zt_new_head t h) as [id t']. apply MokPrimSA.VMP_bind; [apply MokPrimSA.VMP_tput|]. intros u. apply MokPrimSA.VMP_ret'.
  Qed.

  Ltac vmp_head t := lazymatch t with ?f _ => vmp_head f | _ => t end.
  Ltac vmpt :=
    lazymatch goal with
    | |- MokPrimSA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
    | |- MokPrimSA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
    | |- MokPrimSA.VMP _ _ _ _ _ _ _ _ _ _ _ ?m =>
    first [
      let h := vmp_head m in
      lazymatch h with
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD => apply MokPrimSA.VMP_bind; [vmpt| intros ?; vmpt]
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret => apply MokPrimSA.VMP_ret'
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.retD => apply MokPrimSA.VMP_ret
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note => apply (MokPrimSA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report => apply (MokPrimSA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslZlibD.znote => apply (MokPrimSA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslZlibD.zreport => apply (MokPrimSA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice => apply MokPrimSA.VMP_choice
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16 => apply MokPrimSA.VMP_u16
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32 => apply MokPrimSA.VMP_u32
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag => apply MokPrimSA.VMP_flag
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded => apply MokPrimSA.VMP_bounded
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take => apply MokPrimSA.VMP_take
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.stageD => apply MokPrimSA.VMP_stage
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget => apply MokPrimSA.VMP_tget
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput => apply MokPrimSA.VMP_tput
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get => apply VMP_hd_get
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new => apply VMP_hd_new
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_msg => unfold note_msg, note_counters; vmpt
      | @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.note_counters => unfold note_msg, note_counters; vmpt
      end
    | first [ apply MokPrimSA.VMP_ret' | apply MokPrimSA.VMP_ret
          | apply (MokPrimSA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply (MokPrimSA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply MokPrimSA.VMP_choice | apply MokPrimSA.VMP_u16 | apply MokPrimSA.VMP_u32 | apply MokPrimSA.VMP_flag
          | apply MokPrimSA.VMP_bounded | apply MokPrimSA.VMP_take | apply MokPrimSA.VMP_stage | apply MokPrimSA.VMP_tget
          | apply MokPrimSA.VMP_tput | apply VMP_hd_get | apply VMP_hd_new
          | progress unfold note_msg, note_counters; vmpt
          | apply MokPrimSA.VMP_bind; [vmpt| intros ?; vmpt]
          | lazymatch goal with
            | |- MokPrimSA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
            | |- MokPrimSA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
            end ] ]
    end.

  Lemma VMP_use {X} (m : MD X) Xdrv kb c F : VMP m -> MokPrimSA.vstable F -> dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros Hm HF. exact (Hm Xdrv kb c F HF). Qed.
  Ltac vstep F HF := eapply MokLogicSA.dspecT_bind; [apply VMP_use; [vmpt| exact HF]| intros ?].

   
  Lemma vmp_end {X} (m : MD X) Xdrv kb c F : VMP m -> MokPrimSA.vstable F -> 0 <= c -> (forall d, F d -> CX Xdrv d) ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb 0 (CX Xdrv)).
  Proof.
    intros Hm HF Hc HC. eapply MokLogicSA.dspecT_conseq; [apply (Hm Xdrv kb c F HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HC d Hf)| split; lia]].
  Qed.
  Ltac tail F HF := apply vmp_end; [vmpt| exact HF| lia| intros ? HHC; first [exact HHC | exact (proj1 HHC)]].

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CX Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CX Xdrv)).
  Proof. intros Hc HF. apply MokPrimSA.ret_frame; [lia| exact HF]. Qed.

  Lemma weaken44 X kb m P : dspecT P m (fun _ : Z=>DB X kb 0 (CX X)) ->
    dspecT P m (fun _ =>DB X kb 0 (fun d=>MokCapsSA.CAPS X d /\ TKR 0 d)).
  Proof.
    intros T. eapply MokLogicSA.dspecT_conseq; [exact T|intros;assumption|].
    intros a0 d s mo R A n (D & [C T'] & K). split; [exact D|]. split; [|exact K].
    split; [exact C|eapply TKR_weak; [|exact T']; lia].
  Qed.
  Theorem arm5_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 5%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_tune.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    do 4 vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- context [deflateTune_m ds ?g ?l ?n ?c] =>
      destruct (deflateTune_m ds g l n c) as [ds' rc0] eqn:Et;
      destruct (ZArmsDef2S.tune_facts ds g l n c ds' rc0 Et Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds z ds' hn Xdrv kb 4 Hb Ho')| intros u].
    tail (CX Xdrv) (CAPS_vm Xdrv).
  Qed.

  Theorem arm6_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 6%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_setdict.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    
    lazymatch goal with |- context [Api14.deflateSetDictionary14_m ds ?zc ?dd] =>
      destruct (Api14.deflateSetDictionary14_m ds zc dd) as [ds' zr] eqn:Es;
      destruct (ZArmsDef2S.setdict_facts' ds zc dd ds' zr Es Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' hn Xdrv kb 4 Hb Ho')| intros u].
    tail (CX Xdrv) (CAPS_vm Xdrv).
  Qed.

  Theorem arm11_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 11%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_query.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    destruct (deflatePending14_m ds) as [[rc0 pending] bits].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    apply ret_end; [lia| intros d [HC _]; exact HC].
  Qed.

  Theorem arm13_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 13%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_reset_r2.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E.
    destruct (ZArmsDef2S.reset_facts true ds (mkZCall [] 0 z) ds' zr E Ho) as [Hb Ho'].
    cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CX Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.

  Theorem arm9_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 9%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_prime.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    eapply MokLogicSA.dspecT_bind;
      [exact (MokPrimSA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros bb].
    eapply MokLogicSA.dspecT_bind;
      [exact (MokPrimSA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros value].
    cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    destruct (deflatePending14_m ds) as [[r0 pending0] b0]. cbv beta iota.
    destruct (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
      destruct (ZArmsDef2S.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb1 Ho1]. cbv beta iota.
      lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb1 Ho1)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m dsr (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2S.prime_facts dsr (Z.of_N bb) value ds2 rc2 Ep Ho1) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply MokLogicSA.dspecT_bind;
          [apply (store_same_T slot hn z ds (zr_strm zr) ds2 _ Xdrv kb 4); [rewrite Hb2; exact Hb1| exact Ho2]| intros u].
        vstep (CX Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
    - cbv beta iota.
      lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds z ds hn Xdrv kb 4 eq_refl Ho)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m ds (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2S.prime_facts ds (Z.of_N bb) value ds2 rc2 Ep Ho) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds z ds2 _ Xdrv kb 4 Hb2 Ho2)| intros u].
        vstep (CX Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.

  Theorem arm4_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 4%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_params_r2.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta. vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_W slot hn z ds z ds (Z.lor hn DEF_USED) Xdrv kb 4 eq_refl Ho)| intros u].
    set (W1 := Some (slot, Z.lor hn DEF_USED, z, ds)).
    vstep (FW Xdrv W1) (FW_vm Xdrv W1). cbv zeta.
    vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    lazymatch goal with |- context [deflateParams_pm ?g ds ?zc ?l ?st] =>
      destruct (deflateParams_pm g ds zc l st) as [ds' zr] eqn:Ep;
      destruct (ZArmsDef2S.params_facts g ds zc l st ds' zr Ep Ho) as [Hb Ho'] end.
    lazymatch goal with |- context [deflatePending14_m ds'] => destruct (deflatePending14_m ds') as [[r0 pending] bits] end.   
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot (Z.lor hn DEF_USED) z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u'].
    tail (CX Xdrv) (CAPS_vm Xdrv).
  Qed.

  #[local] Abbreviation zalloc_le1 := (InflateGrants.zalloc_DB1 NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMR).
  Lemma alaws_FW X w : MokPrimSA.alaws REQOK X (FW X w).
  Proof.
    constructor; [apply FW_vm|]. intros n p d block [CT W] X0 N L.
    destruct (MokPrimSA.al_arena _ _ _ (arena_capsT X [] 44 ltac:(cbn;lia)) n p d block CT X0 N L) as [Req CT'].
    split; [exact Req|]. split; [exact CT'|]. destruct w as [[[[i nn] zz] ds]|]; exact W.
  Qed.
  Lemma cstr_le1 : forall cap Xdrv kb c F, 0 <= c -> MokPrimSA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr (T:=zt) (H:=zobj) (amallocD RESV) Lz cap) (fun _ => DB Xdrv kb c F).
  Proof.
    intros cap Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_cstr.
    eapply MokLogicSA.dspecT_bind; [apply VMP_use; [vmpt| exact (MokPrimSA.al_vm _ _ _ HF)]| intros p].
    eapply MokPrimSA.dup_DBa; eassumption.
  Qed.
  Lemma opt_le1 : forall (b : bool) (m : MD (option (list Z))) Xdrv kb c F, 0 <= c -> MokPrimSA.vstable F ->
    dspecT (DB Xdrv kb (c + 1) F) m (fun _ => DB Xdrv kb c F) ->
    dspecT (DB Xdrv kb (c + 1) F) (if b then m else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret None) (fun _ => DB Xdrv kb c F).
  Proof.
    intros b m Xdrv kb c F Hc HF Hm. destruct b; [exact Hm|].
    eapply MokLogicSA.dspecT_conseq; [apply (VMP_use _ Xdrv kb (c + 1) F (MokPrimSA.VMP_ret' NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA None) HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k HB. eapply MokPrimSA.DB_weak; [|exact HB]. lia.
  Qed.

  Theorem arm8_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 8%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    apply weaken44.
    cbn [z_stepD_all]. unfold op_def_header.
    eapply MokLogicSA.dspecT_bind; [apply want_23| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    
    eapply MokLogicSA.dspecT_bind with (Q1 := fun pre => DB Xdrv kb 4 (fun d => CX Xdrv d /\
        match pre with
        | Some (ds1, z1, hn1, _) => WD (Some (slot, hn1, z1, ds1)) d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z1 ds1)
        | None => True
        end)).
    { lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
        destruct (ZArmsDef2S.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb Ho'].
        cbv beta iota zeta.
        lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
        + eapply MokLogicSA.dspecT_bind;
            [apply (store_W slot hn z ds (zr_strm zr) dsr (Z.land hn (Z.lnot DEF_USED)) Xdrv kb 4 Hb Ho')| intros u].
          apply MokLogicSA.dspecT_ret. intros d s mo RNG A k (HD & (HC & HW) & H1 & H2).
          split; [exact (MokPrimSA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
          split; [exact HD| split; [split; [exact HC| split; [exact HW| exact Ho']]| split; lia]].
        + eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb Ho')| intros u].
          apply MokLogicSA.dspecT_ret. intros d s mo RNG A k (HD & HC & H1 & H2).
          split; [exact (MokPrimSA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
          split; [exact HD| split; [split; [exact HC| exact I]| split; lia]].
      - apply MokLogicSA.dspecT_ret. intros d s mo RNG A k (HD & (HC & HW) & H1 & H2).
        split; [exact (MokPrimSA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
        split; [exact HD| split; [split; [exact HC| split; [exact HW| exact Ho]]| split; lia]]. }
    intros pre. destruct pre as [[[[ds1 z1] hn1] rewound]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z1 ds1))); [intros d s mo RNG A k (_ & (_ & _ & Ho1) & _); exact Ho1|].
    intros Ho1.
    set (W1 := Some (slot, hn1, z1, ds1)).
    apply (pre_frame _ Xdrv kb _ _ (FW Xdrv W1)); [intros d (HC & HW & _); split; [exact HC| exact HW]|].
    pose proof (alaws_FW Xdrv W1) as AL.
    eapply MokLogicSA.dspecT_bind; [apply (zalloc_le1 GzHeader.SIZEOF_gz_header Xdrv kb 3 (FW Xdrv W1)); [lia| exact AL]| intros ok].
    destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    do 6 vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply MokLogicSA.dspecT_bind.
    { apply (opt_le1 _ _ Xdrv kb 2 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)|].
      vstep (FW Xdrv W1) (FW_vm Xdrv W1). eapply MokPrimSA.dup_DBa; first [exact AL | lia | eassumption]. }
    intros ex. vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply MokLogicSA.dspecT_bind;
      [apply (opt_le1 _ _ Xdrv kb 1 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)| apply (cstr_le1 128 Xdrv kb 1 (FW Xdrv W1)); [lia| exact AL]]
      | intros nm].
    vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply MokLogicSA.dspecT_bind;
      [apply (opt_le1 _ _ Xdrv kb 0 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)| apply (cstr_le1 128 Xdrv kb 0 (FW Xdrv W1)); [lia| exact AL]]
      | intros cm].
    cbv zeta. vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    lazymatch goal with |- context [deflateSetHeader_m ds1 ?hid] =>
      destruct (deflateSetHeader_m ds1 hid) as [ds2 rc2] eqn:Eh;
      destruct (ZArmsDef2S.setheader_facts' ds1 hid ds2 rc2 Eh Ho1) as [Hb2 Ho2] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn1 z1 ds1 z1 ds2 hn1 Xdrv kb 0 Hb2 Ho2)| intros u].
    tail (CX Xdrv) (CAPS_vm Xdrv).
  Qed.

  Lemma ret0_44 {X} (a : X) x kb c F : 0<=c -> (forall d,F d->CX x d) ->
    dspecT (DB x kb c F) (DslPrimD.ret a) (fun _=>DB x kb 0 (fun d=>MokCapsSA.CAPS x d /\ TKR 0 d)).
  Proof.
    intros C P. eapply MokPrimSA.ret_frame; [lia|].
    intros d H0. destruct (P d H0) as [A T]. split; [exact A|eapply TKR_weak; [|exact T];lia].
  Qed.
  Lemma keep_kind kind p x kb c j : kind<>0 -> 0<=c -> 15<=j<=64 ->
    dspecT (DB x kb (c+16) (fun d=>MokCapsSA.CAPS x d /\ TKR j d))
      (ZArmsD.keepD (amallocD RESV) afreeD kind p)
      (fun _=>DB x kb c (fun d=>MokCapsSA.CAPS x d /\ TKR (j-15) d)).
  Proof. intros K C J. eapply SlotCopies.keep; [exact RPR|exact AMR|exact ceiling_ok|exact C|exact J| |exact K].
    apply (flaws_capsP x []); cbn;lia. Qed.
  Theorem arm7_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 7%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_getdict_r2.
    eapply MokLogicSA.dspecT_bind; [apply want_38| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret0_44; [lia| intros d [HC _]; exact HC]].
    apply (pre_frame _ Xdrv kb _ _ (CX Xdrv)); [intros d [HC _]; exact HC|].
    lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret0_44; [lia| intros d HC; exact HC]|].
    lazymatch goal with |- context [deflateGetDictionary_m ds] => destruct (deflateGetDictionary_m ds) as [rc0 dd] end.
    cbv beta iota zeta.
    vstep (CX Xdrv) (CAPS_vm Xdrv).
    eapply MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 3 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 29 d)).
    { lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - vstep (CX Xdrv) (CAPS_vm Xdrv).
        apply (keep_kind K_RAW _ Xdrv kb 3 44); [discriminate|lia|lia].
      - eapply MokPrimSA.ret_frame; [lia|intros d [C T]; split; [exact C|eapply TKR_weak; [|exact T];lia]]. }
    intros u. eapply MokPrimSA.ret_frame; [lia|intros d [C T]; split; [exact C|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm10_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 10%N)
      (fun _=>DB Xdrv kb 0 (fun d=>MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_push_r2.
    eapply MokLogicSA.dspecT_bind; [apply want_38| intros w].
    eapply MokLogicSA.dspecT_bind;
      [exact (MokPrimSA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros t].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret0_44; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret0_44; [lia| intros d [HC _]; exact HC]|].
    vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W).
    cbv zeta. vstep (FW Xdrv W) (FW_vm Xdrv W).
    lazymatch goal with |- context [deflate_gm ?g ds ?zc ?fl] =>
      destruct (deflate_gm g ds zc fl) as [ds' zr] eqn:Ed;
      destruct (ZArmsDef2S.push_facts g ds zc fl ds' zr Ed Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply MokLogicSA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 19 Hb Ho')| intros u].
    vstep (CX Xdrv) (CAPS_vm Xdrv). vstep (CX Xdrv) (CAPS_vm Xdrv).
    unfold note_counters. vstep (CX Xdrv) (CAPS_vm Xdrv).
    eapply MokLogicSA.dspecT_bind.
    { unfold note_msg. lazymatch goal with |- MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
        [exact (MokPrimSA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ (CX Xdrv) (CAPS_vm Xdrv))
        |exact (MokPrimSA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ (CX Xdrv) (CAPS_vm Xdrv))]. }
    intros u'.
    eapply MokLogicSA.dspecT_bind; [apply (keep_kind K_ZBUF _ Xdrv kb 3 44); [discriminate|lia|lia]|].
    intros u2. eapply MokPrimSA.ret_frame; [lia|intros d [C T]; split; [exact C|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm12_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 38 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 12%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_copy, DslZlibD.znote. cbv zeta.
    eapply MokLogicSA.dspecT_bind; [apply want_38|]. intros w. cbv beta.
    destruct w as [[[[slot hn] z] st]|].
    2: { eapply MokPrimSA.ret_frame; [lia| intros d [[HC T] _]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 19 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 44 d) d s mo RNG A k
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z st));
      [| intros d s mo RNG A k (HD & (HCT & _ & HO) & H1 & H2);
         split; [split; [exact HD| split; [exact HCT| split; assumption]]| exact HO]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros HOI.
    assert (Z1 : dspecT (DB Xdrv kb (19 + MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)))
                           (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 44 d))
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) (amallocD RESV) Lz SIZEOF_z_stream)
                   (fun _ => DB Xdrv kb 19 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 44 d))).
    { eapply MokPrimSA.zalloc_DBa.
      all: first [ eassumption | lia
                 | (apply (arena_capsT Xdrv [] 44); cbn;lia) ]. }
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [exact Z1| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [| intros Hf; exact Hf].
      assert (S0:MokLogicSA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream))=0) by reflexivity. lia. }
    intros ok. cbv beta.
    destruct (negb ok).
    { eapply MokPrimSA.ret_frame; [lia| intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [apply (copy_DB z st Xdrv kb 15 44); [lia| lia| exact HOI]| |].
      - intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf].
      - intros a d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbn [fst snd]. cbv beta iota.
    destruct od as [dd|].
    2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 15 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d));
           [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HC]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]
            | intros a d s mo RNG A k HB; exact HB].
         vmp MokPrimSA.VMP_note. intros u.
         eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 15 (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks dd) d /\ TKR 39 d) d s mo RNG A k
            /\ (rc0 = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def z dd)));
      [| intros d s mo RNG A k (HD & (T & Erc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC T)| split; assumption]]| exact (conj Erc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros [Erc HO].
    pose proof (MokPrimSA.vstable_and _ _ (capsp_vm Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks dd)) (TKR_vm 39)) as HvP.
    vmp MokPrimSA.VMP_note. intros u.
    rewrite Erc, Z.eqb_refl. cbv beta iota.
    eapply MokLogicSA.dspecT_bind; [apply (install_def _ _ _ Xdrv kb 0 39 ltac:(lia) ltac:(lia) HO)|].
    intros u'. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
  Theorem arm3_DB : forall Xdrv kb,
    dspecT (DB Xdrv kb 23 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d)) (ZSTEP 3%N)
           (fun _ => DB Xdrv kb 0 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d)).
  Proof.
    intros Xdrv kb. pose proof (end_vm Xdrv) as Ev.
    assert (HvC : MokPrimSA.vstable (MokCapsSA.CAPS Xdrv)) by exact (capsp_vm Xdrv []).
    assert (HvR : MokPrimSA.vstable (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d))
      by (apply MokPrimSA.vstable_and; [exact HvC| apply TKR_vm]).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_new, DslZlibD.znote. cbv zeta.
    vmp MokPrimSA.VMP_choice. intros lv. vmp MokPrimSA.VMP_choice. intros memLevel. vmp MokPrimSA.VMP_choice. intros strategy. vmp MokPrimSA.VMP_choice. intros bs.
    vmp MokPrimSA.VMP_choice. intros md. cbv zeta.
    vmp MokPrimSA.VMP_flag. intros plain.
    eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb (22 + 1) (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 64 d));
      [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [HC Hr]; exact (conj HC Hr)]
       | intros a d s mo RNG A k HB; exact HB].
    eapply MokLogicSA.dspecT_bind; [apply (zalloc_le1 _ Xdrv kb 22 _ ltac:(lia) (arena_capsT Xdrv [] 64 ltac:(cbn;lia)))|]. intros ok. cbv beta.
    destruct (negb ok).
    { eapply MokPrimSA.ret_frame; [lia| intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]. }
    cbv zeta.
    eapply MokLogicSA.dspecT_bind.
    { eapply MokLogicSA.dspecT_conseq; [destruct plain; apply (init2_DB _ _ _ _ _ _ Xdrv kb 18 64);lia| |intros a d s mo RNG A k HB; exact HB].
      intros d s mo RNG A k HB. eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros Hf; exact Hf]. }
    intros [os zr]. cbv beta iota. cbn [fst snd].
    destruct os as [st|].
    2: { eapply MokLogicSA.dspecT_conseq with (P := DB Xdrv kb 18 (fun d => MokCapsSA.CAPS Xdrv d /\ TKR 0 d));
           [| intros d s mo RNG A k HB; eapply MokPrimSA.DB_frame; [| | exact HB]; [lia| intros [T HC]; split; [exact HC|eapply TKR_weak; [|exact T];lia]]
            | intros a d s mo RNG A k HB; exact HB].
         vmp MokPrimSA.VMP_note. intros u.
         vmp InflateGrants.VMP_note_msg. intros u'.
         eapply MokPrimSA.ret_frame; [lia| intros d Hc; exact Hc]. }
    eapply MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => DB Xdrv kb 18 (fun d => MokCapsSA.capsp Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st) d /\ TKR 59 d) d s mo RNG A k
            /\ (zr_rc zr = Z_OK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (ZO_def (zr_strm zr) st)));
      [| intros d s mo RNG A k (HD & (T & Hrc & HO & HC) & H1 & H2);
         split; [split; [exact HD| split; [exact (conj HC T)| split; assumption]]| exact (conj Hrc HO)]
       | intros a d s mo RNG A k HB; exact HB].
    apply MokPrimSA.dspecT_pure_r. intros [Hrc HO].
    pose proof (MokPrimSA.vstable_and _ _ (capsp_vm Xdrv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks st)) (TKR_vm 59)) as HvP.
    vmp MokPrimSA.VMP_note. intros u.
    rewrite Hrc, Z.eqb_refl. cbv beta iota.
    eapply MokLogicSA.dspecT_bind; [apply (install_def _ _ _ Xdrv kb 3 59 ltac:(lia) ltac:(lia) HO)|].
    intros u'. eapply MokPrimSA.ret_frame; [lia|intros d [HC T]; split; [exact HC|eapply TKR_weak; [|exact T];lia]].
  Qed.
End Glue.
