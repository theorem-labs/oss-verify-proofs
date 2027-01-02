(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS GzStateS GzRunS GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickKitSA MokCapsSA MokCapsKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD OIdef ArmSpec RSimD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
Import ListNotations.
Open Scope Z_scope.

Lemma set_nthN_twice : forall {A} n (l : list A) (x y : A), set_nthN n (set_nthN n l x) y = set_nthN n l y.
Proof.
  intros A n l. revert n. induction l as [|z t IH]; intros n x y; [reflexivity|].
  cbn [set_nthN]. destruct (n =? 0)%N eqn:E; cbn [set_nthN]; rewrite ?E; [reflexivity| rewrite IH; reflexivity].
Qed.

Section GzLiftA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  Hypothesis HREQ : MokCapsSA.REQ_ROOM REQOK.
  #[local] Abbreviation DS := (dstate aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation MDx := (DslMonad.MD PStateA aptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation LOGOK := (MokCapsSA.LOGOK REQOK).
  #[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

  Definition gz_runat {A0 : Type} (n : Z) (m : GH -> ZIface.SM ZHooksS.zgS A0) (own : list N)
      (R : A0 -> list N -> Prop) (gh0 : ZHooksS.zgS) (a : A0) (gh : ZHooksS.zgS) : Prop :=
    m (ZHooksS.hooksS ZHooksD.G0) gh0 = Prog.MRet (a, gh)
    /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh0) own [] (rev (ZHooksS.gs_log gh))
    /\ ZHooksS.gs_tick gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks (GzRunS.gz_ntick (ZHooksS.gs_log gh))
                                                                                   (ZHooksS.gs_tick gh0)
    /\ Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)) <= n
    /\ Forall OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksS.gs_log gh)
    /\ R a (GzRunS.gz_kept own (rev (ZHooksS.gs_log gh))).

  Lemma runat_of_runS : forall {A0} n j (m : GH -> ZIface.SM ZHooksS.zgS A0) own R gh0 a gh,
    GzRunS.gz_runS n j ZHooksD.G0 m own R -> ZHooksS.gs_log gh0 = [] -> SysState.sys_wf (ZHooksS.gs_sys gh0) ->
    m (ZHooksS.hooksS ZHooksD.G0) gh0 = Prog.MRet (a, gh) -> gz_runat n m own R gh0 a gh.
  Proof.
    intros A0 n j m own R gh0 a gh HR L0 W0 E.
    destruct (HR gh0 L0 W0) as (a2 & gh2 & E2 & _ & _ & EV & TK & NT & RQ & _ & _ & KP).
    rewrite E in E2. injection E2 as <- <-.
    exact (conj E (conj EV (conj TK (conj NT (conj RQ KP))))).
  Qed.

  Lemma runat_of_nowf : forall {A0} n j (m : GH -> ZIface.SM ZHooksS.zgS A0) own R gh0 a gh,
    GzRunNoWf.gz_runS_nowf n j ZHooksD.G0 m own R -> ZHooksS.gs_log gh0 = [] ->
    m (ZHooksS.hooksS ZHooksD.G0) gh0 = Prog.MRet (a, gh) -> gz_runat n m own R gh0 a gh.
  Proof.
    intros A0 n j m own R gh0 a gh HR L0 E.
    destruct (HR gh0 L0) as (a2 & gh2 & E2 & _ & _ & EV & TK & NT & RQ & _ & KP).
    rewrite E in E2. injection E2 as <- <-.
    exact (conj E (conj EV (conj TK (conj NT (conj RQ KP))))).
  Qed.

  Lemma runat_of_runL_nowf : forall {A0} n j (m : GH -> ZIface.SM ZHooksS.zgS A0) own R gh0 a gh,
    GzRunNoWf.gz_runL_nowf n j ZHooksD.G0 m own R -> ZHooksS.gs_log gh0 = [] ->
    m (ZHooksS.hooksS ZHooksD.G0) gh0 = Prog.MRet (a, gh) -> gz_runat n m own R gh0 a gh.
  Proof.
    intros A0 n j m own R gh0 a gh HR L0 E.
    exact (runat_of_nowf n j m own R gh0 a gh (GzRunNoWf.gz_runS_of_runL_nowf n j ZHooksD.G0 m own R HR) L0 E).
  Qed.

  Lemma GZRUN_ROOM : forall Xdrv (P own : list N) (d : DS) {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R a gh,
    MokCapsSA.capsp Xdrv (P ++ own) d -> Z.of_nat (length (d_blocks d)) + n <= 185 -> 0 <= n ->
    0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 31 ->
    gz_runat n m own R (ZHooksS.gs0 d) a gh ->
    LOGOK Xdrv d (rev (ZHooksS.gs_log gh))
    /\ MokLogicSA.nlarge (rev (ZHooksS.gs_log gh)) <= n
    /\ d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + n
    /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksS.gs_log gh)) ->
         R a (GzRunS.gz_kept own (rev (ZHooksS.gs_log gh)))
         /\ MokCapsSA.capsp Xdrv (P ++ GzRunS.gz_kept own (rev (ZHooksS.gs_log gh)))
              (MokPrimSA.zliftS_post d (rev (ZHooksS.gs_log gh)) ps gh).
  Proof.
    intros Xdrv P own d A0 m n R a gh C Hroom Hn H0 HNW (E & EV & TK & NT & RQ & KP).
    assert (Et0 : ZHooksS.gs_tick (ZHooksS.gs0 d) = d_alloc_n d) by reflexivity.
    rewrite Et0 in EV, TK.
    rewrite <- (MokCapsSA.kgz_ntick_rev (ZHooksS.gs_log gh)) in NT, TK.
    apply Forall_rev in RQ.
    set (es := rev (ZHooksS.gs_log gh)) in *.
    assert (TK' : ZHooksS.gs_tick gh = d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite TK. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
    destruct (MokCapsSA.kgz_events es (d_alloc_n d) _ _ EV H0 ltac:(lia)) as [HG NZ].
    split; [| split; [| split]].
    - 
      apply (MokCapsSA.ROOM_ok REQOK HREQ Xdrv (P ++ own) d es C).
      + eapply Forall_impl; [| exact RQ]. intros [b r|u|b] Hr; [| exact I| exact I].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT in Hr. cbv beta iota in Hr |- *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX in Hr.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX. lia.
      + pose proof (MokCapsSA.kgz_nZA_ntick es) as HZ.
        unfold MokCapsSA.LIBROOM. rewrite MokPrimSA.LIBB_SA_val. lia.
    - 
      pose proof (MokPrimSA.nlarge_le_nZA es) as L1. pose proof (MokPrimSA.nZA_le_gz_ntick es) as L2. lia.
    - 
      lia.
    - 
      intros ps Hlen. split; [exact KP|].
      assert (HPm : Permutation (map fst (d_blocks d))
                      ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d) ++ P) ++ own)).
      { rewrite <- app_assoc. exact (MokCapsSA.cp_slots _ _ _ C). }
      assert (HSlt : forall x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d) ++ P) ->
                               Z.of_N x < d_alloc_n d).
      { intros x Hx. destruct (MokCapsSA.cp_ids _ _ _ C) as [I1 _].
        assert (Hm : In x (map fst (d_blocks d))).
        { apply (Permutation_in _ (Permutation_sym HPm)). apply in_or_app. left. exact Hx. }
        apply in_map_iff in Hm as (y & <- & Hy). exact (proj1 (Forall_forall _ _) I1 y Hy). }
      assert (HDj : forall x, In x own \/ In x [] ->
                      ~ In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d) ++ P)).
      { intros x [Hx|[]]. destruct (MokCapsSA.cp_ids _ _ _ C) as [_ [ND _]].
        exact (MokCapsSA.kgz_nodup_disj _ _ x (Permutation_NoDup HPm ND) Hx). }
      pose proof (MokCapsSA.kgz_replay es (d_alloc_n d) own [] ps (d_blocks d)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks (d_h d) ++ P) own
                    EV H0 ltac:(lia) ltac:(lia) HPm HSlt HDj) as HP.
      unfold MokPrimSA.zliftS_post. apply MokCapsSA.kgz_capsp_t.
      apply (MokCapsSA.ZLIFT_ok Xdrv (P ++ own) (P ++ GzRunS.gz_kept own es) d es ps (ZHooksS.gs_tick gh) C Hlen).
      + rewrite Forall_forall in RQ, HG |- *. intros [b r|u|b] Hin; [| exact I| exact I].
        specialize (RQ _ Hin). specialize (HG _ Hin).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT in RQ. cbv beta iota in RQ, HG |- *.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX in RQ.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.LIBREQ_MAX.
        rewrite TK'. lia.
      + exact NZ.
      + rewrite TK'. lia.
      + rewrite <- app_assoc in HP. exact HP.
  Qed.

  Lemma GZRUN_P : forall Xdrv (P own : list N) (d : DS) {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R a gh,
    MokCapsSA.capsp Xdrv (P ++ own) d -> Z.of_nat (length (P ++ own)) + n <= 25 -> 0 <= n ->
    0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 31 ->
    gz_runat n m own R (ZHooksS.gs0 d) a gh ->
    LOGOK Xdrv d (rev (ZHooksS.gs_log gh))
    /\ MokLogicSA.nlarge (rev (ZHooksS.gs_log gh)) <= n
    /\ d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + n
    /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksS.gs_log gh)) ->
         R a (GzRunS.gz_kept own (rev (ZHooksS.gs_log gh)))
         /\ MokCapsSA.capsp Xdrv (P ++ GzRunS.gz_kept own (rev (ZHooksS.gs_log gh)))
              (MokPrimSA.zliftS_post d (rev (ZHooksS.gs_log gh)) ps gh).
  Proof.
    intros X P owned d A0 m n R a gh C B. apply GZRUN_ROOM; [exact C|].
    pose proof (MokCapsSA.capsp_blocks_len X (P++owned) d C). lia.
  Qed.

  Lemma hclr_gs0 : forall i (d : DS), ZHooksS.gs0 (MokPrimSA.hclr i d) = ZHooksS.gs0 d.
  Proof. intros i d. destruct d. reflexivity. Qed.

  Lemma hclr_post : forall i (d : DS) log ps gh,
    MokPrimSA.zliftS_post (MokPrimSA.hclr i d) log ps gh = MokPrimSA.hclr i (MokPrimSA.zliftS_post d log ps gh).
  Proof. intros i d log ps gh. destruct d. reflexivity. Qed.

  Lemma GZRUN_SLOT25 : forall Xdrv (d : DS) i g {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R a gh,
    MokCapsSA.CAPS Xdrv d -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) ->
    0 <= n <= 25 -> 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 31 ->
    gz_runat n m (GzStateS.gz_blks g) R (ZHooksS.gs0 d) a gh ->
    LOGOK Xdrv d (rev (ZHooksS.gs_log gh))
    /\ MokLogicSA.nlarge (rev (ZHooksS.gs_log gh)) <= n
    /\ d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + n
    /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksS.gs_log gh)) ->
         R a (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)))
         /\ MokCapsSA.capsp Xdrv (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)))
              (MokPrimSA.hclr i (MokPrimSA.zliftS_post d (rev (ZHooksS.gs_log gh)) ps gh)).
  Proof.
    intros Xdrv d i g A0 m n R a gh C Hp Hn H0 HNW Hrun.
    pose proof (MokCapsSA.CLR_ok Xdrv [] d i C) as C1. unfold MokCapsSA.slotA in C1. rewrite Hp in C1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks app] in C1.
    change (MokCapsSA.setA i h_empty d) with (MokPrimSA.hclr i d) in C1.
    rewrite <- (hclr_gs0 i d) in Hrun.
    pose proof (MokCapsSA.capsp_blocks_len Xdrv [] d C) as HL. cbn in HL.
    destruct (GZRUN_ROOM Xdrv [] (GzStateS.gz_blks g) (MokPrimSA.hclr i d) m n R a gh C1
                ltac:(change (Z.of_nat (length (d_blocks d)) + n <= 185); lia) ltac:(lia)
                H0 HNW Hrun) as (HLo & HNl & HT & HK).
    split; [exact HLo|]. split; [exact HNl|]. split; [exact HT|].
    intros ps Hlen. destruct (HK ps Hlen) as [HR HC]. split; [exact HR|].
    rewrite <- hclr_post. exact HC.
  Qed.

  Lemma GZRUN_SLOT : forall Xdrv (d : DS) i g {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R a gh,
    MokCapsSA.CAPS Xdrv d -> h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) ->
    0 <= n <= 15 -> 0 <= d_alloc_n d -> d_alloc_n d + n < 2 ^ 31 ->
    gz_runat n m (GzStateS.gz_blks g) R (ZHooksS.gs0 d) a gh ->
    LOGOK Xdrv d (rev (ZHooksS.gs_log gh))
    /\ MokLogicSA.nlarge (rev (ZHooksS.gs_log gh)) <= n
    /\ d_alloc_n d <= ZHooksS.gs_tick gh <= d_alloc_n d + n
    /\ forall ps, length ps = MokLogicSA.nZA (rev (ZHooksS.gs_log gh)) ->
         R a (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)))
         /\ MokCapsSA.capsp Xdrv (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh)))
              (MokPrimSA.hclr i (MokPrimSA.zliftS_post d (rev (ZHooksS.gs_log gh)) ps gh)).
  Proof.
    intros X d i g A0 m n R a gh C E B. apply GZRUN_SLOT25; [exact C|exact E|lia].
  Qed.

  Lemma sd_h_twice : forall (d : DS) x y, sd_h (sd_h d x) y = sd_h d y.
  Proof. intros d x y. destruct d. reflexivity. Qed.

  Lemma gz_store_caps : forall Xdrv kept (d : DS) i g' hn,
    MokCapsSA.capsp Xdrv kept (MokPrimSA.hclr i d) -> (N.to_nat i < 16)%nat ->
    Permutation (GzStateS.gz_blks g') kept ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g') ->
    MokCapsSA.CAPS Xdrv
      (sd_h d (set_nthN i (d_h d) {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g'); h_n := hn |})).
  Proof.
    intros Xdrv kept d i g' hn C Hi Hb Ho.
    assert (Hs : MokCapsSA.slotA i (MokPrimSA.hclr i d) = h_empty).
    { unfold MokCapsSA.slotA, MokPrimSA.hclr. cbn [d_h sd_h]. apply MokPrimSA.nthN_set_same. }
    assert (S2 : MokCapsSA.capsp Xdrv []
                   (MokCapsSA.setA i {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g'); h_n := hn |}
                      (MokPrimSA.hclr i d))).
    { apply (MokCapsSA.SET_ok Xdrv kept [] (MokPrimSA.hclr i d) i _ C Hi).
      - intros E. cbv in E. discriminate E.
      - exact Ho.
      - intros bs [E|E]; discriminate E.
      - rewrite Hs. cbn [h_p h_empty OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks app].
        rewrite app_nil_r. exact Hb. }
    unfold MokCapsSA.setA, MokPrimSA.hclr in S2. rewrite sd_h_twice in S2.
    change (d_h (sd_h d (set_nthN i (d_h d) h_empty))) with (set_nthN i (d_h d) h_empty) in S2.
    rewrite set_nthN_twice in S2. exact S2.
  Qed.

  Lemma KEEPSR_getk : forall (F1 : DS -> Prop) {X} (Q : X -> DS -> Prop) (f : DS -> MDx X),
    (forall d0, F1 d0 -> MokTickKitSA.KEEPSR (fun d => d = d0) Q (f d0)) -> MokTickKitSA.KEEPSR F1 Q (bindD getD f).
  Proof. intros F1 X Q f Hf d s Hd. unfold bindD, getD, mbind, mret. cbn. exact (Hf d Hd d s eq_refl). Qed.

  Lemma KEEPSR_unr : forall (F1 : DS -> Prop) {X} (Q : X -> DS -> Prop), MokTickKitSA.KEEPSR F1 Q (unrD (A:=X)).
  Proof. intros F1 X Q d s Hd. exact I. Qed.

  Lemma KEEPSR_zliftS : forall A0 (m : GH -> ZIface.SM ZHooksS.zgS A0) (F : DS -> Prop) (Q : A0 -> DS -> Prop),
    (forall d0 a gh, F d0 -> m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0) = Prog.MRet (a, gh) ->
       forall ps, length ps = MokLogicSA.nZA (rev (ZHooksS.gs_log gh)) ->
         Q a (MokPrimSA.zliftS_post d0 (rev (ZHooksS.gs_log gh)) ps gh)) ->
    MokTickKitSA.KEEPSR F Q (ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m).
  Proof.
    intros A0 m F Q HL. unfold ZHooksS.zliftS. apply KEEPSR_getk. intros d0 Hd0.
    destruct (m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)) as [[a gh]|bs k0|code|k0] eqn:E;
      cbv beta iota zeta; [|apply KEEPSR_unr ..].
    apply (MokTickKitSA.KEEPSR_bind2 _ (MokTickKitSA.RSHAPE (rev (ZHooksS.gs_log gh)) d0));
      [eapply MokTickKitSA.replayD_shape2|].
    intros _. apply (MokTickKitSA.KEEPSR_bind2 _ (Q a));
      [| intros _; apply MokTickKitSA.KEEPSR_ret'; intros d Hd; exact Hd].
    apply MokTickKitSA.KEEPS2_modify'. intros d Hd. unfold MokTickKitSA.RSHAPE in Hd. destruct Hd as (ps & Hlen & Hd).
    subst d. exact (HL d0 a gh Hd0 E ps Hlen).
  Qed.

  Lemma KEEPSR_gzslot : forall Xdrv i g e0 {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R (F : DS -> Prop),
    0 <= n <= 15 -> h_p e0 = Some (DslZlibS.ZO_gz g) ->
    (forall d, F d -> MokCapsSA.CAPS Xdrv d /\ nthN i (d_h d) h_empty = e0
                      /\ 0 <= d_alloc_n d /\ d_alloc_n d + n < 2 ^ 31
                      /\ forall a gh, m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
                           gz_runat n m (GzStateS.gz_blks g) R (ZHooksS.gs0 d) a gh) ->
    MokTickKitSA.KEEPSR F
      (fun a d' => nthN i (d_h d') h_empty = e0
                   /\ exists kept, R a kept /\ MokCapsSA.capsp Xdrv kept (MokPrimSA.hclr i d'))
      (ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m).
  Proof.
    intros Xdrv i g e0 A0 m n R F Hn He HF. apply KEEPSR_zliftS.
    intros d0 a gh Hd0 E ps Hlen. destruct (HF d0 Hd0) as (C & Hs & H0 & H1 & Hrun).
    assert (Hp : h_p (nthN i (d_h d0) h_empty) = Some (DslZlibS.ZO_gz g)) by (rewrite Hs; exact He).
    destruct (GZRUN_SLOT Xdrv d0 i g m n R a gh C Hp Hn H0 H1 (Hrun a gh E)) as (_ & _ & _ & HK).
    destruct (HK ps Hlen) as [HR HC]. split; [exact Hs|].
    exists (GzRunS.gz_kept (GzStateS.gz_blks g) (rev (ZHooksS.gs_log gh))). split; [exact HR| exact HC].
  Qed.

  Hypothesis HAR : MokCapsSA.REQ_ARENA REQOK.

  Lemma capsp_nodup : forall Xdrv P (d : DS), MokCapsSA.capsp Xdrv P d -> List.NoDup P.
  Proof.
    intros Xdrv P d C. destruct (MokCapsSA.cp_ids _ _ _ C) as [_ [ND _]].
    pose proof (Permutation_NoDup (MokCapsSA.cp_slots _ _ _ C) ND) as ND2.
    exact (NoDup_app_remove_l _ _ ND2).
  Qed.

  Lemma flaws_kept : forall Xdrv o kept,
    Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) kept ->
    MokPrimSA.flaws REQOK LOGOK Xdrv (MokCapsSA.capsp Xdrv kept).
  Proof.
    intros Xdrv o kept Hp.
    pose proof MokCapsSA.CAPS_VM_ok as CVM. pose proof MokCapsSA.SET_ok as CSET. pose proof MokCapsSA.CLR_ok as CCLR.
    pose proof MokCapsSA.ZLIFT_ok as CZL. pose proof (MokCapsSA.ARENA_ok REQOK HAR) as CAR.
    eapply MokCapsKitSA.flaws_lib; eassumption.
  Qed.

  Lemma k2_pure_r : forall (A0 B0 : DS -> Prop) (Pp : Prop) {X} (m : MDx X),
    (Pp -> MokTickKitSA.KEEPS2 A0 B0 m) -> MokTickKitSA.KEEPS2 (fun d => A0 d /\ Pp) B0 m.
  Proof. intros A0 B0 Pp X m Hm d s [Ha Hp]. exact (Hm Hp d s Ha). Qed.

  Lemma KEEPS2_ex : forall {T} (A : T -> DS -> Prop) (B : DS -> Prop) {X} (m : MDx X),
    (forall t, MokTickKitSA.KEEPS2 (A t) B m) -> MokTickKitSA.KEEPS2 (fun d => exists t, A t d) B m.
  Proof. intros T A B X m H d s [t Ht]. exact (H t d s Ht). Qed.

  Lemma KEEPSR_choice : forall (F : DS -> Prop) n, MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ (n <> 0%N -> (r < n)%N))
      (DslPrimD.dsl_choice (St:=PStateA) (ptr:=aptr) (T:=DslZlibS.zt) (H:=DslZlibS.zobj) n).
  Proof.
    intros F n HF. unfold DslPrimD.dsl_choice.
    eapply MokTickKitSA.KEEPSR_bind2;
      [apply (proj1 (MokTickKitSA.KEEPS_KEEPS2 _ _)); apply MokTickKitSA.VMPt_u8; exact HF|]. intros b.
    apply MokTickKitSA.KEEPSR_ret'. intros d Hd. split; [exact Hd|].
    intros Hn. destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction|]. apply N.mod_lt. exact Hn.
  Qed.

  Lemma KEEPS2_hput_lib : forall Xdrv kept L kind o n, DSL_HANDLES L = 16%N ->
    Permutation (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks (Some o)) kept ->
    MokPrimSA.libp (Some o) = true -> kind <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D o ->
    MokTickKitSA.KEEPS2 (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)
      (MokCapsSA.CAPS Xdrv) (DslPrimD.dsl_hput L (MokPrimSA.KILLD_SA RESV) kind (Some o) n).
  Proof.
    intros Xdrv kept L kind o n HL Hp Hlib Hk Hoi.
    pose proof (flaws_kept Xdrv o kept Hp) as HF.
    assert (HG : MokPrimSA.vstable
                   (fun d => MokCapsSA.capsp Xdrv kept d /\ 0 <= d_alloc_n d /\ d_alloc_n d + MokPrimSA.KGZ_TK < 2 ^ 31)).
    { intros d d' (Hf & R0 & R1) Hv. split; [exact (MokPrimSA.fl_vm _ _ _ _ HF d d' Hf Hv)|].
      destruct Hv as (_ & _ & _ & _ & Ha & _). rewrite Ha. split; assumption. }
    unfold DslPrimD.dsl_hput.
    eapply MokTickKitSA.KEEPSR_bind; [exact (KEEPSR_choice _ (DSL_HANDLES L) HG)|]. intros slot. cbv beta.
    apply k2_pure_r. intros Hs. rewrite HL in Hs. specialize (Hs ltac:(discriminate)).
    apply (MokTickKitSA.KEEPS2_bind _ (fun d => MokCapsSA.capsp Xdrv kept d /\ h_kind (nthN slot (d_h d) h_empty) = 0)).
    { eapply MokTickKitSA.KEEPS2_hclear_fl. exact HF. }
    intros _. apply (MokTickKitSA.KEEPS2_bind _ (MokCapsSA.CAPS Xdrv));
      [| intros _; apply MokTickKitSA.KEEPS2_ret'; intros d Hd; exact Hd].
    apply MokTickKitSA.KEEPS2_modify'. intros d (Hc & Hk0).
    pose proof MokCapsSA.SET_ok as CSET.
    eapply proj1. eapply MokCapsKitSA.put_lib_caps; eassumption.
  Qed.

  Lemma KEEPSR_bindR : forall (F1 : DS -> Prop) {X Y} (Q1 : X -> DS -> Prop) (Q2 : Y -> DS -> Prop) (m : MDx X)
      (f : X -> MDx Y),
    MokTickKitSA.KEEPSR F1 Q1 m -> (forall x, MokTickKitSA.KEEPSR (Q1 x) Q2 (f x)) -> MokTickKitSA.KEEPSR F1 Q2 (bindD m f).
  Proof.
    intros F1 X Y Q1 Q2 m f Hm Hf d s Hd. unfold bindD, mbind. cbv beta.
    eapply Keeps.tall_ebind; [exact (Hm d s Hd)|]. intros p Hp. cbv beta in Hp.
    exact (Hf (fst (fst p)) (snd (fst p)) (snd p) Hp).
  Qed.

  Lemma KEEPSR_hget : forall (F : DS -> Prop) L kind, MokPrimSA.vstable F ->
    MokTickKitSA.KEEPSR F (fun r d => F d /\ forall slot e, r = Some (slot, e) -> nthN slot (d_h d) h_empty = e)
      (DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=DslZlibS.zt) (H:=DslZlibS.zobj) L kind).
  Proof.
    intros F L kind HF. unfold DslPrimD.dsl_hget.
    apply (MokTickKitSA.KEEPSR_bind2 F F).
    - apply MokTickKitSA.KEEPS_KEEPS2. exact (MokTickKitSA.VMPt_choice _ F HF).
    - intros start d s Hd. unfold pureD, mret. cbn.
      match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [slot0|] end;
        cbn; split.
      + exact Hd.
      + intros sl e E. inversion E. reflexivity.
      + exact Hd.
      + intros sl e E. discriminate E.
  Qed.

  Lemma set_nthN_nthN : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> set_nthN n l (nthN n l d) = l.
  Proof.
    intros A n l. revert n. induction l as [|x t IH]; intros n d Hn; [cbn in Hn; lia|].
    cbn [set_nthN nthN]. destruct (n =? 0)%N eqn:E; [reflexivity|].
    f_equal. apply IH. apply N.eqb_neq in E. cbn [length] in Hn. rewrite N2Nat.inj_pred. lia.
  Qed.

  Lemma gz_restore_caps : forall Xdrv kept (d : DS) i g,
    MokCapsSA.capsp Xdrv kept (MokPrimSA.hclr i d) ->
    h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g) -> h_kind (nthN i (d_h d) h_empty) <> 0 ->
    (N.to_nat i < 16)%nat -> Permutation (GzStateS.gz_blks g) kept ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.OI_D (DslZlibS.ZO_gz g) -> MokCapsSA.CAPS Xdrv d.
  Proof.
    intros Xdrv kept d i g C Hp Hk Hi Hb Ho.
    assert (Hs0 : MokCapsSA.slotA i (MokPrimSA.hclr i d) = h_empty).
    { unfold MokCapsSA.slotA, MokPrimSA.hclr. cbn [d_h sd_h]. apply MokPrimSA.nthN_set_same. }
    assert (S2 : MokCapsSA.capsp Xdrv [] (MokCapsSA.setA i (nthN i (d_h d) h_empty) (MokPrimSA.hclr i d))).
    { apply (MokCapsSA.SET_ok Xdrv kept [] (MokPrimSA.hclr i d) i _ C Hi).
      - intros E. contradiction.
      - unfold MokCapsSA.okh1. rewrite Hp. exact Ho.
      - intros bs [E|E]; rewrite Hp in E; discriminate E.
      - rewrite Hs0, Hp. cbn [h_p h_empty OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks app].
        rewrite app_nil_r. exact Hb. }
    pose proof (MokCapsSA.cp_h _ _ _ C) as [H16 _].
    unfold MokPrimSA.hclr in H16. cbn [d_h sd_h] in H16. rewrite KitFacts.length_set_nthN in H16.
    unfold MokCapsSA.setA, MokPrimSA.hclr in S2. rewrite sd_h_twice in S2.
    change (d_h (sd_h d (set_nthN i (d_h d) h_empty))) with (set_nthN i (d_h d) h_empty) in S2.
    rewrite set_nthN_twice in S2. rewrite (set_nthN_nthN i (d_h d) h_empty ltac:(lia)) in S2.
    rewrite MokCapsKitSA.sd_h_self in S2. exact S2.
  Qed.

  Lemma KEEPS2_gzslot_same : forall Xdrv i g {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n R (F : DS -> Prop),
    0 <= n <= 15 -> (forall a kept, R a kept -> Permutation (GzStateS.gz_blks g) kept) ->
    (forall d, F d -> MokCapsSA.CAPS Xdrv d /\ h_p (nthN i (d_h d) h_empty) = Some (DslZlibS.ZO_gz g)
                      /\ 0 <= d_alloc_n d /\ d_alloc_n d + n < 2 ^ 31
                      /\ forall a gh, m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh) ->
                           gz_runat n m (GzStateS.gz_blks g) R (ZHooksS.gs0 d) a gh) ->
    MokTickKitSA.KEEPS2 F (MokCapsSA.CAPS Xdrv) (ZHooksS.zliftS (amallocD RESV) afreeD (A:=A0) ZHooksD.G0 m).
  Proof.
    intros Xdrv i g A0 m n R F Hn HR HF.
    eapply MokTickKitSA.KEEPS2_zliftS. intros d0 a gh Hd0 E ps Hlen.
    destruct (HF d0 Hd0) as (C & Hp & H0 & H1 & Hrun).
    destruct (GZRUN_SLOT Xdrv d0 i g m n R a gh C Hp Hn H0 H1 (Hrun a gh E)) as (_ & _ & _ & HK).
    destruct (HK ps Hlen) as [HRk HC].
    destruct (MokCapsKitSA.slot_in _ _ _ _ _ C Hp) as [Hi Ho].
    assert (Hk : h_kind (nthN i (d_h d0) h_empty) <> 0).
    { intros Hk0. destruct (MokCapsSA.cp_h _ _ _ C) as [H16 HF0].
      assert (Hin : In (nthN i (d_h d0) h_empty) (d_h d0)) by (rewrite KitFacts.nthN_nth; apply nth_In; lia).
      rewrite Forall_forall in HF0. rewrite (HF0 _ Hin Hk0) in Hp. discriminate Hp. }
    exact (gz_restore_caps Xdrv _ _ i g HC Hp Hk Hi (HR _ _ HRk) Ho).
  Qed.

  Definition gz_tickrun {A0 : Type} (n : Z) (m : GH -> ZIface.SM ZHooksS.zgS A0) : Prop :=
    forall gh0, ZHooksS.gs_log gh0 = [] ->
      exists a gh, m (ZHooksS.hooksS ZHooksD.G0) gh0 = Prog.MRet (a, gh)
        /\ ZHooksS.gs_tick gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks
                                  (GzRunS.gz_ntick (ZHooksS.gs_log gh)) (ZHooksS.gs_tick gh0)
        /\ Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh)) <= n.

  Lemma tickrun_of_nowf : forall {A0} n j (m : GH -> ZIface.SM ZHooksS.zgS A0) own R,
    GzRunNoWf.gz_runS_nowf n j ZHooksD.G0 m own R -> gz_tickrun n m.
  Proof.
    intros A0 n j m own R HR gh0 L0.
    destruct (HR gh0 L0) as (a & gh & E & _ & _ & _ & T & NT & _). exists a, gh. split; [exact E|]. split; assumption.
  Qed.

  Lemma tickrun_of_runL_nowf : forall {A0} n j (m : GH -> ZIface.SM ZHooksS.zgS A0) own R,
    GzRunNoWf.gz_runL_nowf n j ZHooksD.G0 m own R -> gz_tickrun n m.
  Proof.
    intros A0 n j m own R HR. exact (tickrun_of_nowf n j m own R (GzRunNoWf.gz_runS_of_runL_nowf n j ZHooksD.G0 m own R HR)).
  Qed.

  Lemma TK_zliftS_run : forall {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0) n, gz_tickrun n m ->
    MokTickKitSA.TK (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 m) n.
  Proof.
    intros A0 m n HR. unfold ZHooksS.zliftS. apply MokTickKitSA.TK_getk. intros d s H0 H1. cbv beta.
    destruct (HR (ZHooksS.gs0 d) eq_refl) as (a & gh & E & T & NT).
    rewrite E. cbv beta iota.
    apply (MokTickKitSA.tall_set_f _ _ (ZHooksS.gs_tick gh) a d s (fun v => d_alloc_n d <= v <= d_alloc_n d + n));
      [intros d'; reflexivity|].
    cbv beta.
    assert (Et : ZHooksS.gs_tick gh = d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh))).
    { rewrite T. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq;
        cbn [ZHooksS.gs_tick ZHooksS.gs0]; lia. }
    rewrite Et. lia.
  Qed.

  Lemma KEEPS_zliftS_okh : forall {A0} (m : GH -> ZIface.SM ZHooksS.zgS A0),
    MokTickKitSA.KEEPS (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
      (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 m).
  Proof.
    intros A0 m d s Hd.
    refine (KEEPSR_zliftS A0 m (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d))
              (fun _ d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)) _ d s Hd).
    intros d0 a gh H0 _ ps _. destruct d0. exact H0.
  Qed.
End GzLiftA.
