(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Prog InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRunPf GzRunFacts GzRunS SysState
  GzReadLfrS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP GzKeepSeqP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition gzlm_mid (g : gzst) : list N :=
  gz_path_blk g :: (match gz_in g with Some (b, _) => [b] | None => [] end
                    ++ match gz_out g with Some (b, _) => [b] | None => [] end
                    ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end).

Lemma gzlm_blks_mid : forall g, gz_blks g = gz_self g :: gzlm_mid g ++ gz_strm_blks (gz_strm g).
Proof. intros g. unfold gz_blks, gzlm_mid. cbn [app]. rewrite !app_assoc. reflexivity. Qed.

Lemma gzlm_nodup_app_disj : forall (l1 l2 : list N) (b : N), List.NoDup (l1 ++ l2) -> In b l1 -> ~ In b l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 b ND Hb; [destruct Hb |].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct Hb as [<- | Hb]; [intros H; apply NI; apply in_or_app; right; exact H | exact (IH l2 b ND Hb)].
Qed.

Lemma gzlm_nodup_app_sub : forall (A B B' : list N), List.NoDup (A ++ B) -> List.NoDup B' -> incl B' B ->
  List.NoDup (A ++ B').
Proof.
  induction A as [|a A IH]; intros B B' ND NB' Sub; cbn [app] in *; [exact NB' |].
  apply NoDup_cons_iff in ND as [NA ND]. constructor; [| exact (IH B B' ND NB' Sub)].
  intros H. apply in_app_or in H as [H|H]; apply NA; apply in_or_app; [left; exact H | right; exact (Sub _ H)].
Qed.

Lemma gzlm_mid_not_strm : forall g b, List.NoDup (gz_blks g) -> In b (gzlm_mid g) ->
  ~ In b (gz_strm_blks (gz_strm g)).
Proof.
  intros g b ND Hb. rewrite gzlm_blks_mid in ND. apply NoDup_cons_iff in ND as [_ ND].
  exact (gzlm_nodup_app_disj _ _ b ND Hb).
Qed.

Lemma gzlm_self_not_strm : forall g, List.NoDup (gz_blks g) -> ~ In (gz_self g) (gz_strm_blks (gz_strm g)).
Proof.
  intros g ND H. rewrite gzlm_blks_mid in ND. apply NoDup_cons_iff in ND as [NI _]. apply NI. apply in_or_app. right.
  exact H.
Qed.

Lemma gzlm_mid_blks : forall g b, In b (gzlm_mid g) -> In b (gz_blks g).
Proof. intros g b H. rewrite gzlm_blks_mid. right. apply in_or_app. left. exact H. Qed.

Lemma gzlm_mid_path : forall g, In (gz_path_blk g) (gzlm_mid g).
Proof. intros g. left. reflexivity. Qed.

Lemma gzlm_mid_in : forall g b s, gz_in g = Some (b, s) -> In b (gzlm_mid g).
Proof. intros g b s E. unfold gzlm_mid. right. rewrite E. apply in_or_app. left. left. reflexivity. Qed.

Lemma gzlm_mid_out : forall g b s, gz_out g = Some (b, s) -> In b (gzlm_mid g).
Proof.
  intros g b s E. unfold gzlm_mid. right. apply in_or_app. right. rewrite E. apply in_or_app. left. left. reflexivity.
Qed.

Lemma gzlm_mid_msg : forall g b s, gz_msg g = GzMsg b s -> In b (gzlm_mid g).
Proof.
  intros g b s E. unfold gzlm_mid. right. apply in_or_app. right. apply in_or_app. right. rewrite E. left. reflexivity.
Qed.

 
 
 
Lemma gzlm_rhinv_gzip : forall g J, GzReadM.gz_rhinv g -> (exists z st, gz_strm g = GzInf z st) ->
  GzReadM.gz_rhinv (gz_set_direct 0 (gz_set_junk J (gz_set_how GZIP g))).
Proof.
  intros g J H HS.
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  assert (N2 : GZIP = LOOK \/ GZIP = COPY \/ GZIP = GZIP) by (right; right; reflexivity).
  exact (conj R1 (conj N2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj (fun _ => HS) (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

 
 
 
 
Lemma gzlm_implM_ret : forall (segs : list Segment) (A : Type)
    (model : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt segs (Q (r, d) st) ms ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros segs A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free segs A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM segs (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                        (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
Lemma gzlm_callee_seq : forall (segs : list Segment) {A B : Type}
    (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (m2 : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop) (d : DS) (st : PState)
    (Q1 : A * DS -> PState -> machine_state -> Prop) (Q : B * DS -> PState -> machine_state -> Prop)
    (ms : machine_state),
  GzRunFacts.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1 (gh1 : ZHooksS.zgS),
     m1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (a, gh1) ->
     DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
     DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros segs A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free segs _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [u1 sch1 cfg1 y1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [u2 sch2 cfg2 y2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS u2 (DState.d_sched32 d) (DState.d_cfg d) y2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free segs _ _ ZHooksD.G0 m1 m2 d a1 u1 y1 e1 l1 a2 u2 y2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 (ZHooksS.mkGS u1 (DState.d_sched32 d) (DState.d_cfg d) y1 e1 l1) Erun
           ltac:(rewrite Edt; reflexivity) ltac:(rewrite Edt; reflexivity) HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.



Lemma gzlm_reset_seq : forall (segs : list Segment) (g2 : gzst) (z : ZIface.zstrm) (s : InflateState.inflate_state)
    {B : Type} (K : gzst -> B) (d1 : DS) (st1 : PState)
    (Q0 : (InflateState.inflate_state * ZIface.zstrm * Z) * DS -> PState -> machine_state -> Prop)
    (QP : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  gz_strm g2 = GzInf z s -> List.NoDup (gz_blks g2) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
  incl (gz_blks g2) (map fst (DState.d_blocks d1)) -> List.NoDup (map fst (DState.d_blocks d1)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d1) (DState.d_blocks d1) ->
  0 <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 <= 2^32 ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) d1) st1 Q0 ms ->
  (forall res d3 st3 ms3 gh1,
     GzReadM.gz_inf_reset (ZHooksS.hooksS ZHooksD.G0) g2 (ZHooksS.gs0 d1)
       = Prog.MRet (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2, gh1) ->
     DslZlibS.zt_errno (DState.d_t d3) = ZHooksS.gs_errno gh1 ->
     DslZlibS.zt_sys (DState.d_t d3) = ZHooksS.gs_sys gh1 ->
     DState.d_alloc_n d3 = DState.d_alloc_n d1 ->
     DState.d_sched32 d3 = DState.d_sched32 d1 -> DState.d_cfg d3 = DState.d_cfg d1 ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d3)) ->
     GzKeepSeqP.gz_oldkeep d1 d3 ->
     Q0 (res, d3) st3 ms3 ->
     evt segs (QP (K (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2), d3) st3) ms3) ->
  implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                (fun hk => ZIface.sbind (GzReadM.gz_inf_reset hk g2) (fun g3 => ZIface.sret (K g3))) d1) st1 QP ms.
Proof.
  intros segs g2 z s B K d1 st1 Q0 QP ms ES ND SW INC NDd LT AN0 AN1 HI HK.
  set (Q1 := fun (r : gzst * DS) (st : PState) (ms1 : machine_state) =>
               exists res, fst r = gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2 /\ Q0 (res, snd r) st ms1).
  assert (HW : forall b, InflateState.is_window_blk s = Some b -> In b (gz_blks g2)).
  { assert (EB : gz_blks g2 = gz_self g2 :: gzlm_mid g2 ++ InflateState.is_self_blk s
                                   :: gz_oblk (InflateState.is_window_blk s))
      by (rewrite gzlm_blks_mid, ES; reflexivity).
    intros b EW. rewrite EB, EW. right. apply in_or_app. right. right. left. reflexivity. }
  assert (INNER : implM segs (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzReadM.gz_inf_reset hk g2) d1)
                    st1 Q1 ms).
  { unfold GzReadM.gz_inf_reset. rewrite ES.
    eapply (gzlm_callee_seq segs (fun hk => InflateSync.inflateResetH_m (ZHooksS.gh_z hk) s z) _
              (fun _ => 0) 0 0 (gz_blks g2) (GzReadRunPf.rresetH s (gz_blks g2)) d1 st1 Q0 Q1 ms
              (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzReadRunPf.resetH_runL ZHooksD.G0 s z (gz_blks g2) HW))
              ltac:(intros; lia) _ _ SW ND INC NDd LT AN0 ltac:(lia) HI).
    { intros [[st' z'] rc] es d2 st2 ms2 gh1 _ _ _ _ _ _ _ _ _ _ _ HQ0.
      apply (gzlm_implM_ret segs _ _ (gz_set_strm (GzInf z' st') g2) d2 st2 Q1 ms2 eq_refl).
      apply evt_done. exists (st', z', rc). split; [reflexivity | exact HQ0]. }
    Unshelve.
    - intros [[st' z'] rc]. apply GzReadLfrS.lfr_of_lf. cbv beta iota. apply GzReadLfrS.lf_ret.
    - intros [[st' z'] rc] kept gh _ _. exists (gz_set_strm (GzInf z' st') g2), gh.
      split; [reflexivity | split; reflexivity]. }
  eapply (gzlm_callee_seq segs (fun hk => GzReadM.gz_inf_reset hk g2) (fun g3 _ => ZIface.sret (K g3))
            (fun _ => 0) 0 0 (gz_blks g2) (GzReadRunPf.rreset g2) d1 st1 Q1 QP ms
            (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _
               (GzReadRunPf.gz_inf_reset_runL ZHooksD.G0 g2 (gz_blks g2) (Permutation_refl _)))
            ltac:(intros; lia) _ _ SW ND INC NDd LT AN0 ltac:(lia) INNER).
  { intros g3 es d3 st3 ms3 gh1 Erun Eerr Esys _ _ Ent Ean Esc Ecf SW3 OKP HQ1.
    destruct HQ1 as (res & Eg3 & HQ0). cbn [fst snd] in Eg3, HQ0. subst g3.
    apply (gzlm_implM_ret segs _ _ (K (gz_set_strm (GzInf (snd (fst res)) (fst (fst res))) g2)) d3 st3 QP ms3
             eq_refl).
    assert (AN3 : DState.d_alloc_n d3 = DState.d_alloc_n d1).
    { cbv beta in Ent. assert (NT : GzRunS.gz_ntick es = O) by lia.
      rewrite Ean. unfold GzRunFacts.gz_tick_end. rewrite NT. reflexivity. }
    exact (HK res d3 st3 ms3 gh1 Erun Eerr Esys AN3 Esc Ecf SW3 OKP HQ0). }
  Unshelve.
  - intros g3. apply GzReadLfrS.lfr_of_lf. apply GzReadLfrS.lf_ret.
  - intros g3 kept gh _ _. exists (K g3), gh. split; [reflexivity | split; reflexivity].
Qed.
