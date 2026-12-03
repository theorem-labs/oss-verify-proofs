(* Rea port: stands in for omx-clap-core/fuzz_state/proofs/lib/Reusable/Q/RzInv.v, whose one export the ported
   proofs use is SR_det_inv (a deterministic silent step can be run backwards through SR).  The omx file proves it
   with packages of realizes derivations merged by constructive_indefinite_description, over the omx kit's
   five-constructor realizes.  This kit's realizes has three constructors; here the proof goes through the
   behaviours of a configuration (beh), which every realized trace set equals, so two trace sets realized at one
   configuration are equal (realizes_teq), and no choice is needed. *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable.R Require Import Cfg.
Import ListNotations.
Section a. Context {fx : PropExec.FPState}.
Variable segs : list Segment.
Inductive beh : config -> list event -> Prop :=
| beh_nil : forall c, beh c []
| beh_pre : forall c evs c2 tr, sstep_cfg segs ACFG c evs (SNext c2) -> is_prefix tr evs -> beh c tr
| beh_step : forall c evs c2 tr, sstep_cfg segs ACFG c evs (SNext c2) -> beh c2 tr -> beh c (evs ++ tr).
Lemma realizes_beh : forall c T, realizes segs c T -> forall tr, T tr -> beh c tr.
Proof using.
intros c T H. induction H as [c I evs nx T i0 [Hs Hc] Hch IH | c Hh | c T T' H IH Heq]; intros tr Htr.
- destruct Htr as [i [Hp | (tr' & -> & Ht)]].
  + exact (beh_pre c (evs i) (nx i) tr (Hs i) Hp).
  + exact (beh_step c (evs i) (nx i) tr' (Hs i) (IH i tr' Ht)).
- unfold t_nil in Htr. subst tr. apply beh_nil.
- apply IH. apply Heq. exact Htr.
Qed.
Lemma halted_nostep : forall c e st, m_halted (cfg_model c) <> None -> ~ sstep_cfg segs ACFG c e st.
Proof using. intros c e st Hh Hs. destruct Hs; cbn in Hh; congruence. Qed.
Lemma beh_realizes : forall c tr, beh c tr -> forall T, realizes segs c T -> T tr.
Proof using.
induction 1 as [c | c evs c2 tr Hs Hp | c evs c2 tr Hs Hb IH]; intros T HT.
- exact (realizes_nonempty segs c T HT).
- revert Hs. induction HT as [c I evs' nx T i0 [Hs' Hc] Hch IH' | c Hh | c T T' H IH' Heq]; intros Hs.
  + destruct (Hc evs (SNext c2) Hs) as (i & -> & _). exists i. left. exact Hp.
  + exfalso. exact (halted_nostep _ _ _ Hh Hs).
  + apply Heq. apply IH'. exact Hs.
- revert Hs. induction HT as [c I evs' nx T i0 [Hs' Hc] Hch IH' | c Hh | c T T' H IH' Heq]; intros Hs.
  + destruct (Hc evs (SNext c2) Hs) as (i & -> & E). injection E as E. subst c2.
    exists i. right. exists tr. split; [reflexivity | apply IH; apply Hch].
  + exfalso. exact (halted_nostep _ _ _ Hh Hs).
  + apply Heq. apply IH'. exact Hs.
Qed.
Lemma realizes_teq : forall c T1 T2, realizes segs c T1 -> realizes segs c T2 -> t_eq T1 T2.
Proof using.
intros c T1 T2 H1 H2 tr. split; intros Ht.
- exact (beh_realizes c tr (realizes_beh c T1 H1 tr Ht) T2 H2).
- exact (beh_realizes c tr (realizes_beh c T2 H2 tr Ht) T1 H1).
Qed.
Lemma realizes_det_inv : forall c c' T,
node_ok segs c unit (fun _ => []) (fun _ => c') ->
m_halted (cfg_model c) = None -> m_halted (cfg_model c') = None ->
realizes segs c T -> realizes segs c' T.
Proof using.
intros c c' T [_ Hdet] Hnh Hnh' H. revert Hdet Hnh.
induction H as [c I evs nx T i0 [Hs Hc] Hch IH | c Hh | c T T' H IH Heq]; intros Hdet Hnh.
- assert (D : forall i, evs i = [] /\ nx i = c').
  { intros i. destruct (Hdet _ _ (Hs i)) as ([] & E1 & E2). cbv beta in E1, E2. injection E2 as E2.
    split; [exact E1 | exact E2]. }
  assert (R : forall i, realizes segs c' (T i)).
  { intros i. pose proof (Hch i) as X. destruct (D i) as [_ E]. rewrite E in X. exact X. }
  apply (rz_conseq segs c' (T i0)); [exact (R i0)|].
  intros tr. split.
  + intros Ht. exists i0. right. exists tr. rewrite (proj1 (D i0)). split; [reflexivity | exact Ht].
  + intros [i [Hp | (tr' & -> & Ht)]].
    * rewrite (proj1 (D i)) in Hp. apply is_prefix_nil_r in Hp. subst tr. exact (realizes_nonempty segs c' _ (R i0)).
    * rewrite (proj1 (D i)). cbn [app]. exact (proj1 (realizes_teq c' (T i) (T i0) (R i) (R i0) tr') Ht).
- exfalso. exact (Hh Hnh).
- apply (rz_conseq segs c' T); [exact (IH Hdet Hnh) | exact Heq].
Qed.
Lemma SR_det_inv : forall ms model ms' Q,
m_halted model = None -> m_vm_lazy model = [] -> ms_svc_pending ms = None ->
RiscvSemantics.step segs ms = MachineOk ms' ->
SR segs (mkCfg ms model) Q -> SR segs (mkCfg ms' model) Q.
Proof using.
intros ms model ms' Q Hh Hlz Hsvc Hstep H T HK.
exact (realizes_det_inv (mkCfg ms model) (mkCfg ms' model) T (node_instr segs ms model ms' Hh Hlz Hsvc Hstep)
Hh Hh (H T HK)).
Qed.
End a.
Print Assumptions SR_det_inv.
