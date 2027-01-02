(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.ImplJAProofs — proofs of W5D/ImplJA's stated laws (      ,           ; R1,                 ).  NEW.
    The statement file W5D/ImplJA (r0 231fdfe9, at        's gate) does not move; its stated laws are proved here.
    r0: the tree lemmas (tsem of a bind, continuation extensionality, the premises along a bind) and J_bind. *)

From Stdlib Require Import ZArith NArith List Lia FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.AS.ShapeAlg Ubsan.AS.SpinAlg
  Ubsan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Exec
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Ubsan.Lib.RzCPS Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5D.ImplJA.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.

Lemma t_emit_eq : forall evs T1 T2, t_eq T1 T2 -> t_eq (t_emit evs T1) (t_emit evs T2).
Proof.
  intros evs T1 T2 H tr. unfold t_emit. split.
  - intros [Hp|(tr' & -> & HT)]; [left; exact Hp| right; exists tr'; split; [reflexivity| apply H; exact HT]].
  - intros [Hp|(tr' & -> & HT)]; [left; exact Hp| right; exists tr'; split; [reflexivity| apply H; exact HT]].
Qed.

Section Trees.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.

(** tsem respects its continuation up to t_eq *)
Lemma tsem_ext : forall {R} (t : itree node R) mo (K1 K2 : R -> Model -> TSet),
  (forall r mo', t_eq (K1 r mo') (K2 r mo')) -> t_eq (tsem step nexit t mo K1) (tsem step nexit t mo K2).
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo K1 K2 HK; cbn [tsem].
  - exact (HK r mo).
  - intros tr. split.
    + intros [Hex|(rsp & mo' & evs & Hst & (tr0 & H0) & Hem)]; [left; exact Hex|].
      right. exists rsp, mo', evs. split; [exact Hst|].
      split; [exists tr0; exact (proj1 (IH rsp mo' K1 K2 HK tr0) H0)|].
      exact (proj1 (t_emit_eq evs _ _ (IH rsp mo' K1 K2 HK) tr) Hem).
    + intros [Hex|(rsp & mo' & evs & Hst & (tr0 & H0) & Hem)]; [left; exact Hex|].
      right. exists rsp, mo', evs. split; [exact Hst|].
      split; [exists tr0; exact (proj2 (IH rsp mo' K1 K2 HK tr0) H0)|].
      exact (proj2 (t_emit_eq evs _ _ (IH rsp mo' K1 K2 HK) tr) Hem).
  - intros tr. split.
    + intros (bs & Ht). exists bs. exact (proj1 (IH bs mo K1 K2 HK tr) Ht).
    + intros (bs & Ht). exists bs. exact (proj2 (IH bs mo K1 K2 HK tr) Ht).
Qed.

(** tsem of a bind: the first tree's, continued by the second's *)
Lemma tsem_bind : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo (K : R2 -> Model -> TSet),
  t_eq (tsem step nexit (bind node t h) mo K) (tsem step nexit t mo (fun r mo' => tsem step nexit (h r) mo' K)).
Proof.
  intros R1 R2 t. induction t as [r|n k IH|k IH]; intros h mo K; cbn [bind tsem].
  - apply t_eq_refl.
  - intros tr. split.
    + intros [Hex|(rsp & mo' & evs & Hst & (tr0 & H0) & Hem)]; [left; exact Hex|].
      right. exists rsp, mo', evs. split; [exact Hst|].
      split; [exists tr0; exact (proj1 (IH rsp h mo' K tr0) H0)|].
      exact (proj1 (t_emit_eq evs _ _ (IH rsp h mo' K) tr) Hem).
    + intros [Hex|(rsp & mo' & evs & Hst & (tr0 & H0) & Hem)]; [left; exact Hex|].
      right. exists rsp, mo', evs. split; [exact Hst|].
      split; [exists tr0; exact (proj2 (IH rsp h mo' K tr0) H0)|].
      exact (proj2 (t_emit_eq evs _ _ (IH rsp h mo' K) tr) Hem).
  - intros tr. split.
    + intros (bs & Ht). exists bs. exact (proj1 (IH bs h mo K tr) Ht).
    + intros (bs & Ht). exists bs. exact (proj2 (IH bs h mo K tr) Ht).
Qed.

(** sinv respects its continuation up to t_eq *)
Lemma sinv_ext : forall {R} (t : itree node R) mo (K1 K2 : R -> Model -> TSet),
  (forall r mo', t_eq (K1 r mo') (K2 r mo')) -> sinv step nexit silent t mo K1 -> sinv step nexit silent t mo K2.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo K1 K2 HK H; cbn [sinv] in H |- *.
  - exact I.
  - destruct H as (Hsl & Hrec). split.
    + intros Hn. destruct (Hsl Hn) as (Hx & Hsame). split; [exact Hx|].
      intros rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 (tr0 & H0).
      destruct (Hsame rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 (ex_intro _ tr0 (proj2 (tsem_ext (k rsp2) mo2 K1 K2 HK tr0) H0)))
        as (E & Hin).
      split; [exact E|]. intros tr Ht. apply (proj1 (tsem_ext (k rsp2) mo2 K1 K2 HK tr)). apply Hin.
      exact (proj2 (tsem_ext (k rsp1) mo1 K1 K2 HK tr) Ht).
    + intros rsp mo' evs Hst. exact (IH rsp mo' K1 K2 HK (Hrec rsp mo' evs Hst)).
  - destruct H as (Hsame & Hrec). split.
    + intros bs1 bs2 (tr0 & H0) tr Ht.
      apply (proj1 (tsem_ext (k bs2) mo K1 K2 HK tr)).
      apply (Hsame bs1 bs2 (ex_intro _ tr0 (proj2 (tsem_ext (k bs2) mo K1 K2 HK tr0) H0))).
      exact (proj2 (tsem_ext (k bs1) mo K1 K2 HK tr) Ht).
    + intros bs. exact (IH bs mo K1 K2 HK (Hrec bs)).
Qed.

(** r1 (F1): at a NON-silent node, prog_free and sinv read exactly as in r0 (for the io twins' node lemmas, which
    destruct them by shape: unit-d's JLiftIo) *)
Lemma prog_free_vis_ns : forall {X} n (k : resp -> itree node X) mo, ~ silent n ->
  prog_free step nexit silent (Vis n k) mo <->
  ((exists rsp mo' evs, step n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo'))
  /\ forall rsp mo' evs, step n mo rsp mo' evs -> prog_free step nexit silent (k rsp) mo'.
Proof.
  intros X n k mo Hns. cbn [prog_free]. split.
  - intros (H1 & H2). split; [exact (H1 Hns)| exact H2].
  - intros (H1 & H2). split; [intros _; exact H1| exact H2].
Qed.

Lemma sinv_vis_ns : forall {R} n (k : resp -> itree node R) mo K, ~ silent n ->
  sinv step nexit silent (Vis n k) mo K <->
  forall rsp mo' evs, step n mo rsp mo' evs -> sinv step nexit silent (k rsp) mo' K.
Proof.
  intros R n k mo K Hns. cbn [sinv]. split.
  - intros (_ & H). exact H.
  - intros H. split; [intros Hs; exfalso; exact (Hns Hs)| exact H].
Qed.

(** a path of a bind from a path of each part *)
Lemma tpath_bind_intro : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo tr1 r mo1 tr2 r2 mo2,
  tpath step t mo tr1 r mo1 -> tpath step (h r) mo1 tr2 r2 mo2 -> tpath step (bind node t h) mo (tr1 ++ tr2) r2 mo2.
Proof.
  intros R1 R2 t. induction t as [r0|n k IH|k IH]; intros h mo tr1 r mo1 tr2 r2 mo2 H1 H2; cbn [tpath bind] in H1 |- *.
  - destruct H1 as (-> & -> & ->). exact H2.
  - destruct H1 as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    exists rsp, m1, evs, (tr' ++ tr2). split; [exact Hst|]. split; [exact (IH rsp h m1 tr' r mo1 tr2 r2 mo2 Hp H2)|].
    symmetry. apply app_assoc.
  - destruct H1 as (bs & Hp). exists bs. exact (IH bs h mo tr1 r mo1 tr2 r2 mo2 Hp H2).
Qed.

Lemma prog_free_bind_l : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo,
  prog_free step nexit silent (bind node t h) mo -> prog_free step nexit silent t mo.
Proof.
  intros R1 R2 t. induction t as [r|n k IH|k IH]; intros h mo H; cbn [bind prog_free] in H |- *.
  - exact I.
  - destruct H as (Hex & Hk). split; [exact Hex|]. intros rsp mo' evs Hst. exact (IH rsp h mo' (Hk rsp mo' evs Hst)).
  - intros bs. exact (IH bs h mo (H bs)).
Qed.

Lemma prog_free_bind_r : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo tr r mo1,
  prog_free step nexit silent (bind node t h) mo -> tpath step t mo tr r mo1 -> prog_free step nexit silent (h r) mo1.
Proof.
  intros R1 R2 t. induction t as [r0|n k IH|k IH]; intros h mo tr r mo1 H Hp; cbn [bind prog_free tpath] in H, Hp.
  - destruct Hp as (-> & -> & ->). exact H.
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->). destruct H as (_ & Hk).
    exact (IH rsp h m1 tr' r mo1 (Hk rsp m1 evs Hst) Hp).
  - destruct Hp as (bs & Hp). exact (IH bs h mo tr r mo1 (H bs) Hp).
Qed.

Lemma sinv_bind_l : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo (K : R2 -> Model -> TSet),
  sinv step nexit silent (bind node t h) mo K -> sinv step nexit silent t mo (fun r mo' => tsem step nexit (h r) mo' K).
Proof.
  intros R1 R2 t. induction t as [r|n k IH|k IH]; intros h mo K H; cbn [bind sinv] in H |- *.
  - exact I.
  - destruct H as (Hsl & Hrec). split.
    + intros Hn. destruct (Hsl Hn) as (Hx & Hsame). split; [exact Hx|].
      intros rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 (tr0 & H0).
      destruct (Hsame rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2 (ex_intro _ tr0 (proj2 (tsem_bind (k rsp2) h mo2 K tr0) H0)))
        as (E & Hin).
      split; [exact E|]. intros tr Ht. apply (proj1 (tsem_bind (k rsp2) h mo2 K tr)). apply Hin.
      exact (proj2 (tsem_bind (k rsp1) h mo1 K tr) Ht).
    + intros rsp mo' evs Hst. exact (IH rsp h mo' K (Hrec rsp mo' evs Hst)).
  - destruct H as (Hsame & Hrec). split.
    + intros bs1 bs2 (tr0 & H0) tr Ht.
      apply (proj1 (tsem_bind (k bs2) h mo K tr)).
      apply (Hsame bs1 bs2 (ex_intro _ tr0 (proj2 (tsem_bind (k bs2) h mo K tr0) H0))).
      exact (proj2 (tsem_bind (k bs1) h mo K tr) Ht).
    + intros bs. exact (IH bs h mo K (Hrec bs)).
Qed.

Lemma sinv_bind_r : forall {R1 R2} (t : itree node R1) (h : R1 -> itree node R2) mo (K : R2 -> Model -> TSet) tr r mo1,
  sinv step nexit silent (bind node t h) mo K -> tpath step t mo tr r mo1 -> sinv step nexit silent (h r) mo1 K.
Proof.
  intros R1 R2 t. induction t as [r0|n k IH|k IH]; intros h mo K tr r mo1 H Hp; cbn [bind sinv tpath] in H, Hp.
  - destruct Hp as (-> & -> & ->). exact H.
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->). destruct H as (_ & Hrec).
    exact (IH rsp h m1 K tr' r mo1 (Hrec rsp m1 evs Hst) Hp).
  - destruct Hp as (bs & Hp). destruct H as (_ & Hrec). exact (IH bs h mo K tr r mo1 (Hrec bs) Hp).
Qed.

(** a silent tree's continued traces are those of any one of its paths' leaves (every branch is silent and, by sinv,
    has the same traces; the leaf's set holds the empty trace) *)
Lemma tsem_silent_path : forall {R} (t : itree node R) mo (K : R -> Model -> TSet) tr r mo',
  tpath step t mo tr r mo' -> silent_tree step silent t mo -> sinv step nexit silent t mo K -> K r mo' [] ->
  t_eq (tsem step nexit t mo K) (K r mo').
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo K tr r mo' Hp Hsl Hs H0;
    cbn [tpath silent_tree sinv tsem] in Hp, Hsl, Hs |- *.
  - destruct Hp as (-> & -> & ->). apply t_eq_refl.
  - destruct Hp as (rsp & mo1 & evs & tr' & Hst & Hp & ->). destruct Hsl as (Hn & Hsl). destruct Hs as (Hsil & Hrec).
    destruct (Hsil Hn) as (Hnx & Hsame).
    pose proof (IH rsp mo1 K tr' r mo' Hp (Hsl rsp mo1 evs Hst) (Hrec rsp mo1 evs Hst) H0) as IHr.
    (* r1: the witness path's continuation is live (it holds the leaf's empty trace) *)
    assert (NE : exists tr0, tsem step nexit (k rsp) mo1 K tr0) by (exists []; exact (proj2 (IHr []) H0)).
    intros tr0. split.
    + intros [(code & mo2 & Hex & _)|(rsp2 & mo2 & evs2 & Hst2 & _ & Hem)]; [exfalso; exact (Hnx code mo2 Hex)|].
      destruct (Hsame rsp2 mo2 evs2 rsp mo1 evs Hst2 Hst NE) as (-> & Hin).
      unfold t_emit in Hem. destruct Hem as [Hpre|(tr1 & -> & HT)].
      * apply is_prefix_nil_r in Hpre. subst tr0. exact H0.
      * apply (proj1 (IHr tr1)). exact (Hin tr1 HT).
    + intros HK. right. exists rsp, mo1, evs. split; [exact Hst|]. split; [exact NE|].
      destruct (Hsame rsp mo1 evs rsp mo1 evs Hst Hst NE) as (-> & _).
      unfold t_emit. right. exists tr0. split; [reflexivity|]. exact (proj2 (IHr tr0) HK).
  - destruct Hp as (bs & Hp). destruct Hs as (Hsame & Hrec).
    pose proof (IH bs mo K tr r mo' Hp (Hsl bs) (Hrec bs) H0) as IHr.
    assert (NE : exists tr0, tsem step nexit (k bs) mo K tr0) by (exists []; exact (proj2 (IHr []) H0)).
    intros tr0. split.
    + intros (bs' & Ht). exact (proj1 (IHr tr0) (Hsame bs' bs NE tr0 Ht)).
    + intros HK. exists bs. exact (proj2 (IHr tr0) HK).
Qed.

Lemma is_prefix_app_same : forall (evs a b : list event), is_prefix a b -> is_prefix (evs ++ a) (evs ++ b).
Proof. induction evs as [|e evs IH]; intros a b H; cbn [app is_prefix]; [exact H| split; [reflexivity| exact (IH a b H)]]. Qed.

(** the bridge: with the empty continuation, tsem is the prefix closure of [ttrace].  r1 (F1): no premise; a step
    counts in tsem only through a nonempty continuation, which by induction holds a complete trace (r0's
    ttrace_exists, which needed a step at every node, is gone with r0's prog_free) *)
Theorem tsem_ttrace : tsem_ttrace_stmt step nexit.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo tr; cbn [tsem].
  - split.
    + intros ->. exists []. split; [reflexivity| exact I].
    + intros (full & Hf & Hp). cbn [ttrace] in Hf. subst full. exact (is_prefix_nil_r tr Hp).
  - split.
    + intros [(code & mo' & Hex & Hp)|(rsp & mo' & evs & Hst & (tr0 & H0) & Hem)].
      * exists [ExitEv code (Fs.fs_observe (m_fs mo'))]. split; [| exact Hp]. cbn [ttrace]. left. exists code, mo'. split; [exact Hex| reflexivity].
      * unfold t_emit in Hem. destruct Hem as [Hpre|(tr' & -> & HT)].
        -- destruct (proj1 (IH rsp mo' tr0) H0) as (full & Hf & _).
           exists (evs ++ full). split; [| exact (is_prefix_app_r evs full tr Hpre)].
           cbn [ttrace]. right. exists rsp, mo', evs, full. split; [exact Hst|]. split; [exact Hf| reflexivity].
        -- destruct (proj1 (IH rsp mo' tr') HT) as (full & Hf & Hp).
           exists (evs ++ full). split; [| exact (is_prefix_app_same evs tr' full Hp)].
           cbn [ttrace]. right. exists rsp, mo', evs, full. split; [exact Hst|]. split; [exact Hf| reflexivity].
    + intros (full & Hf & Hp). cbn [ttrace] in Hf.
      destruct Hf as [(code & mo' & Hex & ->)|(rsp & mo' & evs & tr'' & Hst & Hf & ->)].
      * left. exists code, mo'. split; [exact Hex| exact Hp].
      * right. exists rsp, mo', evs. split; [exact Hst|].
        split; [exists tr''; apply (proj2 (IH rsp mo' tr'')); exists tr''; split; [exact Hf| apply is_prefix_refl]|].
        unfold t_emit.
        destruct (is_prefix_app_split evs tr'' tr Hp) as [Hpre|(b' & -> & Hb)]; [left; exact Hpre|].
        right. exists b'. split; [reflexivity|]. apply (proj2 (IH rsp mo' b')).
        exists tr''. split; [exact Hf| exact Hb].
  - split.
    + intros (bs & Ht). destruct (proj1 (IH bs mo tr) Ht) as (full & Hf & Hp).
      exists full. split; [exists bs; exact Hf| exact Hp].
    + intros (full & (bs & Hf) & Hp). exists bs. apply (proj2 (IH bs mo tr)). exists full. split; [exact Hf| exact Hp].
Qed.
End Trees.

(** [realizes] is exact: two trace sets a config realizes are one *)
Section RzUnique.
Variable segs : list Segment.

Lemma rz_incl_node : forall c I evs nx (T : I -> TSet), node_ok segs c I evs nx ->
  (forall i T2, realizes segs (nx i) T2 -> forall tr, T i tr -> T2 tr) ->
  forall T2, realizes segs c T2 -> forall tr, t_alt (fun i => t_emit (evs i) (T i)) tr -> T2 tr.
Proof.
  intros c I evs nx T Hn IH T2 H2. revert I evs nx T Hn IH.
  induction H2 as [c I' evs' nx' T' i0' Hn' Hc' IH2 | c Hh | c Ta Tb Hab IHab Heq];
    intros I evs nx T Hn IH tr (i & Hem).
  - destruct (proj2 Hn' (evs i) (SNext (nx i)) (proj1 Hn i)) as (j & Eev & Enx).
    injection Enx as Enx.
    exists j. unfold t_emit in Hem |- *. rewrite <- Eev.
    destruct Hem as [Hpre|(tr' & -> & HT)]; [left; exact Hpre|].
    right. exists tr'. split; [reflexivity|]. apply (IH i (T' j)); [rewrite Enx; exact (Hc' j)| exact HT].
  - exfalso. apply Hh. exact (sstep_halted_none segs c _ _ (sstep_cfg_sub segs rz_cfg _ _ _ (proj1 Hn i))).
  - apply (proj1 (Heq tr)). exact (IHab I evs nx T Hn IH tr (ex_intro _ i Hem)).
Qed.

Lemma realizes_incl : forall c T1, realizes segs c T1 -> forall T2, realizes segs c T2 -> forall tr, T1 tr -> T2 tr.
Proof.
  intros c T1 H1. induction H1 as [c I evs nx T i0 Hn Hc IH | c Hh | c Ta Tb Hab IH Heq]; intros T2 H2 tr Htr.
  - exact (rz_incl_node c I evs nx T Hn IH T2 H2 tr Htr).
  - cbv [t_nil] in Htr. subst tr. exact (realizes_nonempty segs c T2 H2).
  - apply (IH T2 H2 tr). exact (proj2 (Heq tr) Htr).
Qed.

Lemma realizes_unique : forall c T1 T2, realizes segs c T1 -> realizes segs c T2 -> t_eq T1 T2.
Proof. intros c T1 T2 H1 H2 tr. split; [exact (realizes_incl c T1 H1 T2 H2 tr)| exact (realizes_incl c T2 H2 T1 H1 tr)]. Qed.
End RzUnique.

Section JProofs.
Variable segs : list Segment.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St : Type}.

(** the exc continuation of a bind: Unr stays Unr, Ok p goes on with [f] *)
Definition hcont {A B} (f : A -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St B)
  : exc (A * St) -> itree node (exc (B * St)) :=
  fun r => match r with Unr => Ret Unr | Ok p => f (fst p) (snd p) end.

Lemma mbind_bind : forall {A B} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M
  St A) (f : A -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St B) s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mbind m f s = bind node (m s) (hcont
  f).
Proof. intros A B m f s. reflexivity. Qed.

Theorem J_bind : J_bind_stmt segs step nexit silent MR (St := St).
Proof.
  intros A B m f s Q1 Q c Hm Hf mm K HMR Hu Hp Hs Hleaf.
  rewrite mbind_bind in Hu, Hp, Hs, Hleaf |- *.
  set (K1 := fun (a : A) (s' : St) (mo' : Model) => tsem step nexit (f a s') mo' (kexc K)).
  assert (E : forall r mo', t_eq (tsem step nexit (hcont f r) mo' (kexc K)) (kexc K1 r mo')).
  { intros [|[a s']] mo'; cbn [hcont kexc tsem fst snd]; apply t_eq_refl. }
  assert (Hu1 : unr_free step (m s) mm).
  { intros tr mo' Hpath. apply (Hu (tr ++ []) mo').
    exact (tpath_bind_intro step (m s) (hcont f) mm tr Unr mo' [] Unr mo' Hpath (conj eq_refl (conj eq_refl eq_refl))). }
  pose proof (prog_free_bind_l step nexit silent (m s) (hcont f) mm Hp) as Hp1.
  pose proof (sinv_ext step nexit silent (m s) mm _ _ E (sinv_bind_l step nexit silent (m s) (hcont f) mm (kexc K) Hs)) as Hs1.
  assert (R : realizes segs c (tsem step nexit (m s) mm (kexc K1))).
  { apply (Hm mm K1 HMR Hu1 Hp1 Hs1).
    intros tr a s' mm' c' Hpath Hq1 HMR'.
    apply (Hf a s' c' Hq1 mm' K HMR').
    - intros tr2 mo2 Hpath2. apply (Hu (tr ++ tr2) mo2).
      exact (tpath_bind_intro step (m s) (hcont f) mm tr (Ok (a, s')) mm' tr2 Unr mo2 Hpath Hpath2).
    - exact (prog_free_bind_r step nexit silent (m s) (hcont f) mm tr (Ok (a, s')) mm' Hp Hpath).
    - exact (sinv_bind_r step nexit silent (m s) (hcont f) mm (kexc K) tr (Ok (a, s')) mm' Hs Hpath).
    - intros tr2 b s'' mm'' c'' Hpath2 Hq HMR''. apply (Hleaf (tr ++ tr2) b s'' mm'' c''); [| exact Hq| exact HMR''].
      exact (tpath_bind_intro step (m s) (hcont f) mm tr (Ok (a, s')) mm' tr2 (Ok (b, s'')) mm'' Hpath Hpath2). }
  eapply rz_conseq; [exact R|].
  eapply t_eq_trans; [apply t_eq_sym; apply (tsem_ext step nexit (m s) mm _ _ E)|].
  apply t_eq_sym. apply tsem_bind.
Qed.

Theorem J_path : J_path_stmt segs step nexit silent MR (St := St).
Proof.
  intros A act s Q P' c Hc Hsil Hpath mm K HMR Hu Hp Hs Hleaf.
  apply (Hc _ c eq_refl). intros c' HP'.
  destruct (Hpath c' mm HP' HMR) as (a & s' & mm' & Hp' & HMR' & Hq).
  pose proof (Hleaf [] a s' mm' c' Hp' Hq HMR') as R.
  eapply rz_conseq; [exact R|]. apply t_eq_sym.
  exact (tsem_silent_path step nexit silent (act s) mm (kexc K) [] (Ok (a, s')) mm' Hp' (Hsil mm HMR) Hs
           (realizes_nonempty segs c' _ R)).
Qed.

Theorem J_node : J_node_stmt segs step nexit silent MR (St := St).
Proof.
  intros A n dec s Q c I evs nx Hns Hn Hmatch mm K HMR Hu Hp Hs Hleaf.
  destruct (Hmatch mm HMR) as (Hfwd & Hbwd & Hnx).
  (* every model answer decodes (unr_free) *)
  assert (Hdec : forall rsp mo' ev, step n mm rsp mo' ev -> exists a, dec rsp = Some a).
  { intros rsp mo' ev Hst. destruct (dec rsp) as [a|] eqn:E; [exists a; reflexivity|]. exfalso.
    apply (Hu (ev ++ []) mo'). unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode. cbn [tpath]. exists
      rsp, mo', ev, [].
    split; [exact Hst|]. split; [rewrite E; cbn [tpath]; repeat split| reflexivity]. }
  (* a model answer's leaf, realized at its machine answer's config *)
  assert (Hrz : forall i rsp mo' a, step n mm rsp mo' (evs i) -> MR mo' (cfg_model (nx i)) -> dec rsp = Some a ->
                  Q a s (nx i) -> realizes segs (nx i) (K a s mo')).
  { intros i rsp mo' a Hst HMR' Ea HQ. apply (Hleaf (evs i ++ []) a s mo' (nx i)); [| exact HQ| exact HMR'].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode. cbn [tpath].
      exists rsp, mo', (evs i), [].
    split; [exact Hst|]. split; [rewrite Ea; cbn [tpath]; repeat split| reflexivity]. }
  (* each machine answer's continued traces: those of the model answers it matches *)
  set (T := fun (i : I) (tr : list event) => exists rsp mo' a, step n mm rsp mo' (evs i) /\ MR mo' (cfg_model (nx i))
                                                   /\ dec rsp = Some a /\ Q a s (nx i) /\ K a s mo' tr).
  assert (HT : forall i, realizes segs (nx i) (T i)).
  { intros i. destruct (Hfwd i) as (rsp & mo' & Hst & HMR' & HQ).
    destruct (Hdec rsp mo' (evs i) Hst) as (a & Ea).
    pose proof (Hrz i rsp mo' a Hst HMR' Ea (HQ a Ea)) as Rl.
    eapply rz_conseq; [exact Rl|]. intros tr. split.
    - intros Hk. exists rsp, mo', a. split; [exact Hst|]. split; [exact HMR'|]. split; [exact Ea|].
      split; [exact (HQ a Ea)| exact Hk].
    - intros (rsp2 & mo2 & a2 & Hst2 & HMR2 & Ea2 & HQ2 & Hk2).
      exact (realizes_incl segs (nx i) _ (Hrz i rsp2 mo2 a2 Hst2 HMR2 Ea2 HQ2) _ Rl tr Hk2). }
  (* some machine answer exists (prog_free, no exit) *)
  assert (Hi0 : exists i0 : I, True).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode in Hp. cbn
    [prog_free] in Hp. destruct Hp as (Hex & _).
    destruct (Hex Hns) as [(rsp & mo' & ev & Hst)|(code & mo' & Hex')].
    - destruct (Hbwd rsp mo' ev Hst) as (i & _). exists i. exact Logic.I.
    - exfalso. exact (Hnx code mo' Hex'). }
  destruct Hi0 as (i0 & _).
  apply (rz_conseq segs c (t_alt (fun i => t_emit (evs i) (T i)))); [exact (rz_node segs c I evs nx T i0 Hn HT)|].
  intros tr. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.msys, enode. cbn
    [tsem]. split.
  - intros (i & Hem). unfold t_emit in Hem.
    destruct Hem as [Hpre|(tr' & -> & (rsp2 & mo2 & a2 & Hst2 & HMR2 & Ea2 & HQ2 & Hk2))].
    + destruct (Hfwd i) as (rsp & mo' & Hst & HMR' & HQ). right. exists rsp, mo', (evs i). split; [exact Hst|].
      (* r1: the model answer's continuation is live, since its leaf is realized *)
      destruct (Hdec rsp mo' (evs i) Hst) as (a & Ea).
      split; [exists []; rewrite Ea; cbn [tsem kexc fst snd];
              exact (realizes_nonempty segs (nx i) _ (Hrz i rsp mo' a Hst HMR' Ea (HQ a Ea)))|].
      unfold t_emit. left. exact Hpre.
    + right. exists rsp2, mo2, (evs i). split; [exact Hst2|].
      split; [exists tr'; rewrite Ea2; cbn [tsem kexc fst snd]; exact Hk2|].
      unfold t_emit. right. exists tr'. split; [reflexivity|].
      rewrite Ea2. cbn [tsem kexc fst snd]. exact Hk2.
  - intros [(code & mo' & Hex & _)|(rsp & mo' & ev & Hst & _ & Hem)]; [exfalso; exact (Hnx code mo' Hex)|].
    destruct (Hbwd rsp mo' ev Hst) as (i & -> & HMR' & HQ). destruct (Hdec rsp mo' (evs i) Hst) as (a & Ea).
    exists i. unfold t_emit in Hem |- *. destruct Hem as [Hpre|(tr' & -> & Hk)]; [left; exact Hpre|].
    right. exists tr'. split; [reflexivity|]. exists rsp, mo', a.
    rewrite Ea in Hk. cbn [tsem kexc fst snd] in Hk.
    split; [exact Hst|]. split; [exact HMR'|]. split; [exact Ea|]. split; [exact (HQ a Ea)| exact Hk].
Qed.

(** r1 (         , rmain_stmtJ_obs): the OBSERVABLE consequences of a whole-program J triple, in the form Lib/ITreeInv's
    impl_run_traces_inv_cfg and Lib/ITree's impl_run_safe2 give on the plain image: the run's observable traces at the
    configuration ARE the prefix closure of the model's [ttrace], and no error transition is reachable *)
Theorem J_obs : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M St
  A) s c mm,
  J segs step nexit silent MR act s (fun _ _ _ => False) c -> MR mm (cfg_model c) ->
  unr_free step (act s) mm -> prog_free step nexit silent (act s) mm ->
  sinv step nexit silent (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil)) ->
  (forall tr, obs_trace_cfg segs rz_cfg c tr <-> exists full, ttrace step nexit (act s) mm full /\ is_prefix tr full)
  /\ ~ reaches_error_cfg segs rz_cfg c.
Proof.
  intros A act s c mm H HMR Hu Hp Hs.
  pose proof (srealizes_of_realizes segs c _ (J_full segs step nexit silent MR act s c mm H HMR Hu Hp Hs)) as SR.
  split.
  - intros tr. rewrite (srealizes_obs_iff segs c _ SR tr).
    assert (E : t_eq (tsem step nexit (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil)))
                     (tsem step nexit (act s) mm (fun _ _ => t_nil))).
    { apply tsem_ext. intros [|p] mo'; apply t_eq_refl. }
    rewrite (E tr). exact (tsem_ttrace step nexit _ (act s) mm tr).
  - exact (srealizes_no_error segs c _ SR).
Qed.

End JProofs.
