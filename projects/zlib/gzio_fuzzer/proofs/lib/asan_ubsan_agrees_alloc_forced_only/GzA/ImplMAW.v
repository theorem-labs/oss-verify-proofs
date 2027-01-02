(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree RzCPS Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA RzCPSI WPathA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------- *)
(* The bits a path reads                                                     *)
(* ------------------------------------------------------------------------- *)

(** The first [k] bits a path reads off [w]: [w]'s, then [false] once [w] is used up. *)
Definition wpad (k : nat) (w : list bool) : list bool := firstn k w ++ repeat false (k - length w).

Lemma wpad_0 : forall w, wpad 0 w = [].
Proof. intros w. reflexivity. Qed.

Lemma wpad_S : forall j w, wpad (S j) w = hd false w :: wpad j (tl w).
Proof.
  intros j [|b w]; unfold wpad; cbn [firstn length hd tl app].
  - rewrite firstn_nil, !Nat.sub_0_r. reflexivity.
  - reflexivity.
Qed.

Lemma wpad_length : forall k w, length (wpad k w) = k.
Proof. intros k w. unfold wpad. rewrite length_app, length_firstn, repeat_length. lia. Qed.

Lemma wpad_firstn : forall k w, k <= length w -> wpad k w = firstn k w.
Proof. intros k w H. unfold wpad. replace (k - length w) with 0 by lia. cbn [repeat]. apply app_nil_r. Qed.

Lemma wpad_app : forall u v j, wpad (length u + j) (u ++ v) = u ++ wpad j v.
Proof.
  induction u as [|x u IH]; intros v j; [reflexivity|]. cbn [length app].
  change (S (length u) + j) with (S (length u + j)). rewrite wpad_S. cbn [hd tl]. rewrite IH. reflexivity.
Qed.

(** [false]s after a word read as the word's own end. *)
Lemma wpad_falses : forall n w i, wpad n (w ++ repeat false i) = wpad n w.
Proof.
  induction n as [|n IH]; intros w i; [reflexivity|]. rewrite !wpad_S. destruct w as [|b w]; cbn [app hd tl].
  - destruct i as [|i]; cbn [repeat hd tl]; [reflexivity|]. specialize (IH [] i). cbn [app] in IH. rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** The word of a pair of words, the first read for [k] bits: those bits, then the second word; a first word
    shorter than [k] with nothing after it is its own (what it does not have reads [false]). *)
Definition wjoin (k : nat) (w1 w2 : list bool) : list bool :=
  match w2 with
  | [] => if Nat.ltb (length w1) k then w1 else wpad k w1
  | _ => wpad k w1 ++ w2
  end.

Lemma wjoin_surj : forall k w, exists p : list bool * list bool, wjoin k (fst p) (snd p) = w.
Proof.
  intros k w. destruct (Nat.ltb_spec (length w) k) as [Hlt|Hge].
  - exists (w, []). cbn [fst snd wjoin]. rewrite (proj2 (Nat.ltb_lt _ _) Hlt). reflexivity.
  - exists (firstn k w, skipn k w). cbn [fst snd]. unfold wjoin.
    rewrite (wpad_firstn k (firstn k w)) by (rewrite length_firstn; lia). rewrite firstn_firstn, Nat.min_id.
    pose proof (firstn_skipn k w) as FS. revert FS. destruct (skipn k w) as [|b r]; intros FS.
    + rewrite app_nil_r in FS. destruct (Nat.ltb _ _); exact FS.
    + exact FS.
Qed.

Lemma wpad_wjoin : forall k j w1 w2, wpad (k + j) (wjoin k w1 w2) = wpad k w1 ++ wpad j w2.
Proof.
  intros k j w1 w2. unfold wjoin. destruct w2 as [|b w2r].
  - assert (E : wpad (k + j) (wpad k w1) = wpad k w1 ++ wpad j []).
    { pose proof (wpad_app (wpad k w1) [] j) as H. rewrite wpad_length, app_nil_r in H. exact H. }
    destruct (Nat.ltb_spec (length w1) k) as [Hlt|Hge].
    + rewrite <- E. replace (wpad k w1) with (w1 ++ repeat false (k - length w1))
        by (unfold wpad; rewrite firstn_all2 by lia; reflexivity).
      rewrite wpad_falses. reflexivity.
    + exact E.
  - pose proof (wpad_app (wpad k w1) (b :: w2r) j) as H. rewrite wpad_length in H. exact H.
Qed.

Section ImplMAW.
Variable segs : list Segment.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable obs : Model -> Model -> Prop.
Hypothesis obs_refl : forall mo, obs mo mo.
Hypothesis obs_sym : forall mo1 mo2, obs mo1 mo2 -> obs mo2 mo1.
Hypothesis obs_trans : forall mo1 mo2 mo3, obs mo1 mo2 -> obs mo2 mo3 -> obs mo1 mo3.
Hypothesis nstep_obs : forall n mo1 mo2 rsp mo1' evs, obs mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obs mo1' mo2'.
(** What the nodes read of the model includes what the refusal bit reads: the fd table and the file system. *)
Hypothesis obs_fdfs : forall mo1 mo2, obs mo1 mo2 -> m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Context {St : Type}.

(* ------------------------------------------------------------------------- *)
(* Word-following paths                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma fs_refusable_obs : forall n mo1 mo2, obs mo1 mo2 -> fs_refusable n mo1 = fs_refusable n mo2.
Proof.
  intros n mo1 mo2 Ho. destruct (obs_fdfs mo1 mo2 Ho) as [Ef Es].
  unfold fs_refusable, fd_freeb. rewrite Ef, Es. reflexivity.
Qed.

Lemma refused_obs : forall n mo1 mo2 rsp, obs mo1 mo2 -> refused n mo1 rsp = refused n mo2 rsp.
Proof. intros n mo1 mo2 rsp Ho. unfold refused. rewrite (fs_refusable_obs n mo1 mo2 Ho). reflexivity. Qed.

Lemma wpathA_obs : forall {R} (t : itree node R) mo1 mo2 w tr r mo1' w', obs mo1 mo2 ->
  wpathA nstep t mo1 w tr r mo1' w' -> exists mo2', wpathA nstep t mo2 w tr r mo2' w' /\ obs mo1' mo2'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo1 mo2 w tr r mo1' w' Ho Hp; cbn in Hp |- *.
  - destruct Hp as (-> & -> & -> & ->). exists mo2. split; [repeat split| exact Ho].
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & -> & Hk).
    destruct (nstep_obs _ _ _ _ _ _ Ho Hst) as (m2 & Hst2 & Ho2).
    destruct (fs_refusable n mo1) eqn:Hr.
    + destruct Hk as (Hb & Hk). destruct (IH rsp _ _ _ _ _ _ _ Ho2 Hk) as (m3 & Hp3 & Ho3).
      exists m3. split; [| exact Ho3]. exists rsp, m2, evs, tr'. split; [exact Hst2|]. split; [reflexivity|].
      rewrite <- (fs_refusable_obs n mo1 mo2 Ho), Hr, <- (refused_obs n mo1 mo2 rsp Ho). split; [exact Hb| exact Hp3].
    + destruct (IH rsp _ _ _ _ _ _ _ Ho2 Hk) as (m3 & Hp3 & Ho3).
      exists m3. split; [| exact Ho3]. exists rsp, m2, evs, tr'. split; [exact Hst2|]. split; [reflexivity|].
      rewrite <- (fs_refusable_obs n mo1 mo2 Ho), Hr. exact Hp3.
  - destruct Hp as (bs & Hp). destruct (IH bs _ _ _ _ _ _ _ Ho Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [exists bs; exact Hp3| exact Ho3].
Qed.

(** The threaded bind: a path of [t] to [Ok x], then a path of [f x] from the word [t]'s path left. *)
Lemma wpathA_ebind : forall {X Y} (t : itree node (exc X)) (f : X -> itree node (exc Y)) mo w tr1 x mo1 w1 tr2 r mo2 w2,
  wpathA nstep t mo w tr1 (Ok x) mo1 w1 -> wpathA nstep (f x) mo1 w1 tr2 r mo2 w2 ->
  wpathA nstep (ebind t f) mo w (tr1 ++ tr2) r mo2 w2.
Proof.
  intros X Y t f. induction t as [r0|n k IH|k IH]; intros mo w tr1 x mo1 w1 tr2 r mo2 w2 H1 H2; cbn in H1.
  - destruct H1 as (-> & -> & -> & ->). exact H2.
  - destruct H1 as (rsp & m1 & evs & tr' & Hst & -> & Hk). unfold ebind. cbn [bind wpathA].
    exists rsp, m1, evs, (tr' ++ tr2). split; [exact Hst|]. split; [rewrite <- app_assoc; reflexivity|].
    destruct (fs_refusable n mo).
    + destruct Hk as (Hb & Hk). split; [exact Hb| exact (IH rsp _ _ _ _ _ _ _ _ _ _ Hk H2)].
    + exact (IH rsp _ _ _ _ _ _ _ _ _ _ Hk H2).
  - destruct H1 as (bs & Hk). unfold ebind. cbn [bind wpathA].
    exists bs. exact (IH bs _ _ _ _ _ _ _ _ _ _ Hk H2).
Qed.

(** ... and every path of [ebind t f] to a result is one. *)

(** A path reads its own bits [u]: the first [length u] bits of the word (padded), and it follows any word that
    starts with them, leaving the rest. *)
Lemma wpathA_rebase : forall {R} (t : itree node R) mo w tr r mo' w', wpathA nstep t mo w tr r mo' w' ->
  exists u, u = wpad (length u) w /\ w' = skipn (length u) w /\ forall x, wpathA nstep t mo (u ++ x) tr r mo' x.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w tr r mo' w' H; cbn in H.
  - destruct H as (E1 & E2 & E3 & ->). exists []. split; [reflexivity|]. split; [reflexivity|].
    intros x. cbn. repeat split; assumption.
  - destruct H as (rsp & m1 & evs & tr' & Hst & -> & Hk). destruct (fs_refusable n mo) eqn:Hr.
    + destruct Hk as (Hb & Hk). destruct (IH rsp _ _ _ _ _ _ Hk) as (u & Hu & Hw & Hall).
      exists (hd false w :: u). cbn [length]. rewrite wpad_S, <- Hu.
      split; [reflexivity|]. split; [rewrite Hw; destruct w as [|b0 w0]; cbn [tl]; [rewrite !skipn_nil|]; reflexivity|].
      intros x. cbn [wpathA app hd tl].
      exists rsp, m1, evs, tr'. split; [exact Hst|]. split; [reflexivity|]. rewrite Hr.
      split; [exact Hb| exact (Hall x)].
    + destruct (IH rsp _ _ _ _ _ _ Hk) as (u & Hu & Hw & Hall). exists u. split; [exact Hu|]. split; [exact Hw|].
      intros x. cbn [wpathA]. exists rsp, m1, evs, tr'. split; [exact Hst|]. split; [reflexivity|]. rewrite Hr.
      exact (Hall x).
  - destruct H as (bs & Hk). destruct (IH bs _ _ _ _ _ _ Hk) as (u & Hu & Hw & Hall). exists u.
    split; [exact Hu|]. split; [exact Hw|]. intros x. cbn [wpathA]. exists bs. exact (Hall x).
Qed.

(** A path that used up a word padded with [false]s follows the word itself (the [false]s are what it reads
    once the word is used up). *)
Lemma wpathA_drop_falses : forall {R} (t : itree node R) mo w j tr r mo',
  wpathA nstep t mo (w ++ repeat false j) tr r mo' [] -> wpathA nstep t mo w tr r mo' [].
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo w j tr r mo' H; cbn in H |- *.
  - destruct H as (E1 & E2 & E3 & E4). symmetry in E4. apply app_eq_nil in E4. destruct E4 as [-> _].
    repeat split; assumption.
  - destruct H as (rsp & m1 & evs & tr' & Hst & -> & Hk). exists rsp, m1, evs, tr'. split; [exact Hst|].
    split; [reflexivity|]. destruct (fs_refusable n mo).
    + destruct Hk as (Hb & Hk). destruct w as [|b w].
      * cbn [app] in Hb, Hk |- *. destruct j as [|j]; cbn [repeat hd tl] in Hb, Hk |- *.
        -- split; [exact Hb|]. exact (IH rsp m1 [] 0 tr' r mo' Hk).
        -- split; [exact Hb|]. exact (IH rsp m1 [] j tr' r mo' Hk).
      * cbn [app hd tl] in Hb, Hk |- *. split; [exact Hb| exact (IH rsp m1 w j tr' r mo' Hk)].
    + exact (IH rsp m1 w j tr' r mo' Hk).
  - destruct H as (bs & Hk). exists bs. exact (IH bs mo w j tr r mo' Hk).
Qed.

(** A path that reads [k] bits whatever follows them follows each joined word, leaving the second word. *)
Lemma wpathA_wjoin : forall {R} (t : itree node R) mo k w1 w2 tr r (P : Model -> Prop),
  (forall rest, exists mo1, wpathA nstep t mo (wpad k w1 ++ rest) tr r mo1 rest /\ P mo1) ->
  exists mo1, wpathA nstep t mo (wjoin k w1 w2) tr r mo1 w2 /\ P mo1.
Proof.
  intros R t mo k w1 w2 tr r P H. unfold wjoin. destruct w2 as [|b w2r].
  - destruct (H []) as (mo1 & Hp & HP). exists mo1. split; [| exact HP]. rewrite app_nil_r in Hp.
    destruct (Nat.ltb_spec (length w1) k) as [Hlt|Hge]; [| exact Hp].
    unfold wpad in Hp. rewrite firstn_all2 in Hp by lia. exact (wpathA_drop_falses _ _ _ _ _ _ _ Hp).
  - exact (H (b :: w2r)).
Qed.

(* ------------------------------------------------------------------------- *)
(* The two refinements                                                       *)
(* ------------------------------------------------------------------------- *)

(** A whole call: some rest of the word is left. *)
Definition implMAW {A} (act : @Mg node St A) (s : St) (Q : A -> St -> config -> Prop) (c : config) : Prop :=
  unr_free node nstep (act s) (cfg_model c) /\ prog_free node nstep (act s) (cfg_model c) ->
  cpsI segs (eq c) (fun (w : list bool) c' => exists a s' mo1 w',
      wpathA nstep (act s) (cfg_model c) w [] (Ok (a, s')) mo1 w' /\ obs mo1 (cfg_model c') /\ Q a s' c').

(** A piece: exactly [k] bits are read, whatever follows them. *)
Definition implMAWk (k : nat) {A} (act : @Mg node St A) (s : St) (Q : A -> St -> config -> Prop) (c : config) : Prop :=
  unr_free node nstep (act s) (cfg_model c) /\ prog_free node nstep (act s) (cfg_model c) ->
  cpsI segs (eq c) (fun (w : list bool) c' => exists a s', Q a s' c' /\
    forall rest, exists mo1, wpathA nstep (act s) (cfg_model c) (wpad k w ++ rest) [] (Ok (a, s')) mo1 rest
                             /\ obs mo1 (cfg_model c')).

Lemma implMAW_mono : forall {A} (act : @Mg node St A) s (Q Q' : A -> St -> config -> Prop) c,
  implMAW act s Q c -> (forall a s' c', Q a s' c' -> Q' a s' c') -> implMAW act s Q' c.
Proof.
  intros A act s Q Q' c H HQ Hu. eapply cpsI_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros w c' (a & s' & mo1 & w' & Hp & Ho & Hq). exists a, s', mo1, w'.
  split; [exact Hp|]. split; [exact Ho| exact (HQ _ _ _ Hq)].
Qed.

Lemma implMAWk_mono : forall k {A} (act : @Mg node St A) s (Q Q' : A -> St -> config -> Prop) c,
  implMAWk k act s Q c -> (forall a s' c', Q a s' c' -> Q' a s' c') -> implMAWk k act s Q' c.
Proof.
  intros k A act s Q Q' c H HQ Hu. eapply cpsI_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros w c' (a & s' & Hq & Hall). exists a, s'. split; [exact (HQ _ _ _ Hq)| exact Hall].
Qed.

(** A piece is a whole call. *)
Lemma implMAWk_implMAW : forall k {A} (act : @Mg node St A) s (Q : A -> St -> config -> Prop) c,
  implMAWk k act s Q c -> implMAW act s Q c.
Proof.
  intros k A act s Q c H Hu. eapply cpsI_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros w c' (a & s' & Hq & Hall). destruct (Nat.le_gt_cases k (length w)) as [Hle|Hgt].
  - destruct (Hall (skipn k w)) as (mo1 & Hp & Ho). rewrite (wpad_firstn k w Hle), firstn_skipn in Hp.
    exists a, s', mo1, (skipn k w). split; [exact Hp|]. split; [exact Ho| exact Hq].
  - destruct (Hall []) as (mo1 & Hp & Ho). rewrite app_nil_r in Hp. unfold wpad in Hp. rewrite firstn_all2 in Hp by lia.
    exists a, s', mo1, []. split; [exact (wpathA_drop_falses _ _ _ _ _ _ _ Hp)|]. split; [exact Ho| exact Hq].
Qed.

(** What a word's configs carry, read as a path of the tree ([wpathA_tpath]). *)

Lemma implMAWk_ret : forall {A} (a : A) s (Q : A -> St -> config -> Prop) c, Q a s c -> implMAWk 0 (mretg node a) s Q c.
Proof.
  intros A a s Q c HQ _. eapply cpsI_conseq; [apply (cpsI_word_end segs (eq c) (eq c) (cps_refl segs _))|
                                               intros c0 E; exact E|].
  intros w c' <-. exists a, s. split; [exact HQ|]. intros rest. exists (cfg_model c).
  split; [cbn; repeat split| apply obs_refl].
Qed.



(** Each config of a set refines with its own word family: so does the set. *)
Lemma cpsI_of_each : forall {I} (P : config -> Prop) (R : I -> config -> Prop),
  (forall c', P c' -> cpsI segs (eq c') R) -> cpsI segs P R.
Proof. intros I P R H T c HP Hk. exact (H c HP T c eq_refl Hk). Qed.

(** A machine step in front (a runtime call; an evt stretch) that keeps [obs]. *)
Lemma implMAWk_cps : forall k {A} (act : @Mg node St A) s (Q : A -> St -> config -> Prop) (P' : config -> Prop) c,
  cps segs (eq c) P' -> (forall c', P' c' -> obs (cfg_model c) (cfg_model c') /\ implMAWk k act s Q c') ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q P' c Hc Hk [Hu Hpf]. eapply cps_cpsI; [exact Hc|]. apply cpsI_of_each. intros c' HP'.
  destruct (Hk c' HP') as (Ho & Hi).
  eapply cpsI_conseq; [exact (Hi (conj (unr_free_obs node nstep obs obs_sym nstep_obs _ _ _ Ho Hu)
                                       (prog_free_obs node nstep obs obs_sym nstep_obs _ _ _ Ho Hpf)))
                      | intros c0 E; exact E|].
  intros w c'' (a & s' & Hq & Hall). exists a, s'. split; [exact Hq|]. intros rest.
  destruct (Hall rest) as (mo1 & Hp & Ho1).
  destruct (wpathA_obs _ _ _ _ _ _ _ _ (obs_sym _ _ Ho) Hp) as (mo2 & Hp2 & Ho2).
  exists mo2. split; [exact Hp2| exact (obs_trans _ _ _ (obs_sym _ _ Ho2) Ho1)].
Qed.

Lemma implMAW_cps : forall {A} (act : @Mg node St A) s (Q : A -> St -> config -> Prop) (P' : config -> Prop) c,
  cps segs (eq c) P' -> (forall c', P' c' -> obs (cfg_model c) (cfg_model c') /\ implMAW act s Q c') ->
  implMAW act s Q c.
Proof.
  intros A act s Q P' c Hc Hk [Hu Hpf]. eapply cps_cpsI; [exact Hc|]. apply cpsI_of_each. intros c' HP'.
  destruct (Hk c' HP') as (Ho & Hi).
  eapply cpsI_conseq; [exact (Hi (conj (unr_free_obs node nstep obs obs_sym nstep_obs _ _ _ Ho Hu)
                                       (prog_free_obs node nstep obs obs_sym nstep_obs _ _ _ Ho Hpf)))
                      | intros c0 E; exact E|].
  intros w c'' (a & s' & mo1 & w' & Hp & Ho1 & Hq).
  destruct (wpathA_obs _ _ _ _ _ _ _ _ (obs_sym _ _ Ho) Hp) as (mo2 & Hp2 & Ho2).
  exists a, s', mo2, w'. split; [exact Hp2|]. split; [exact (obs_trans _ _ _ (obs_sym _ _ Ho2) Ho1)| exact Hq].
Qed.

(** A tree whose paths read no bit: each path follows every word, leaving it whole ([nobitsA]). *)
Definition wnobits {X} (t : itree node (exc X)) (mo : Model) : Prop :=
  forall tr r mo', tpath nstep t mo tr r mo' -> forall w, wpathA nstep t mo w tr r mo' w.

(** An implMA stretch that reads no bit is a 0-bit piece. *)
Lemma implMAWk_of_implMA : forall {A} (act : @Mg node St A) s (Q : A -> St -> config -> Prop) c,
  wnobits (act s) (cfg_model c) -> implMA segs node nstep obs act s Q c -> implMAWk 0 act s Q c.
Proof.
  intros A act s Q c Hn H Hu. eapply cpsI_conseq; [exact (cpsI_word_end segs _ _ (H Hu))| intros c0 E; exact E|].
  intros w c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s'. split; [exact Hq|]. intros rest.
  exists mo1. split; [exact (Hn _ _ _ Hp rest)| exact Ho].
Qed.

(** A node ([msys n dec]): the trap's word-indexed walk, each word's configs the end of one node step whose
    refusal bit is the word's first bit when the node may refuse here.  One bit where it may refuse, none
    elsewhere. *)
Lemma implMAWk_sys : forall {A} (n : node) (dec : resp -> option A) (s : St) (Q : A -> St -> config -> Prop)
    (c : config) (P : list bool -> config -> Prop),
  cpsI segs (eq c) P ->
  (forall w c', P w c' -> exists rsp mo1 a, nstep n (cfg_model c) rsp mo1 []
      /\ (if fs_refusable n (cfg_model c) then refused n (cfg_model c) rsp = hd false w else True)
      /\ dec rsp = Some a /\ obs mo1 (cfg_model c') /\ Q a s c') ->
  implMAWk (if fs_refusable n (cfg_model c) then 1 else 0) (msys n dec) s Q c.
Proof.
  intros A n dec s Q c P HP Hk _. eapply cpsI_conseq; [exact HP| intros c0 E; exact E|].
  intros w c' Hc'. destruct (Hk w c' Hc') as (rsp & mo1 & a & Hst & Hb & Hd & Ho & Hq).
  exists a, s. split; [exact Hq|]. intros rest. exists mo1. split; [| exact Ho].
  unfold msys, enode. cbn [wpathA]. exists rsp, mo1, [], []. split; [exact Hst|]. split; [reflexivity|].
  revert Hb. destruct (fs_refusable n (cfg_model c)); intros Hb.
  - rewrite wpad_S, wpad_0. cbn [app hd tl]. split; [exact Hb|]. rewrite Hd. cbn. repeat split.
  - rewrite wpad_0. cbn [app]. rewrite Hd. cbn. repeat split.
Qed.

(** Two pieces in sequence: [k] bits, then [j]. *)
Lemma implMAWk_bind : forall k j {A B} (m : @Mg node St A) (f : A -> @Mg node St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk k m s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAWk j (f a) s' Q c') ->
  implMAWk (k + j) (mbindg node m f) s Q c.
Proof.
  intros k j A B m f s Q1 Q c Hm Hf [Hu Hpf]. unfold mbindg in Hu, Hpf |- *. cbv beta in Hu, Hpf |- *.
  pose proof (Hm (conj (unr_free_ebind_l node nstep _ _ _ Hu) (prog_free_ebind_l node nstep _ _ _ Hpf))) as HM.
  intros T c0 E Hk. subst c0.
  apply (rz_conseq' segs c (t_alt (fun w1 => t_alt (fun w2 => T (wjoin k w1 w2))))).
  - apply (HM _ c eq_refl). intros w1 c' (a & s' & Hq1 & Hall1).
    destruct (Hall1 []) as (mo0 & Hp0 & Ho0).
    assert (Hp0t : tpath nstep (m s) (cfg_model c) [] (Ok (a, s')) mo0) by exact (wpathA_tpath nstep _ _ _ _ _ _ _ Hp0).
    assert (Hu2 : unr_free node nstep (f a s') (cfg_model c')).
    { eapply (unr_free_obs node nstep obs obs_sym nstep_obs); [exact Ho0|].
      exact (unr_free_ebind_r node nstep _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hu Hp0t). }
    assert (Hpf2 : prog_free node nstep (f a s') (cfg_model c')).
    { eapply (prog_free_obs node nstep obs obs_sym nstep_obs); [exact Ho0|].
      exact (prog_free_ebind_r node nstep _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hpf Hp0t). }
    apply (Hf a s' c' Hq1 (conj Hu2 Hpf2) (fun w2 => T (wjoin k w1 w2)) c' eq_refl).
    intros w2 c'' (b & s'' & Hq2 & Hall2). apply Hk. exists b, s''. split; [exact Hq2|]. intros rest.
    destruct (Hall1 (wpad j w2 ++ rest)) as (mo1 & Hp1 & Ho1).
    destruct (Hall2 rest) as (mo2 & Hp2 & Ho2).
    destruct (wpathA_obs _ _ _ _ _ _ _ _ (obs_sym _ _ Ho1) Hp2) as (mo3 & Hp3 & Ho3).
    exists mo3. split.
    + rewrite wpad_wjoin, <- app_assoc.
      exact (wpathA_ebind (m s) (fun p => f (fst p) (snd p)) (cfg_model c) _ [] (a, s') mo1 _ [] (Ok (b, s'')) mo3 rest
               Hp1 Hp3).
    + exact (obs_trans _ _ _ (obs_sym _ _ Ho3) Ho2).
  - intros tr. split.
    + intros (w1 & w2 & Ht). exists (wjoin k w1 w2). exact Ht.
    + intros (w & Ht). destruct (wjoin_surj k w) as ([w1 w2] & Ew). cbn [fst snd] in Ew. exists w1, w2. rewrite Ew.
      exact Ht.
Qed.

(** A piece, then a whole call. *)
Lemma implMAW_bind : forall k {A B} (m : @Mg node St A) (f : A -> @Mg node St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk k m s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAW (f a) s' Q c') -> implMAW (mbindg node m f) s Q c.
Proof.
  intros k A B m f s Q1 Q c Hm Hf [Hu Hpf]. unfold mbindg in Hu, Hpf |- *. cbv beta in Hu, Hpf |- *.
  pose proof (Hm (conj (unr_free_ebind_l node nstep _ _ _ Hu) (prog_free_ebind_l node nstep _ _ _ Hpf))) as HM.
  intros T c0 E Hk. subst c0.
  apply (rz_conseq' segs c (t_alt (fun w1 => t_alt (fun w2 => T (wjoin k w1 w2))))).
  - apply (HM _ c eq_refl). intros w1 c' (a & s' & Hq1 & Hall1).
    destruct (Hall1 []) as (mo0 & Hp0 & Ho0).
    assert (Hp0t : tpath nstep (m s) (cfg_model c) [] (Ok (a, s')) mo0) by exact (wpathA_tpath nstep _ _ _ _ _ _ _ Hp0).
    assert (Hu2 : unr_free node nstep (f a s') (cfg_model c')).
    { eapply (unr_free_obs node nstep obs obs_sym nstep_obs); [exact Ho0|].
      exact (unr_free_ebind_r node nstep _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hu Hp0t). }
    assert (Hpf2 : prog_free node nstep (f a s') (cfg_model c')).
    { eapply (prog_free_obs node nstep obs obs_sym nstep_obs); [exact Ho0|].
      exact (prog_free_ebind_r node nstep _ (fun p => f (fst p) (snd p)) _ _ (a, s') _ Hpf Hp0t). }
    apply (Hf a s' c' Hq1 (conj Hu2 Hpf2) (fun w2 => T (wjoin k w1 w2)) c' eq_refl).
    intros w2 c'' (b & s'' & mo2 & w2' & Hp2 & Ho2 & Hq2). apply Hk.
    destruct (wpathA_wjoin (m s) (cfg_model c) k w1 w2 [] (Ok (a, s')) (fun mo1 => obs mo1 (cfg_model c')) Hall1)
      as (mo1 & Hp1 & Ho1).
    destruct (wpathA_obs _ _ _ _ _ _ _ _ (obs_sym _ _ Ho1) Hp2) as (mo3 & Hp3 & Ho3).
    exists b, s'', mo3, w2'. split.
    + exact (wpathA_ebind (m s) (fun p => f (fst p) (snd p)) (cfg_model c) _ [] (a, s') mo1 _ [] (Ok (b, s'')) mo3 w2'
               Hp1 Hp3).
    + split; [exact (obs_trans _ _ _ (obs_sym _ _ Ho3) Ho2)| exact Hq2].
  - intros tr. split.
    + intros (w1 & w2 & Ht). exists (wjoin k w1 w2). exact Ht.
    + intros (w & Ht). destruct (wjoin_surj k w) as ([w1 w2] & Ew). cbn [fst snd] in Ew. exists w1, w2. rewrite Ew.
      exact Ht.
Qed.

End ImplMAW.
