(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/ITreeA.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67: its definition ptraces (lines 171-172), here ptr, written over pclose;
   the rest of this file is new; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 22 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/RSimProg.v (lines 19-23, 28, 468:
   io_node, REQMAX and CK, here drv_node with fewer nodes, REQMAX, and CKq with its rate an argument),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/Prog.v (line 36: argv_Z, here pa_argv),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivPA.v (lines 38-78, 85-88: the record
   AAllocOK and AHAND, here AllocLaws with fewer and weaker fields and AStart) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/EquivShared.v (lines 174-175, 436-445:
   to_bytes_app, and diag_pieces, here diag_bytes with the pieces joined), all at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other definitions and lemmas are new; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 9
   comments are reworded in the modules PASem (1), PALaws (8); a new comment says what the modules hold; the proofs are
   the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PASem.v,
   sha256 e18b8c370dc3301dca75b50624d7d1805b0dc7b027a6d111035244a2f336a551;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PALaws.v,
   sha256 68b93be0a7ed079c59556042206ff6af277e7e629fe11863f184e7e813d5b4a8. *)
(* 2 modules, each named after the file that it was; other files name them AllocatorLemma_PASemAndPALaws.<module>.
   What they hold:
   - trace rules for computations of the driver's monad, which the proofs about the program use: PASem;
   - the allocator laws, and the statements about the program over any allocator that meets them: PALaws. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Monad Prelim Stdio
  ProgramModel Driver ProgA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PATot OTraces OModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.

Module PASem.
(** * PASem: one-sided trace rules for the driver's monad (the ASan-allocator lemma)

    The framework that the proof of [PALaws.progA_model_stmt] is written
    in.  It is about one program only: no second program, no simulation
    relation.

    A computation [c : M St A] runs from a state [s] and a process model
    [mo] (an itree over syscall nodes, [Spec/Monad]).  Two judgments:
    - [msound c s mo Q X]: if every node on the way is safe ([tglob]),
      every path of [c s] ends in [Ok (a, s')] with [Q a s' mo' tr] (so no
      path reaches an unreachable leaf), and every exit trace is in [X];
    - [mreach c s mo a s' mo' tr]: one path of [c s] ends in [Ok (a, s')]
      at [mo'] with trace [tr].
    [msound] gives the inclusion "program in model"; [mreach] and
    [mexit] give "model in program".  [ptr_of_exits] turns both, for the
    whole program, into the trace-set equality the statements read.

    Generic: any state type [St], any node step relation [step] and node
    safety [Phi].  The step relation enters the driver's own nodes only
    through [al_io] of [PALaws.AllocLaws].

    Depends on [Lib/ITree], [Lib/Nodes], [Spec/Monad] and [ck/PATot] ([tglob], [STOT]).
    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad.
Import PATot OTraces.
Import ListNotations.
Import ITree.Exc.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Notation M := Monad.M.

Section Sem.
Context {St : Type}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi : node -> Model -> Prop.

(** ** The judgments *)

Definition msound {A} (c : M St A) (s : St) (mo : Model)
    (Q : A -> St -> Model -> list event -> Prop) (X : list event -> Prop) : Prop :=
  tglob step Phi (c s) mo ->
  (forall tr r mo', tpath step (c s) mo tr r mo' -> exists a s', r = Ok (a, s') /\ Q a s' mo' tr)
  /\ (forall tr, texit step nexit (c s) mo tr -> X tr).

Definition mreach {A} (c : M St A) (s : St) (mo : Model) (a : A) (s' : St) (mo' : Model) (tr : list event) : Prop :=
  tpath step (c s) mo tr (Ok (a, s')) mo'.

Definition mexit {A} (c : M St A) (s : St) (mo : Model) (tr : list event) : Prop :=
  texit step nexit (c s) mo tr.

(** ** Sound rules *)

Lemma msound_conseq : forall {A} (c : M St A) s mo (Q Q' : A -> St -> Model -> list event -> Prop) (X X' : list event -> Prop),
  msound c s mo Q X -> (forall a s' mo' tr, Q a s' mo' tr -> Q' a s' mo' tr) -> (forall tr, X tr -> X' tr) ->
  msound c s mo Q' X'.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A c s mo Q Q' X X' H HQ HX G. destruct (H G) as [H1 H2]. split.
  - intros tr r mo' Hp. destruct (H1 _ _ _ Hp) as (a & s' & -> & Hq). exists a, s'. auto.
  - intros tr Hx. auto.
Qed.

Lemma msound_ret : forall {A} (a : A) s mo Q X, Q a s mo [] -> msound (mret a) s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A a s mo Q X H _. split.
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). exists a, s. auto.
  - intros tr Hx. destruct Hx.
Qed.

Lemma msound_get : forall s mo (Q : St -> St -> Model -> list event -> Prop) X, Q s s mo [] -> msound mget s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros s mo Q X H _. split.
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). exists s, s. auto.
  - intros tr Hx. destruct Hx.
Qed.

Lemma msound_upd : forall f s mo (Q : unit -> St -> Model -> list event -> Prop) X, Q tt (f s) mo [] -> msound (mupd f) s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros f s mo Q X H _. split.
  - intros tr r mo' Hp. cbn in Hp. destruct Hp as (<- & -> & ->). exists tt, (f s). auto.
  - intros tr Hx. destruct Hx.
Qed.

Lemma msound_bind : forall {A B} (m : M St A) (k : A -> M St B) s mo Q1 X1 (Q : B -> St -> Model -> list event -> Prop) X,
  msound m s mo Q1 X1 ->
  (forall a s1 mo1 tr1, Q1 a s1 mo1 tr1 -> mreach m s mo a s1 mo1 tr1 ->
     msound (k a) s1 mo1 (fun b s2 mo2 tr2 => Q b s2 mo2 (tr1 ++ tr2)) (fun tr2 => X (tr1 ++ tr2))) ->
  (forall tr, X1 tr -> X tr) ->
  msound (mbind m k) s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A B m k s mo Q1 X1 Q X Hm Hk HX G. unfold mbind in G |- *.
  pose proof (tglob_ebind_l step Phi _ _ _ G) as Gm.
  destruct (Hm Gm) as [M1 M2]. split.
  - intros tr r mo' Hp. apply tpath_ebind in Hp.
    destruct Hp as [[Hp ->]|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hp2 & ->)].
    + destruct (M1 _ _ _ Hp) as (a & s' & E & _). discriminate.
    + destruct (M1 _ _ _ Hp1) as (a' & s1' & E & Hq). injection E as <- <-. cbn [fst snd] in Hp2.
      pose proof (tglob_ebind_r step Phi _ _ _ _ _ _ G Hp1) as Gk. cbn [fst snd] in Gk.
      destruct (Hk _ _ _ _ Hq Hp1 Gk) as [K1 _]. exact (K1 _ _ _ Hp2).
  - intros tr Hx. apply texit_ebind in Hx. destruct Hx as [Hx|(tr1 & [a s1] & mo1 & tr2 & Hp1 & Hx2 & ->)].
    + apply HX. exact (M2 _ Hx).
    + destruct (M1 _ _ _ Hp1) as (a' & s1' & E & Hq). injection E as <- <-. cbn [fst snd] in Hx2.
      pose proof (tglob_ebind_r step Phi _ _ _ _ _ _ G Hp1) as Gk. cbn [fst snd] in Gk.
      destruct (Hk _ _ _ _ Hq Hp1 Gk) as [_ K2]. exact (K2 _ Hx2).
Qed.

Lemma msound_sys : forall {A} n (dec : resp -> option A) s mo (Q : A -> St -> Model -> list event -> Prop) X,
  (forall rsp mo' evs, step n mo rsp mo' evs -> exists a, dec rsp = Some a /\ Q a s mo' evs) ->
  (forall code mo', nexit n mo code mo' -> X [ExitEv code (m_fs mo')]) ->
  msound (msys n dec) s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A n dec s mo Q X Hs Hx _. unfold msys. split.
  - intros tr r mo' Hp. apply tpath_enode in Hp. destruct Hp as (rsp & Hst & ->).
    destruct (Hs _ _ _ Hst) as (a & -> & Hq). exists a, s. auto.
  - intros tr Hp. apply texit_enode in Hp. destruct Hp as (code & mo' & Hn & ->). exact (Hx _ _ Hn).
Qed.

(** A silent total computation ([STOT], as the allocator laws state theirs). *)
Lemma msound_stot : forall {A} (c : M St A) s mo (P : A -> St -> Model -> Prop) (Q : A -> St -> Model -> list event -> Prop) X,
  (tglob step Phi (c s) mo -> STOT step (fun R0 => texit (R:=R0) step nexit) (c s) mo P) ->
  (forall a s' mo', P a s' mo' -> mreach c s mo a s' mo' [] -> Q a s' mo' []) ->
  msound c s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A c s mo P Q X HS HQ G. destruct (HS G) as (S1 & S2 & _). split.
  - intros tr r mo' Hp. destruct (S1 _ _ _ Hp) as (-> & a & s' & -> & HP). exists a, s'. split; [reflexivity|].
    apply HQ; [exact HP | exact Hp].
  - intros tr Hx. exfalso. exact (S2 _ Hx).
Qed.

Lemma msound_loop_S : forall {Xs R} fuel (body : Xs -> M St (Xs + R)) x s mo (Q : R -> St -> Model -> list event -> Prop) X,
  msound (body x) s mo
    (fun r s' mo' tr => match r with
                        | inl x' => mreach (body x) s mo (inl x') s' mo' tr ->
                                    msound (mloop fuel body x') s' mo' (fun v s2 mo2 tr2 => Q v s2 mo2 (tr ++ tr2)) (fun tr2 => X (tr ++ tr2))
                        | inr v => Q v s' mo' tr
                        end) X ->
  msound (mloop (S fuel) body x) s mo Q X.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros Xs R fuel body x s mo Q X H. cbn [mloop].
  eapply (msound_bind _ _ _ _ _ X); [exact H| |auto].
  intros [x'|v] s1 mo1 tr1 Hq Hr.
  - exact (Hq Hr).
  - apply msound_ret. rewrite app_nil_r. exact Hq.
Qed.

(** ** Reach rules *)

Lemma mreach_ret : forall {A} (a : A) s mo, mreach (mret a) s mo a s mo [].
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros. cbn. auto. Qed.

Lemma mreach_get : forall s mo, mreach mget s mo s s mo [].
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros. cbn. auto. Qed.

Lemma mreach_upd : forall f s mo, mreach (mupd f) s mo tt (f s) mo [].
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros. cbn. auto. Qed.

Lemma mreach_bind : forall {A B} (m : M St A) (k : A -> M St B) s mo a s1 mo1 tr1 b s2 mo2 tr2,
  mreach m s mo a s1 mo1 tr1 -> mreach (k a) s1 mo1 b s2 mo2 tr2 ->
  mreach (mbind m k) s mo b s2 mo2 (tr1 ++ tr2).
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros A B m k s mo a s1 mo1 tr1 b s2 mo2 tr2 H1 H2. unfold mreach, mbind in *.
  apply tpath_ebind. right. exists tr1, (a, s1), mo1, tr2. auto.
Qed.

Lemma mreach_sys : forall {A} n (dec : resp -> option A) s mo rsp mo' evs a,
  step n mo rsp mo' evs -> dec rsp = Some a -> mreach (msys n dec) s mo a s mo' evs.
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros A n dec s mo rsp mo' evs a Hs Hd. unfold mreach, msys. apply tpath_enode. exists rsp. rewrite Hd. auto.
Qed.

Lemma mreach_stot : forall {A} (c : M St A) s mo (P : A -> St -> Model -> Prop),
  STOT step (fun R0 => texit (R:=R0) step nexit) (c s) mo P ->
  exists a s' mo', P a s' mo' /\ mreach c s mo a s' mo' [].
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros A c s mo P (S1 & _ & (r & mo' & Hp)). destruct (S1 _ _ _ Hp) as (_ & a & s' & -> & HP).
  exists a, s', mo'. auto.
Qed.

Lemma mreach_loop_S : forall {Xs R} fuel (body : Xs -> M St (Xs + R)) x s mo y s1 mo1 tr1 v s2 mo2 tr2,
  mreach (body x) s mo (inl y) s1 mo1 tr1 -> mreach (mloop fuel body y) s1 mo1 v s2 mo2 tr2 ->
  mreach (mloop (S fuel) body x) s mo v s2 mo2 (tr1 ++ tr2).
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros Xs R fuel body x s mo y s1 mo1 tr1 v s2 mo2 tr2 H1 H2. cbn [mloop].
  exact (mreach_bind _ _ _ _ _ _ _ _ _ _ _ _ H1 H2).
Qed.

Lemma mreach_loop_done : forall {Xs R} fuel (body : Xs -> M St (Xs + R)) x s mo v s1 mo1 tr1,
  mreach (body x) s mo (inr v) s1 mo1 tr1 -> mreach (mloop (S fuel) body x) s mo v s1 mo1 tr1.
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros Xs R fuel body x s mo v s1 mo1 tr1 H1. cbn [mloop]. rewrite <- (app_nil_r tr1).
  eapply mreach_bind; [exact H1|]. apply mreach_ret.
Qed.

(** ** Exit rules *)

Lemma mexit_bind_l : forall {A B} (m : M St A) (k : A -> M St B) s mo tr,
  mexit m s mo tr -> mexit (mbind m k) s mo tr.
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros A B m k s mo tr H. unfold mexit, mbind in *. apply
  texit_ebind. left. exact H. Qed.

Lemma mexit_bind_r : forall {A B} (m : M St A) (k : A -> M St B) s mo a s1 mo1 tr1 tr2,
  mreach m s mo a s1 mo1 tr1 -> mexit (k a) s1 mo1 tr2 -> mexit (mbind m k) s mo (tr1 ++ tr2).
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]).
  intros A B m k s mo a s1 mo1 tr1 tr2 H1 H2. unfold mexit, mreach, mbind in *.
  apply texit_ebind. right. exists tr1, (a, s1), mo1, tr2. auto.
Qed.

Lemma mexit_sys : forall {A} n (dec : resp -> option A) s mo code mo',
  nexit n mo code mo' -> mexit (msys n dec) s mo [ExitEv code (m_fs mo')].
Proof using St step. ltac2:(PinC.pin_clear [@St; @step]). intros A n dec s mo code mo' H. unfold mexit, msys. apply
  texit_enode. exists code, mo'. auto. Qed.

(** ** Safety along a reach path *)

Lemma tglob_bind_reach : forall {A B} (m : M St A) (k : A -> M St B) s mo a s1 mo1 tr1,
  tglob step Phi (mbind m k s) mo -> mreach m s mo a s1 mo1 tr1 -> tglob step Phi (k a s1) mo1.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros A B m k s mo a s1 mo1 tr1 G H. unfold mbind in G. exact (tglob_ebind_r step Phi _ _ _ _ _ _ G H).
Qed.

Lemma tglob_bind_first : forall {A B} (m : M St A) (k : A -> M St B) s mo,
  tglob step Phi (mbind m k s) mo -> tglob step Phi (m s) mo.
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]). intros A B m k s mo G. unfold mbind in G. exact
  (tglob_ebind_l step Phi _ _ _ G). Qed.

(** ** From exit traces to the trace set the statements read *)

Definition pclose (F : list event -> Prop) : TSet := fun tr => exists full, F full /\ is_prefix tr full.

(** The prefixes of the complete traces: [LibA/ITreeA.ptraces], word for word. *)
Definition ptr {R} (t : itree node R) (mo : Model) : TSet := pclose (ttrace step nexit t mo).

(** A whole program: a computation that never returns ([Empty_set]), run
    once.  Its traces are the prefixes of its exit traces, once no path
    reaches an unreachable leaf. *)
Theorem ptr_of_exits : forall (c : M St Empty_set) s mo (X : list event -> Prop),
  tglob step Phi (c s) mo ->
  msound c s mo (fun _ _ _ _ => False) X ->
  (forall tr, X tr -> mexit c s mo tr) ->
  t_eq (ptr (ebind (c s) (fun p => match fst p : Empty_set return itree node (exc unit) with end)) mo) (pclose X).
Proof using St step Phi. ltac2:(PinC.pin_clear [@St; @step; @Phi]).
  intros c s mo X G HS HC. destruct (HS G) as [S1 S2].
  intros tr. unfold ptr, pclose. split.
  - intros (full & Hf & Hp). exists full. split; [|exact Hp].
    apply ttrace_ebind in Hf. destruct Hf as [Hx|[(mo' & Hu)|(tr1 & [e s1] & mo1 & tr2 & _ & _ & _)]].
    + exact (S2 _ Hx).
    + destruct (S1 _ _ _ Hu) as (a & s' & E & _). discriminate.
    + destruct e.
  - intros (full & Hf & Hp). exists full. split; [|exact Hp].
    apply ttrace_ebind. left. exact (HC _ Hf).
Qed.

End Sem.

(** ** Prefix closures and the model's combinators *)

Lemma pclose_ext : forall F G, (forall tr, F tr <-> G tr) -> t_eq (pclose F) (pclose G).
Proof. intros F G H tr. unfold pclose. split; intros (full & Hf & Hp); exists full; split; auto; apply H; exact Hf. Qed.

Lemma is_prefix_refl' : forall (l : list event), is_prefix l l.
Proof. induction l as [|x l IH]; cbn; auto. Qed.

Lemma is_prefix_app_inv : forall (tr evs x : list event),
  is_prefix tr (evs ++ x) -> is_prefix tr evs \/ exists tr', tr = evs ++ tr' /\ is_prefix tr' x.
Proof.
  intros tr evs. revert tr. induction evs as [|e evs IH]; intros tr x H.
  - right. exists tr. auto.
  - destruct tr as [|t tr]; [left; exact I|]. cbn in H. destruct H as [-> H].
    destruct (IH _ _ H) as [H'|(tr' & -> & H')]; [left; cbn; auto| right; exists tr'; split; [reflexivity|exact H']].
Qed.

Lemma is_prefix_app_l' : forall (tr evs x : list event), is_prefix tr evs -> is_prefix tr (evs ++ x).
Proof.
  intros tr evs. revert tr. induction evs as [|e evs IH]; intros tr x H.
  - destruct tr; [exact I| destruct H].
  - destruct tr as [|t tr]; [exact I|]. cbn in H |- *. destruct H as [-> H]. split; [reflexivity|]. apply IH; exact H.
Qed.

Lemma is_prefix_app_r' : forall (evs tr x : list event), is_prefix tr x -> is_prefix (evs ++ tr) (evs ++ x).
Proof. induction evs as [|e evs IH]; intros tr x H; cbn; auto. Qed.

(** [t_emit evs] over a non-empty prefix closure. *)
Lemma pclose_emit : forall (evs : list event) F, (exists x, F x) ->
  t_eq (t_emit evs (pclose F)) (pclose (fun tr => exists x, F x /\ tr = evs ++ x)).
Proof.
  intros evs F [x0 Hx0] tr. unfold t_emit, pclose. split.
  - intros [Hp|(tr' & -> & (full & Hf & Hp))].
    + exists (evs ++ x0). split; [exists x0; auto|]. apply is_prefix_app_l'. exact Hp.
    + exists (evs ++ full). split; [exists full; auto|]. apply is_prefix_app_r'. exact Hp.
  - intros (full & (x & Hx & ->) & Hp). apply is_prefix_app_inv in Hp.
    destruct Hp as [Hp|(tr' & -> & Hp)]; [left; exact Hp| right; exists tr'; split; [reflexivity|]; exists x; auto].
Qed.

Lemma pclose_alt2 : forall F G, t_eq (t_alt2 (pclose F) (pclose G)) (pclose (fun tr => F tr \/ G tr)).
Proof.
  intros F G tr. unfold t_alt2, pclose. split.
  - intros [(full & Hf & Hp)|(full & Hf & Hp)]; exists full; auto.
  - intros (full & [Hf|Hf] & Hp); [left|right]; exists full; auto.
Qed.

Lemma pclose_exit : forall code fs, t_eq (t_exit code fs) (pclose (fun tr => tr = [ExitEv code fs])).
Proof.
  intros code fs tr. unfold t_exit, t_emit, t_nil, pclose. split.
  - intros [Hp|(tr' & -> & ->)].
    + exists [ExitEv code fs]. auto.
    + exists [ExitEv code fs]. rewrite app_nil_r. split; [reflexivity| apply is_prefix_refl'].
  - intros (full & -> & Hp). left. exact Hp.
Qed.

Lemma t_emit_cong : forall evs T T', t_eq T T' -> t_eq (t_emit evs T) (t_emit evs T').
Proof.
  intros evs T T' H tr. unfold t_emit. split; intros [Hp|(tr' & -> & Ht)]; auto; right; exists tr'; split; auto; apply H; exact Ht.
Qed.

Lemma t_alt2_cong : forall A A' B B', t_eq A A' -> t_eq B B' -> t_eq (t_alt2 A B) (t_alt2 A' B').
Proof. intros A A' B B' HA HB tr. unfold t_alt2. rewrite (HA tr), (HB tr). reflexivity. Qed.
End PASem.

Module PALaws.
(** * PALaws: the allocator laws and the one-sided ASan statement

    WHAT IT IS.  The interface of the ASan-allocator lemma.  An allocator
    [A : ProgA.AAlloc] with a step relation [step2] and node safety [Phi2]
    meets [AllocLaws] when, from a state where its invariant [AI] holds:
    - a request of [n] bytes, with at most one block live and the cost
      bound met, is silent and total and gives a block ([al_malloc]);
    - a free of a live block is silent and total ([al_free]);
    - the driver's nodes step as [Nodes.nstep] does ([al_io]) and keep
      [AI] ([al_AI_io]);
    - [AI] and the cost ignore the stdout state ([al_AI_so], [al_cost_so]).
    [progA_model_stmt]: over any such allocator, from a start state
    ([AStart]), the traces of [ProgA.progA_tree] are the one model's at
    the oracle [o_forced] ([OModel.model]).

    [PAAsan.asan_laws] proves the laws for the ASan allocator and [PAMusl.KM]
    for the musl allocator.

    WHY THESE LAWS ARE ENOUGH.
    - A driver node changes the model only in its descriptors, so [al_io] and
      [al_AI_io] are the only laws about the driver's nodes.
    - The driver has at most one block live when it allocates, so [al_malloc]
      asks [(length Y <= 1)%nat].
    - The driver never annotates and no trace here reads an address, so no law
      is about either.
    [AStart] asks [fds_ok] of the start state's descriptors: 0, 1 and 2 are
    taken, and the one that an open takes is free.

    No axiom, no parameter, no unfinished proof. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String Stdlib.Strings.Ascii.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.Fs
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  ProgramModel.Harness ProgramModel.Adapter Driver ProgA.
Import PATot OTraces OModel PASem.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** Driver nodes, sizes, descriptors *)

(** The nodes [progA_tree] runs outside the allocator. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition drv_node (n : node) : Prop :=
  match n with
  | NWritev _ _ | NOpen _ | NRead _ _ _ | NClose _ | NIoctl _ _ | NExit _ => True
  | _ => False
  end.

(** The largest request the laws must serve. *)
Definition REQMAX : Z := 2^29 - 2^16.

(** The cost of the read loop's requests after [k] regrowths, at [QOV] a
    request; [CKq QOV 10] is the most it reaches. *)
Definition CKq (QOV : Z) (k : nat) : Z := 65536 * (2 ^ (Z.of_nat k + 1) - 1) + QOV * (Z.of_nat k + 1).

(** Descriptors 0, 1 and 2 are taken, so an open gives one from 3 up. *)
Definition fds012 (fds : list (word * FdEntry)) : Prop :=
  forall z, 0 <= z <= 2 -> fd_lookup fds (Z_to_bv 64 z) <> None.

(** And the descriptor an open takes is free, so an open can succeed
    (true of [PAAsanStart.asan_init_fds]: [fds_ok_init]). *)
Definition fds_ok (fds : list (word * FdEntry)) : Prop :=
  fds012 fds /\ fd_lookup fds (alloc_fd fds) = None.

(** The same as [Prog.argv_Z]; the statements over any allocator use this name. *)
Definition pa_argv (argv : list (list byte)) : list (list Z) := map (map bv_unsigned) argv.

(** ** The laws *)

Section Laws.
Variable A : AAlloc.
Variable step2 : node -> Model -> resp -> Model -> list event -> Prop.
Variable Phi2 : node -> Model -> Prop.
Local Notation STOT2 := (STOT (St:=ASt A) step2 (fun R0 => texit (R:=R0) step2 nexit)).

Record AllocLaws : Type := mkAllocLaws {
  al_io : forall n mo r mo' e, drv_node n -> (step2 n mo r mo' e <-> nstep n mo r mo' e);
  al_get_set : forall v s, a_so A (a_set_so A v s) = v;
  al_set_set : forall v w s, a_set_so A v (a_set_so A w s) = a_set_so A v s;
  al_set_get : forall s, a_set_so A (a_so A s) s = s;
  AI : list (aptr A * Z) -> ASt A -> Model -> Prop;
  al_AI_perm : forall Y Y' s mo, Permutation Y Y' -> AI Y s mo -> AI Y' s mo;
  al_AI_so : forall Y s mo v, AI Y s mo -> AI Y (a_set_so A v s) mo;
  al_AI_io : forall Y s n mo r mo' e, drv_node n -> AI Y s mo -> nstep n mo r mo' e -> AI Y s mo';
  al_QOV : Z;
  al_CMAX : Z;
  al_QOV0 : 0 <= al_QOV;
  al_room : CKq al_QOV 10 + OModel.MAX_INPUT + al_QOV <= al_CMAX;
  al_cost : ASt A -> Z;
  al_cost_so : forall v s, al_cost (a_set_so A v s) = al_cost s;
  al_malloc : forall Y n s mo, AI Y s mo -> (length Y <= 1)%nat -> 0 <= n <= REQMAX ->
      al_cost s + n + al_QOV <= al_CMAX ->
      tglob step2 Phi2 (amalloc A n s) mo ->
      STOT2 (amalloc A n s) mo
        (fun r s' mo' => exists q, r = Some q /\ AI ((q, n) :: Y) s' mo'
                         /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ al_cost s' <= al_cost s + n + al_QOV);
  al_free : forall Y q n s mo, AI ((q, n) :: Y) s mo -> al_cost s <= al_CMAX ->
      tglob step2 Phi2 (afree A q s) mo ->
      STOT2 (afree A q s) mo
        (fun _ s' mo' => AI Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
                         /\ al_cost s' <= al_cost s)
}.

(** The start state: the invariant without a live block, an empty stdout buffer, descriptors that let an open succeed,
    the input's files, no cost, and a safe driver tree. *)
Definition AStart (K : AllocLaws) (rs : Z) (inp : ProcInput) (s0 : ASt A) (mo0 : Model) : Prop :=
  AI K [] s0 mo0 /\ a_so A s0 = stdout_init /\ fds_ok (m_fds mo0) /\ m_fs mo0 = in_fs inp
  /\ al_cost K s0 <= 0
  /\ tglob step2 Phi2 (progA_tree A s0 rs (pa_argv (in_argv inp))) mo0.

(** ** The allocator calls as [PASem] rules *)

Variable K : AllocLaws.

Lemma msound_malloc : forall Y n s mo (Q : option (aptr A) -> ASt A -> Model -> list event -> Prop) X,
  AI K Y s mo -> (length Y <= 1)%nat -> 0 <= n <= REQMAX -> al_cost K s + n + al_QOV K <= al_CMAX K ->
  (forall q s' mo', AI K ((q, n) :: Y) s' mo' -> a_so A s' = a_so A s -> m_fds mo' = m_fds mo ->
     m_fs mo' = m_fs mo -> al_cost K s' <= al_cost K s + n + al_QOV K ->
     mreach step2 (amalloc A n) s mo (Some q) s' mo' [] -> Q (Some q) s' mo' []) ->
  msound step2 Phi2 (amalloc A n) s mo Q X.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y n s mo Q X HA HY Hn Hc HQ.
  eapply msound_stot with
    (P := fun r s' mo' => exists q, r = Some q /\ AI K ((q, n) :: Y) s' mo'
            /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
            /\ al_cost K s' <= al_cost K s + n + al_QOV K).
  - intros G. exact (al_malloc K Y n s mo HA HY Hn Hc G).
  - intros r s' mo' (q & -> & H1 & H2 & H3 & H4 & H5) R. apply HQ; assumption.
Qed.

Lemma mreach_malloc : forall Y n s mo,
  AI K Y s mo -> (length Y <= 1)%nat -> 0 <= n <= REQMAX -> al_cost K s + n + al_QOV K <= al_CMAX K ->
  tglob step2 Phi2 (amalloc A n s) mo ->
  exists q s' mo', mreach step2 (amalloc A n) s mo (Some q) s' mo' []
    /\ AI K ((q, n) :: Y) s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
    /\ al_cost K s' <= al_cost K s + n + al_QOV K.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y n s mo HA HY Hn Hc G.
  destruct (mreach_stot step2 _ _ _ _ (al_malloc K Y n s mo HA HY Hn Hc G)) as (r & s' & mo' & (q & -> & H) & R).
  exists q, s', mo'. auto.
Qed.

Lemma msound_free : forall Y q n s mo (Q : unit -> ASt A -> Model -> list event -> Prop) X,
  AI K ((q, n) :: Y) s mo -> al_cost K s <= al_CMAX K ->
  (forall s' mo', AI K Y s' mo' -> a_so A s' = a_so A s -> m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
     al_cost K s' <= al_cost K s -> mreach step2 (afree A q) s mo tt s' mo' [] -> Q tt s' mo' []) ->
  msound step2 Phi2 (afree A q) s mo Q X.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y q n s mo Q X HA Hc HQ.
  eapply msound_stot with
    (P := fun _ s' mo' => AI K Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
            /\ al_cost K s' <= al_cost K s).
  - intros G. exact (al_free K Y q n s mo HA Hc G).
  - intros [] s' mo' (H1 & H2 & H3 & H4 & H5) R. apply HQ; assumption.
Qed.

Lemma mreach_free : forall Y q n s mo,
  AI K ((q, n) :: Y) s mo -> al_cost K s <= al_CMAX K ->
  tglob step2 Phi2 (afree A q s) mo ->
  exists s' mo', mreach step2 (afree A q) s mo tt s' mo' []
    /\ AI K Y s' mo' /\ a_so A s' = a_so A s /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo
    /\ al_cost K s' <= al_cost K s.
Proof using A step2 Phi2 K. ltac2:(PinC.pin_clear [@A; @step2; @Phi2; @K]).
  intros Y q n s mo HA Hc G.
  destruct (mreach_stot step2 _ _ _ _ (al_free K Y q n s mo HA Hc G)) as ([] & s' & mo' & H & R).
  exists s', mo'. auto.
Qed.

End Laws.

Arguments AI {A step2 Phi2} _ _ _ _.
Arguments al_QOV {A step2 Phi2} _.
Arguments al_CMAX {A step2 Phi2} _.
Arguments al_cost {A step2 Phi2} _ _.

(** ** The statement *)

(** Over any allocator that meets the laws, from any start state, the
    driver's traces are the one model's at [o_forced].  [PASem.ptr] is
    [LibA/ITreeA.ptraces] and [pa_argv] is [Prog.argv_Z]. *)
Definition progA_model_stmt : Prop :=
  forall A step2 Phi2 (K : AllocLaws A step2 Phi2) rs inp s0 mo0,
    valid_argv (in_argv inp) ->
    AStart A step2 Phi2 K rs inp s0 mo0 ->
    t_eq (ptr step2 (progA_tree A s0 rs (pa_argv (in_argv inp))) mo0)
         (model o_forced (in_argv inp) (in_fs inp)).

(** And no path of the driver returns: every run ends in an exit.  [ck/ARouteW]
    and [ck/ARouteWB] read it. *)
Definition progA_nopath_stmt : Prop :=
  forall A step2 Phi2 (K : AllocLaws A step2 Phi2) rs inp s0 mo0,
    valid_argv (in_argv inp) ->
    AStart A step2 Phi2 K rs inp s0 mo0 ->
    forall tr r mo', ~ tpath step2 (progA_tree A s0 rs (pa_argv (in_argv inp))) mo0 tr r mo'.

(** ** The driver's messages are the model's *)

Lemma to_bytes_app : forall a b, to_bytes (a ++ b) = to_bytes a ++ to_bytes b.
Proof. intros a b. unfold to_bytes. apply map_app. Qed.

Lemma to_bytes_str : forall s, to_bytes (str s) = s2b s.
Proof.
  induction s as [|a s IH]; [reflexivity|].
  cbn [str list_ascii_of_string map s2b]. unfold to_bytes in *. cbn [map]. f_equal; [|exact IH].
  f_equal. unfold nat_of_ascii. rewrite N_nat_Z. reflexivity.
Qed.

Lemma to_bytes_u8 : forall (p : list byte), to_bytes (map bv_unsigned p) = p.
Proof.
  intros p. unfold to_bytes. rewrite map_map.
  rewrite (map_ext _ (fun b => b)) by (intros b; apply Z_to_bv_bv_unsigned). apply map_id.
Qed.

(** The bytes a diagnostic writes to standard error. *)
Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => concat (pieces_usage a)
  | DCannotOpen p => concat (pieces_cannot_open p)
  | DReadError p => concat (pieces_read_error p)
  | DOom => concat pieces_oom
  | DTooBig => concat pieces_too_big
  | DShortHdr => concat pieces_short_hdr
  | DCfgOverrun => concat pieces_cfg_overrun
  end.

Ltac msg_tac :=
  cbn [diag_bytes pieces_usage pieces_cannot_open pieces_read_error concat];
  rewrite ?app_nil_l, ?app_nil_r, ?to_bytes_app, ?to_bytes_str, ?to_bytes_u8; reflexivity.

Lemma diag_usage : forall a, to_bytes (diag_bytes (DUsage (map bv_unsigned a))) = msg_usage a.
Proof. intros a. unfold msg_usage. msg_tac. Qed.
Lemma diag_cannot_open : forall p, to_bytes (diag_bytes (DCannotOpen (map bv_unsigned p))) = msg_cannot_open p.
Proof. intros p. unfold msg_cannot_open. msg_tac. Qed.
Lemma diag_read_error : forall p, to_bytes (diag_bytes (DReadError (map bv_unsigned p))) = msg_read_error p.
Proof. intros p. unfold msg_read_error. msg_tac. Qed.
Lemma diag_oom : to_bytes (diag_bytes DOom) = msg_oom.
Proof. vm_compute. reflexivity. Qed.
Lemma diag_too_big : to_bytes (diag_bytes DTooBig) = msg_refused.
Proof. vm_compute. reflexivity. Qed.
Lemma diag_short : to_bytes (diag_bytes DShortHdr) = msg_short.
Proof. vm_compute. reflexivity. Qed.
Lemma diag_overrun : to_bytes (diag_bytes DCfgOverrun) = msg_overrun.
Proof. vm_compute. reflexivity. Qed.
End PALaws.
