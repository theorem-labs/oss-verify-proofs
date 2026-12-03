(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
Import ListNotations.
Local Open Scope Z_scope.

(** gz_skip's (and gzgets') step over [k] bytes of out. *)
Definition sk_upd {ptr DS IS : Type} (g : gzst ptr DS IS) (k : Z) : gzst ptr DS IS :=
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)).

Section SkipModel.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA bsegs node nstep obsF).

Lemma sk_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q c,
  implMA x s (fun a s' c' => implMA (f a) s' Q c') c -> implMA (gbind gops x f) s Q c.
Proof. intros A B x f s Q c H. rewrite gbind_mbind. exact (implMA_bindK nstep Hnobs x f s Q c H). Qed.

Lemma sk_gret : forall {A} (a : A) s Q c, Q a s c -> implMA (gret gops a) s Q c.
Proof. intros A a s Q c H. rewrite gret_mret. exact (implMA_retF nstep a s Q c H). Qed.

Lemma sk_gunr : forall {A} s (Q : A -> St -> config -> Prop) c, implMA (gunr gops (A:=A)) s Q c.
Proof. intros A s Q c. rewrite gunr_munr. exact (implMA_unr bsegs node nstep obsF s Q c). Qed.

(* zlib 1.4 (Gz/GzRead.v's gz_skip_loop): gz_skip(state) skips state->skip (no len argument);
   each turn either applies x.have (gz_skip_have), or at the end of input inside a gzip member with no error yet
   raises "unexpected end of file" (Z_BUF_ERROR) and ends with skip = 0, past = 1, or fetches; it stops on a failed
   fetch that left no output, else loops while skip <> 0.  The 1.3.1 kit's skA_zero (len = 0) has no 1.4 analogue:
   the loop's exit is the skip test after each turn, folded into skA_have / skA_fetch. *)

Lemma skA_have : forall n (g : G) s Q c, x_have (g_x g) <> 0 ->
  (g_skip (gz_skip_have g) = 0 -> Q (gz_skip_have g, 0) s c) ->
  (g_skip (gz_skip_have g) <> 0 -> implMA (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q c) ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh H0 H1. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply sk_gbind. apply sk_gret. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0) eqn:E.
  - apply sk_gret. apply H0. apply Z.eqb_eq. exact E.
  - apply H1. apply Z.eqb_neq. exact E.
Qed.

Lemma skA_eof : forall n (g : G) s Q c, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implMA (if (g_how g =? GZIP) && (g_err g =? Z_OK)
          then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof) else gret gops g) s
    (fun g' s' c' => Q (set_past 1 (set_skip14 0 g'), 0) s' c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb].
  apply sk_gbind. apply sk_gbind. eapply implMA_mono; [exact H|]. intros g' s' c' H'. cbv beta.
  apply sk_gret. cbv beta iota. apply sk_gret. exact H'.
Qed.

(** No bytes in out and not at the end (eof clear, or input pending): gz_fetch, then -1 when it failed with no
    output, else the skip test. *)
Lemma skA_fetch : forall n (g : G) s Q c, x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  implMA (gz_fetch gops gfuel g) s
    (fun r s' c' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then Q (fst r, -1) s' c'
                    else if g_skip (fst r) =? 0 then Q (fst r, 0) s' c'
                    else implMA (gz_skip_loop gops gfuel n (fst r)) s' Q c') c ->
  implMA (gz_skip_loop gops gfuel (S n) g) s Q c.
Proof.
  intros n g s Q c Hh He H. cbn [gz_skip_loop].
  rewrite Hh. replace (negb (0 =? 0)) with false by reflexivity.
  replace (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)) with false
    by (destruct He as [E|E]; [rewrite E; reflexivity| rewrite (proj2 (Z.eqb_neq _ _) E), andb_false_r; reflexivity]).
  cbv iota.
  apply sk_gbind. apply sk_gbind. eapply implMA_mono; [exact H|]. intros [ga ra] s' c' H'. cbn [fst snd] in H'.
  cbv beta iota.
  destruct ((ra =? -1) && (x_have (g_x ga) =? 0)).
  - apply sk_gret. cbv beta iota. apply sk_gret. exact H'.
  - apply sk_gret. cbv beta iota. destruct (g_skip ga =? 0); [apply sk_gret; exact H'| exact H'].
Qed.

Lemma skA_pending0 : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c, g_skip g = 0 -> Q (g, 0) s c ->
  implMA (gz_skip_pending gops gfuel g) s Q c.
Proof.
  intros g s Q c Es H. unfold gz_skip_pending. rewrite Es. cbn [negb Z.eqb]. apply sk_gret. exact H.
Qed.

Lemma skA_pending : forall (g : G) s (Q : G * Z -> St -> config -> Prop) c, g_skip g <> 0 ->
  implMA (gz_skip_loop gops gfuel gfuel g) s Q c ->
  implMA (gz_skip_pending gops gfuel g) s Q c.
Proof.
  intros g s Q c Es H. unfold gz_skip_pending, gz_skip. rewrite (proj2 (Z.eqb_neq _ _) Es). cbn [negb]. exact H.
Qed.

End SkipModel.

(* ------------------------------------------------------------------------- *)
(* The handle after a step, a cleared skip, past = 1 (zlib 1.4)              *)
(* ------------------------------------------------------------------------- *)

(** 1.4's gzst carries [junk] and [again]; the ghost seek follows skip ([set_skip14]). *)
Ltac sk_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [sk_upd set_pos set_have set_xnext set_x set_seek set_skip set_past g_self g_x g_mode g_fd g_path g_size g_want
       g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err
       g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

(** gz_skip_have's count: as much of the pending skip as [x.have] holds. *)
Definition sk_k {ptr DS IS : Type} (g : gzst ptr DS IS) : Z :=
  if x_have (g_x g) >? g_skip g then g_skip g else x_have (g_x g).

Section SkipHandle.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable rd_eof : St -> Z -> Prop.

(** gz_skip_have is [sk_upd] over [sk_k] bytes, then the rest of the skip. *)
Lemma sk_have_eq : forall g : G, gz_skip_have g = set_skip14 (g_skip g - sk_k g) (sk_upd g (sk_k g)).
Proof. intros g. reflexivity. Qed.

Lemma sk_k_range : forall g : G, x_have (g_x g) <> 0 -> g_skip g <> 0 -> 0 <= x_have (g_x g) -> 0 <= g_skip g ->
  0 < sk_k g <= x_have (g_x g) /\ sk_k g <= g_skip g.
Proof. intros g H1 H2 H3 H4. unfold sk_k. destruct (Z.gtb_spec (x_have (g_x g)) (g_skip g)); lia. Qed.

Lemma sk_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (sk_upd g k).
Proof.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  unfold gz_ok, out_live in *. sk_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  specialize (Hhv ltac:(lia)).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma sk_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (sk_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  clear H. sk_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 H16))))))))))))))). intros _. lia.
Qed.

Lemma sk_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (sk_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. sk_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 F9)))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

(** A skip store keeps the ghost law. *)
Lemma sk_skip14_ok : forall (g : G) v, gz_ok g -> 0 <= v < 2 ^ 63 -> gz_ok (set_skip14 v g).
Proof.
  intros g v H Hv. unfold gz_ok, out_live, in_int, set_skip14 in *. sk_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj Hv (conj eq_refl (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
Qed.

Lemma sk_skip14_er : forall (g : G) v, gz_er (Some g) -> gz_er (Some (set_skip14 v g)).
Proof. intros g v H g1 E Hm. injection E as <-. unfold set_skip14 in *. sk_rec g. exact (H _ eq_refl Hm). Qed.

Lemma sk_skip14_fields : forall (g : G) v inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_skip14 v g) inp outp nxt start v ni no how eof past rst ao.
Proof.
  intros g v inp outp nxt start skip ni no how eof past rst ao H.
  unfold gz_fields, out_live, comp_live, set_skip14 in *. sk_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  exact (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj eq_refl (conj F7 (conj F8 F9)))))))).
Qed.

(** gz_skip_have's handle: gz_ok, gz_er and gz_fields, and the position it leaves. *)
Lemma sk_have_ok : forall g : G, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  x_have (g_x g) <> 0 -> g_skip g <> 0 -> x_pos (g_x g) + sk_k g <= POS_MAX -> gz_ok (gz_skip_have g).
Proof.
  intros g H Her Hm Hh Hs Hp. pose proof H as (Hh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hs0 & _).
  destruct (sk_k_range g Hh Hs ltac:(lia) ltac:(lia)) as [Hk1 Hk2].
  rewrite sk_have_eq. apply sk_skip14_ok; [| cbn [sk_upd set_pos set_xnext set_have set_x g_skip]; lia].
  exact (sk_upd_ok g (sk_k g) H Her Hm Hk1 Hp).
Qed.

Lemma sk_have_er : forall g : G, gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) <> 0 -> g_skip g <> 0 ->
  0 <= x_have (g_x g) -> 0 <= g_skip g -> gz_er (Some (gz_skip_have g)).
Proof.
  intros g H Hm Hh Hs Hh0 Hs0. destruct (sk_k_range g Hh Hs Hh0 Hs0) as [Hk1 _].
  rewrite sk_have_eq. apply sk_skip14_er. exact (sk_upd_er g (sk_k g) H Hm Hk1).
Qed.

Lemma sk_have_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  x_have (g_x g) <> 0 -> g_skip g <> 0 -> 0 <= x_have (g_x g) -> 0 <= g_skip g ->
  gz_fields addr (gz_skip_have g) inp outp (nxt + sk_k g) start (g_skip g - sk_k g) ni no how eof past rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm Hh Hs Hh0 Hs0.
  destruct (sk_k_range g Hh Hs Hh0 Hs0) as [Hk1 _].
  rewrite sk_have_eq. apply (sk_skip14_fields (sk_upd g (sk_k g)) _ inp outp (nxt + sk_k g) start skip).
  exact (sk_upd_fields g (sk_k g) inp outp nxt start skip ni no how eof past rst ao H Hm Hk1).
Qed.

(** gz_skip_have moves the position by what it skips, so [gz_used] (position plus the pending skip) stays. *)
Lemma sk_have_used : forall g : G, gz_ok g -> x_have (g_x g) <> 0 -> g_skip g <> 0 ->
  gz_used (gz_skip_have g) = gz_used g.
Proof.
  intros g H Hh Hs.
  pose proof H as (Hh0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hs0 & Hsk & _).
  destruct (sk_k_range g Hh Hs ltac:(lia) ltac:(lia)) as [Hk1 Hk2].
  rewrite sk_have_eq. unfold gz_used, set_skip14.
  cbn [sk_upd set_pos set_xnext set_have set_x set_seek set_skip g_x g_seek g_skip x_pos x_have x_next].
  rewrite Hsk, (proj2 (Z.eqb_neq (g_skip g) 0) Hs). cbn [Z.eqb].
  destruct (Z.eqb_spec (g_skip g - sk_k g) 0) as [E|E]; cbn [Z.eqb]; lia.
Qed.

Lemma sk_past_ok : forall g : G, gz_ok g -> gz_ok (set_past 1 g).
Proof.
  intros g H. unfold gz_ok, out_live, in_int in *. sk_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); lia.
Qed.

Lemma sk_past_er : forall g : G, gz_er (Some g) -> gz_er (Some (set_past 1 g)).
Proof. intros g H g1 E Hm. injection E as <-. sk_rec g. exact (H _ eq_refl Hm). Qed.

Lemma sk_past_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_past 1 g) inp outp nxt start skip ni no how eof 1 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. sk_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj _ (conj F6 (conj F7 (conj F8 F9)))))))).
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
  - intros Hm'. exfalso. exact (Hm' Hm).
Qed.

Lemma sk_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma sk_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

Lemma sk_used_seek : forall g : G, g_seek g <> 0 -> gz_used g = x_pos (g_x g) + g_skip g.
Proof. intros g H. unfold gz_used. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

(** 1.4's entry check: [not_reading] is the mode test or [read_blocked] (a serious error, no stall, nothing in out). *)
Lemma sk_not_reading : forall g : G, not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H H2].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H0 H1].
    apply Z.eqb_neq in H0, H1. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H0, H1. lia.
Qed.

Lemma sk_reading : forall g : G, not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ g_again g <> 0 \/ x_have (g_x g) <> 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1|].
  apply andb_false_iff in H2. destruct H2 as [H2|H2]; [apply andb_false_iff in H2; destruct H2 as [H2|H2]|].
  - apply negb_false_iff in H2. apply orb_true_iff in H2.
    destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; unfold Z_OK, Z_BUF_ERROR in H2; lia.
  - apply Z.eqb_neq in H2. lia.
  - apply Z.eqb_neq in H2. lia.
Qed.

(** Under [gz_er] (no stall on a read handle), the check reads: a reading handle has a usable error or bytes in out. *)
Lemma sk_reading_er : forall g : G, gz_er (Some g) -> not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ x_have (g_x g) <> 0).
Proof.
  intros g Her H. destruct (sk_reading g H) as [Hm Hr]. split; [exact Hm|].
  destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  lia.
Qed.

End SkipHandle.
