(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Stdio.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.plain_halts_any_exit.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Target Driver. From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import LB_Logic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
Definition szsum {ptr : Type} (X : list (ptr * Z)) : Z := fold_right (fun xb a => snd xb + a) 0 X.
Definition nonnegX {ptr : Type} (X : list (ptr * Z)) : Prop := Forall (fun xb => 0 <= snd xb) X.

Lemma szsum_app {ptr : Type} (X Y : list (ptr * Z)) : szsum (X ++ Y) = szsum X + szsum Y.
Proof. unfold szsum. induction X as [|x X IH]; cbn [fold_right app]; [reflexivity|]. rewrite IH. ring. Qed.
Lemma nonnegX_app {ptr : Type} (X Y : list (ptr * Z)) : nonnegX X -> nonnegX Y -> nonnegX (X ++ Y).
Proof. intros; unfold nonnegX in *; apply Forall_app; auto. Qed.
Lemma szsum_nonneg {ptr : Type} (X : list (ptr * Z)) : nonnegX X -> 0 <= szsum X.
Proof. unfold szsum. induction 1 as [|x X Hx HX IH]; cbn [fold_right]; lia. Qed.

(* [comment removed for export] *)
Definition SUMMAX : Z := 2 * (MAX_INPUT + 1) + 14 * (2 * ZH_MAX).

Section TargetL.
Context {St ptr : Type}.
Variable B : Z.
Variable za : zapi.
Hypothesis ZOK : zapi_ok za.
Variable raw_malloc : Z -> Monad.M St (option ptr).
Variable raw_free : ptr -> Monad.M St unit.
Variable get_so : St -> stdout_st.
Variable set_so : stdout_st -> St -> St.
Variable own : list (ptr * Z) -> assn St.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.

Hypothesis Hdm : forall X n, 0 <= n ->
  mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
         (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end).
Hypothesis Hdf : forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.
Hypothesis Herr : forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X).
Hypothesis Hfw : forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X).
Hypothesis Hout : forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X).
(* [comment removed for export] *)
Hypothesis OK_tgt : forall X n, (length X <= 15)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n.

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].

(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lownL (c : nat) (w : Z) (X : list (ptr * Z)) : assn St :=
  fun s mo => exists Y, own (Y ++ X) s mo /\ (length Y <= c)%nat /\ szsum Y <= w /\ nonnegX Y.

(* [comment removed for export] *)
Definition fits (c : nat) (w : Z) (X : list (ptr * Z)) : Prop :=
  (length X + c <= 15)%nat /\ nonnegX X /\ szsum X + w <= SUMMAX.

Definition optz (r : option ptr) (n : Z) : list (ptr * Z) := match r with Some p => [(p, n)] | None => [] end.

Lemma lownL_weaken : forall c w c' w' X s mo, (c <= c')%nat -> w <= w' -> lownL c w X s mo -> lownL c' w' X s mo.
Proof. intros c w c' w' X s mo Hc Hw (Y & H & H1 & H2 & H3). exists Y. repeat split; [exact H| lia| lia| exact H3]. Qed.

Lemma lownL_perm : forall c w X X' s mo, Permutation X X' -> lownL c w X s mo -> lownL c w X' s mo.
Proof. intros c w X X' s mo HP (Y & H & R). exists Y. split; [|exact R]. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

(* [comment removed for export] *)
Lemma lownL_leak : forall c w p n X s mo, 0 <= n -> lownL c w ((p, n) :: X) s mo -> lownL (S c) (w + n) X s mo.
Proof.
  intros c w p n X s mo Hn (Y & H & H1 & H2 & H3). exists (Y ++ [(p, n)]). rewrite <- app_assoc. cbn [app].
  split; [exact H|]. split; [rewrite length_app; cbn [length]; lia|]. split; [rewrite szsum_app; cbn [szsum fold_right snd]; lia|].
  apply nonnegX_app; [exact H3| constructor; [exact Hn| constructor]].
Qed.

Lemma lownL_frame {A} (m : Monad.M St A) : (forall X, mspecL B (own X) m (fun _ => own X)) ->
  forall c w X, mspecL B (lownL c w X) m (fun _ => lownL c w X).
Proof.
  intros H c w X. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_post; [apply H|]. intros a s mo Ho. exists Y. split; [exact Ho| exact R].
Qed.

Lemma malloc_L : forall c w X n, fits c w X -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w X) (lib_malloc ops n) (fun r => lownL c w (optz r n ++ X)).
Proof.
  intros c w X n (F1 & F2 & F3) Hn. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros (R1 & R2 & R3).
  eapply mspecL_conseq; [apply (Hdm (Y ++ X) n); lia| |].
  - intros s mo H. split; [exact H|]. apply OK_tgt; [rewrite length_app; lia| apply nonnegX_app; assumption| rewrite szsum_app; lia| exact Hn].
  - intros [p|] s mo H; cbn [optz app].
    + exists Y. split; [|auto]. eapply Hperm; [|exact (proj1 H)]. apply Permutation_middle.
    + exists Y. auto.
Qed.

Lemma free_L : forall c w X p n, mspecL B (lownL c w ((p, n) :: X)) (lib_free ops (Some p)) (fun _ => lownL c w X).
Proof.
  intros c w X p n. red_ops. unfold lownL. apply mspecL_exI. intros Y. apply mspecL_pure. intros R.
  eapply mspecL_conseq; [apply (Hdf (Y ++ X) p n)| |].
  - intros s mo H. eapply Hperm; [|exact H]. apply Permutation_sym, Permutation_middle.
  - intros a s mo H. exists Y. auto.
Qed.

(* [comment removed for export] *)
Lemma free_opt_L : forall c w X r n, mspecL B (lownL c w (optz r n ++ X)) (lib_free ops r) (fun _ => lownL c w X).
Proof. intros c w X [p|] n; cbn [optz app]; [apply free_L|]. red_ops. apply mspecL_ret. auto. Qed.

Lemma mspecL_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL B P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecL_ret. exact H. Qed.
Lemma mspecL_bind_ops {A C} (m : Monad.M St A) (f : A -> Monad.M St C) P Q1 Q :
  mspecL B P m Q1 -> (forall a, mspecL B (Q1 a) (f a) Q) -> mspecL B P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecL_bind; eauto. Qed.

Lemma err_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr ops bs) (fun _ => lownL c w X).
Proof. intros. red_ops. apply (lownL_frame _ (fun X' => Herr X' [bs])). Qed.
Lemma fw_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr_fw ops bs) (fun _ => lownL c w X).
Proof. intros. red_ops. apply (lownL_frame _ (fun X' => Hfw X' bs)). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma zsizesL : 0 < z_dstate za <= ZH_MAX /\ 0 < z_dwin za <= ZH_MAX /\ 0 < z_dprev za <= ZH_MAX /\ 0 < z_dhead za <= ZH_MAX
                /\ 0 < z_dpend za <= ZH_MAX /\ 0 < z_isize za <= ZH_MAX /\ 0 < z_wsize za <= ZH_MAX.
Proof.
  pose proof (zo_sizes za ZOK) as H.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  repeat split; lia.
Qed.

(* [comment removed for export] *)
Ltac fits_tac FX :=
  let F1 := fresh "F1" in let F2 := fresh "F2" in let F3 := fresh "F3" in
  destruct FX as (F1 & F2 & F3); unfold fits, optz; cbn [app length szsum fold_right snd] in *; fold (@szsum ptr) in *;
  split; [lia|]; split; [repeat (apply Forall_cons; [cbn [snd]; lia|]); exact F2| unfold SUMMAX, MAX_INPUT, ZH_MAX in *; lia].

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Call.
Variable X : list (ptr * Z).
Variables (c : nat) (w : Z).
(* [comment removed for export] *)
Hypothesis FX : (length X + c <= 8)%nat /\ nonnegX X /\ szsum X + w + 4 * (2 * ZH_MAX) <= SUMMAX.

Lemma fitsX : forall L, (length L <= 7)%nat -> nonnegX L -> szsum L <= 4 * (2 * ZH_MAX) -> fits c w (L ++ X).
Proof.
  intros L H1 H2 H3. destruct FX as (F1 & F2 & F3). unfold fits. rewrite length_app, szsum_app.
  split; [lia|]. split; [apply nonnegX_app; assumption| lia].
Qed.

Definition blk5z (b : ptr * ptr * ptr * ptr * ptr) : list (ptr * Z) :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, z_dpend za); (hp, z_dhead za); (pp, z_dprev za); (wp, z_dwin za); (sp, z_dstate za)].

Lemma step_E : forall (r : option ptr) n (E : list (ptr * Z)) (k : nat) W, 0 <= n -> (length E <= k)%nat -> nonnegX E -> szsum E <= W ->
  (length (optz r n ++ E) <= S k)%nat /\ nonnegX (optz r n ++ E) /\ szsum (optz r n ++ E) <= W + n.
Proof.
  intros r n E k W Hn H1 H2 H3. rewrite length_app, szsum_app. destruct r; cbn [optz length szsum fold_right snd].
  - split; [lia|]. split; [apply nonnegX_app; [repeat constructor; cbn; lia| exact H2]| lia].
  - split; [lia|]. split; [exact H2| lia].
Qed.

(* [comment removed for export] *)
Lemma deflate_init_L : forall L, (length L <= 2)%nat -> nonnegX L -> szsum L <= 3 * ZH_MAX ->
  mspecL B (lownL c w (L ++ X)) (deflate_init ops za)
         (fun r => match r with Some b => lownL c w (blk5z b ++ L ++ X) | None => lownL c w (L ++ X) end).
Proof.
  intros L HL1 HL2 HL3. destruct zsizesL as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_init.
  assert (MX : ZH_MAX <= MAX_INPUT + 1) by (unfold ZH_MAX, MAX_INPUT; lia).
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact HL2| unfold ZH_MAX in *; lia]| lia]|].
  intros [sp|]; [|cbn [optz app]; apply mspecL_ret_ops; auto].
  destruct (step_E (Some sp) (z_dstate za) L 2 _ ltac:(lia) HL1 HL2 HL3) as (A1 & A2 & A3).
  rewrite app_assoc. set (E1 := optz (Some sp) (z_dstate za) ++ L) in *.
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact A2| unfold ZH_MAX in *; lia]| lia]|]. intros wr.
  destruct (step_E wr (z_dwin za) E1 3 _ ltac:(lia) A1 A2 A3) as (B1 & B2 & B3).
  rewrite app_assoc. set (E2 := optz wr (z_dwin za) ++ E1) in *.
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact B2| unfold ZH_MAX in *; lia]| lia]|]. intros pr.
  destruct (step_E pr (z_dprev za) E2 4 _ ltac:(lia) B1 B2 B3) as (C1 & C2 & C3).
  rewrite app_assoc. set (E3 := optz pr (z_dprev za) ++ E2) in *.
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact C2| unfold ZH_MAX in *; lia]| lia]|]. intros hr.
  destruct (step_E hr (z_dhead za) E3 5 _ ltac:(lia) C1 C2 C3) as (D1 & D2 & D3).
  rewrite app_assoc. set (E4 := optz hr (z_dhead za) ++ E3) in *.
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact D2| unfold ZH_MAX in *; lia]| lia]|]. intros br.
  subst E4 E3 E2 E1. rewrite <- !app_assoc.
  assert (FAIL : mspecL B (lownL c w (optz br (z_dpend za) ++ optz hr (z_dhead za) ++ optz pr (z_dprev za) ++ optz wr (z_dwin za) ++ optz (Some sp) (z_dstate za) ++ L ++ X))
                        (bind ops (lib_free ops br) (fun _ => bind ops (lib_free ops hr) (fun _ => bind ops (lib_free ops pr) (fun _ =>
                         bind ops (lib_free ops wr) (fun _ => bind ops (lib_free ops (Some sp)) (fun _ => ret ops None))))))
                        (fun r => match r with Some b => lownL c w (blk5z b ++ L ++ X) | None => lownL c w (L ++ X) end)).
  { eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro. apply mspecL_ret_ops. auto. }
  destruct wr as [wp|]; [|exact FAIL]. destruct pr as [pp|]; [|exact FAIL]. destruct hr as [hp|]; [|exact FAIL].
  destruct br as [bp|]; [|exact FAIL].
  apply mspecL_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_end_L : forall L b, mspecL B (lownL c w (blk5z b ++ L)) (deflate_end ops b) (fun _ => lownL c w L).
Proof.
  intros L [[[[sp wp] pp] hp] bp]. unfold deflate_end, blk5z. cbn [app].
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro. apply free_L.
Qed.

Lemma test_deflate_L : forall L d8 cl, (length L <= 2)%nat -> nonnegX L -> szsum L <= 3 * ZH_MAX ->
  mspecL B (lownL c w (L ++ X)) (test_deflate ops za d8 cl) (fun _ => lownL c w (L ++ X)).
Proof.
  intros L d8 cl HL1 HL2 HL3. unfold test_deflate.
  eapply mspecL_bind_ops; [apply deflate_init_L; assumption|]. intros [b|].
  - destruct (test_deflate_pure za d8 cl); [|red_ops; apply mspecL_munr].
    eapply mspecL_bind_ops; [apply deflate_end_L|]. intro. apply mspecL_ret_ops. auto.
  - eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. auto.
Qed.

(* [comment removed for export] *)
Lemma iloop_L : forall fuel comprc size cl is uc wr L, (length L <= 3)%nat -> nonnegX L -> szsum L <= 4 * ZH_MAX ->
  mspecL B (lownL c w (optz wr (z_wsize za) ++ L ++ X)) (iloop ops za fuel comprc size cl is uc wr)
         (fun r => match r with
                   | ILdone _ _ w' => lownL c w (optz w' (z_wsize za) ++ L ++ X)
                   | ILerr _ w' => lownL c w (optz w' (z_wsize za) ++ L ++ X)
                   end).
Proof.
  destruct zsizesL as (_ & _ & _ & _ & _ & _ & HW). assert (MX : ZH_MAX <= MAX_INPUT + 1) by (unfold ZH_MAX, MAX_INPUT; lia).
  induction fuel as [|f IH]; intros comprc size cl is uc wr L HL1 HL2 HL3; cbn [iloop]; [red_ops; apply mspecL_munr|].
  destruct ((i_total_out za is <? size) && (i_total_in za is <? cl)); [|apply mspecL_ret_ops; auto].
  destruct (i_wants_window za comprc is && match wr with None => true | Some _ => false end) eqn:EW.
  - apply andb_true_iff in EW. destruct EW as [_ Ew]. destruct wr as [q|]; [discriminate|]. cbn [optz app].
    eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact HL2| unfold ZH_MAX in *; lia]| lia]|].
    intros r. destruct (i_call za comprc is (match r with Some _ => true | None => false end)) as [[is' bs] rc].
    destruct (i_out_ok za size is bs); [| red_ops; apply mspecL_munr].
    destruct (rc =? Z_STREAM_END); [apply mspecL_ret_ops; auto|]. destruct (rc =? Z_OK); [|apply mspecL_ret_ops; auto].
    destruct (i_next_ok za size cl is'); [| red_ops; apply mspecL_munr].
    apply IH; assumption.
  - apply (mspecL_bind_ops _ _ _ (fun _ => lownL c w (optz wr (z_wsize za) ++ L ++ X))); [apply mspecL_ret_ops; auto|]. intros r. cbv beta.
    destruct (i_call za comprc is true) as [[is' bs] rc].
    destruct (i_out_ok za size is bs); [| red_ops; apply mspecL_munr].
    destruct (rc =? Z_STREAM_END); [apply mspecL_ret_ops; auto|]. destruct (rc =? Z_OK); [|apply mspecL_ret_ops; auto].
    destruct (i_next_ok za size cl is'); [| red_ops; apply mspecL_munr].
    apply IH; assumption.
Qed.

(* [comment removed for export] *)
Lemma test_inflate_L : forall L d8 comprc size cl, (length L <= 2)%nat -> nonnegX L -> szsum L <= 3 * ZH_MAX ->
  mspecL B (lownL c w (L ++ X)) (test_inflate ops za d8 comprc size cl) (fun _ => lownL (c + 2) (w + 2 * ZH_MAX) (L ++ X)).
Proof.
  intros L d8 comprc size cl HL1 HL2 HL3. destruct zsizesL as (_ & _ & _ & _ & _ & HI & HW).
  assert (MX : ZH_MAX <= MAX_INPUT + 1) by (unfold ZH_MAX, MAX_INPUT; lia). unfold test_inflate.
  eapply mspecL_bind_ops; [apply malloc_L; [apply fitsX; [lia| exact HL2| unfold ZH_MAX in *; lia]| lia]|].
  intros [sp|]; cbn [optz app].
  2:{ eapply mspecL_post; [apply err_L|]. intros a s mo H. eapply lownL_weaken; [| |exact H]; lia. }
  eapply mspecL_bind_ops.
  { apply (iloop_L _ _ _ _ _ _ None ((sp, z_isize za) :: L)); [cbn [length]; lia| constructor; [cbn; lia| exact HL2]|].
    cbn [szsum fold_right snd]. fold (@szsum ptr L). lia. }
  intros [is' uc' w'|rc w'].
  - destruct (i_end za is' =? Z_OK); [|red_ops; apply mspecL_munr].
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro. cbn [app].
    eapply mspecL_bind_ops; [apply free_L|]. intro.
    eapply (mspecL_post B _ _ (fun _ => lownL c w (L ++ X))); [destruct (zlist_eqb (norm8 uc') d8); [apply mspecL_ret_ops; intros s mo H; exact H| apply fw_L]|].
    intros a1 s mo H. eapply lownL_weaken; [| |exact H]; lia.
  - (* [comment removed for export] *)
    eapply mspecL_conseq; [apply (err_L (c + 2) (w + 2 * ZH_MAX) (L ++ X))| |auto].
    intros s mo H. destruct w' as [wp|]; cbn [optz app] in H.
    + apply lownL_leak in H; [|lia]. apply lownL_leak in H; [|lia]. eapply lownL_weaken; [| |exact H]; lia.
    + apply lownL_leak in H; [|lia]. eapply lownL_weaken; [| |exact H]; lia.
Qed.

Lemma fuzz_one_L : forall d,
  mspecL B (lownL c w X) (fuzz_one ops za d) (fun rc s mo => lownL (c + 2) (w + 2 * ZH_MAX) X s mo /\ rc = 0).
Proof.
  intros d. unfold fuzz_one.
  destruct ((zlength d <? 1) || (ZH_MAX <? zlength d)) eqn:ER.
  { apply mspecL_ret_ops. intros s mo H. split; [eapply lownL_weaken; [| |exact H]; unfold ZH_MAX; lia| reflexivity]. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zo_bound za ZOK (zlength d) ltac:(lia)) as Hcl. unfold ZB_MAX in Hcl.
  assert (MX : 2 * ZH_MAX <= MAX_INPUT + 1) by (unfold ZH_MAX, MAX_INPUT; lia).
  set (cl := z_bound za (zlength d)) in *.
  eapply mspecL_bind_ops; [apply (malloc_L c w X cl); [apply (fitsX []); [cbn; lia| constructor| cbn; unfold ZH_MAX; lia]| lia]|].
  intros r1.
  eapply mspecL_bind_ops.
  { apply (malloc_L c w (optz r1 cl ++ X) (zlength d)); [|lia].
    destruct r1 as [cp|].
    - apply (fitsX [(cp, cl)]); [cbn; lia| repeat constructor; cbn; lia| cbn [szsum fold_right snd]; lia].
    - apply (fitsX []); [cbn; lia| constructor| cbn; unfold ZH_MAX; lia]. }
  intros r2.
  destruct r1 as [cp|]; destruct r2 as [up|]; cbn [optz app].
  2:{ eapply mspecL_bind_ops; [apply free_L|]. intro.
      eapply mspecL_bind_ops; [apply (free_opt_L c w X None 0)|]. intro.
      apply mspecL_ret_ops. intros s mo H. split; [eapply lownL_weaken; [| |exact H]; unfold ZH_MAX; lia| reflexivity]. }
  2:{ eapply mspecL_bind_ops; [apply (free_opt_L c w ((up, zlength d) :: X) None 0)|]. intro.
      eapply mspecL_bind_ops; [apply free_L|]. intro.
      apply mspecL_ret_ops. intros s mo H. split; [eapply lownL_weaken; [| |exact H]; unfold ZH_MAX; lia| reflexivity]. }
  2:{ eapply mspecL_bind_ops; [apply (free_opt_L c w X None 0)|]. intro.
      eapply mspecL_bind_ops; [apply (free_opt_L c w X None 0)|]. intro.
      apply mspecL_ret_ops. intros s mo H. split; [eapply lownL_weaken; [| |exact H]; unfold ZH_MAX; lia| reflexivity]. }
  assert (L1 : (length [(up, zlength d); (cp, cl)] <= 2)%nat) by (cbn; lia).
  assert (L2 : nonnegX [(up, zlength d); (cp, cl)]) by (repeat constructor; cbn; lia).
  assert (L3 : szsum [(up, zlength d); (cp, cl)] <= 3 * ZH_MAX) by (cbn [szsum fold_right snd]; lia).
  eapply mspecL_bind_ops; [apply (test_deflate_L [(up, zlength d); (cp, cl)] _ _ L1 L2 L3)|]. intros comprc.
  eapply mspecL_bind_ops; [apply (test_inflate_L [(up, zlength d); (cp, cl)] _ _ _ _ L1 L2 L3)|]. intro. cbn [app].
  eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_L (c + 2) (w + 2 * ZH_MAX) ((up, zlength d) :: X) cp cl)|]|].
  { intros s mo H. eapply lownL_perm; [apply perm_swap| exact H]. }
  intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  apply mspecL_ret_ops. auto.
Qed.
End Call.

(* [comment removed for export] *)
Lemma run_calls_L : forall X d n j rc, (length X <= 2)%nat -> nonnegX X -> szsum X <= 2 * (MAX_INPUT + 1) -> (j + n <= 4)%nat -> rc = 0 ->
  mspecL B (lownL (2 * j) (Z.of_nat j * (2 * ZH_MAX)) X) (run_calls ops za d n rc)
         (fun rc' s mo => lownL (2 * (j + n)) (Z.of_nat (j + n) * (2 * ZH_MAX)) X s mo /\ rc' = 0).
Proof.
  intros X d n. induction n as [|n IH]; intros j rc HX1 HX2 HX3 Hj Hrc; cbn [run_calls].
  - apply mspecL_ret_ops. intros s mo H. rewrite Nat.add_0_r. auto.
  - eapply mspecL_bind_ops.
    { apply (fuzz_one_L X (2 * j) (Z.of_nat j * (2 * ZH_MAX))). split; [lia|]. split; [exact HX2|]. unfold SUMMAX, ZH_MAX, MAX_INPUT in *. lia. }
    intros rc'. apply mspecL_pure. intros ->.
    eapply mspecL_bind_ops; [red_ops; apply (lownL_frame _ (fun X' => Hout X' _))|]. intro.
    eapply mspecL_conseq; [apply (IH (S j) 0 HX1 HX2 HX3); [lia| reflexivity]| |].
    + intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
    + intros a1 s mo [H ->]. split; [|reflexivity]. replace (j + S n)%nat with (S j + n)%nat by lia. exact H.
Qed.
End TargetL.

(* [comment removed for export] *)
Theorem target_run_L {St ptr : Type} (B : Z)
  (raw_malloc : Z -> Monad.M St (option ptr)) (raw_free : ptr -> Monad.M St unit)
  (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St)
  (own : list (ptr * Z) -> assn St) (mal_ok : list (ptr * Z) -> Z -> Prop) :
  (forall X n, 0 <= n ->
     mspecL B (fun s mo => own X s mo /\ mal_ok X n) (raw_malloc n)
            (fun r s mo => match r with Some p => own ((p, n) :: X) s mo /\ n < 2^63 | None => own X s mo end)) ->
  (forall X p n, mspecL B (own ((p, n) :: X)) (raw_free p) (fun _ => own X)) ->
  (forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo) ->
  (forall X ps, mspecL B (own X) (stderr_fprintf (St:=St) ps) (fun _ => own X)) ->
  (forall X bs, mspecL B (own X) (stderr_fwrite (St:=St) bs) (fun _ => own X)) ->
  (forall X ps, mspecL B (own X) (stdout_vprintf get_so set_so ps) (fun _ => own X)) ->
  (forall X n, (length X <= 15)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n) ->
  forall X0 cfg payload, (length X0 <= 1)%nat -> nonnegX X0 -> szsum X0 <= MAX_INPUT + 1 -> zlength payload <= MAX_INPUT ->
  mspecL B (own X0) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ s mo => exists Y, own (Y ++ X0) s mo).
Proof.
  intros Hdm Hdf Hperm Herr Hfw Hout OK X0 cfg payload HX1 HX2 HX3 Hpl.
  unfold Target.target_run, ZTarget.target_run.
  pose proof (@run_calls_L St ptr B the_zapi the_zapi_ok raw_malloc raw_free get_so set_so own mal_ok Hdm Hdf Hperm Herr Hfw Hout OK) as RC.
  assert (Hpl0 : 0 <= zlength payload) by (unfold zlength; lia).
  assert (Hc : (Z.to_nat (Z.land cfg 3 + 1) <= 4)%nat).
  { change 3 with (Z.ones 2). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound cfg (2^2) ltac:(lia)). change (2^2) with 4 in *. lia. }
  set (lo := @lownL St ptr own).
  assert (IN : forall X s mo, own X s mo -> lo 0%nat 0 X s mo) by (intros X s mo H; exists []; repeat split; [exact H| cbn; lia| cbn; lia| constructor]).
  assert (OUT : forall c w X s mo, lo c w X s mo -> exists Y, own (Y ++ X) s mo) by (intros c w X s mo (Y & H & _); exists Y; exact H).
  eapply mspecL_bind with (Q1 := fun a s mo => match a with
                                                | None => own X0 s mo
                                                | Some None => own X0 s mo
                                                | Some (Some p) => own ((p, zlength payload) :: X0) s mo
                                                end).
  - destruct (zlength payload =? 0).
    + cbn. apply mspecL_ret. auto.
    + cbn. eapply mspecL_bind.
      * eapply mspecL_conseq; [apply (Hdm X0 (zlength payload) Hpl0)| |intros r s mo H; exact H].
        intros s mo H. split; [exact H|]. apply OK; [lia| exact HX2| unfold SUMMAX, MAX_INPUT, ZH_MAX in *; lia| unfold MAX_INPUT in *; lia].
      * intros [p|]; apply mspecL_ret; intros s mo H; [exact (proj1 H)| exact H].
  - intros [[p|]|]; [| |cbn; apply mspecL_ret; intros s mo H; exists []; exact H].
    + cbn -[run_calls MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC ((p, zlength payload) :: X0) payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - cbn [length]; lia. - constructor; [cbn; lia| exact HX2]. - cbn [szsum fold_right snd]. fold (@szsum ptr X0). lia. - lia. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply mspecL_bind; [eapply (free_L B raw_malloc raw_free get_so set_so own Hdf Hperm)|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
    + cbn -[run_calls MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC X0 payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - lia. - exact HX2. - lia. - lia. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply (mspecL_bind B _ _ _ (fun _ => @lownL St ptr own _ _ X0)); [apply mspecL_ret; intros s mo H; exact H|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
Qed.
