(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/Spec/LB_PTarget.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Stdio ZApi ZHarness ZTarget ZApiC ZApiF ZHarnessF ZInstF ZApiOkF ZTargetF Target Driver LB_Logic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition szsum {ptr : Type} (X : list (ptr * Z)) : Z := fold_right (fun xb a => snd xb + a) 0 X.
Definition nonnegX {ptr : Type} (X : list (ptr * Z)) : Prop := Forall (fun xb => 0 <= snd xb) X.

Lemma szsum_app {ptr : Type} (X Y : list (ptr * Z)) : szsum (X ++ Y) = szsum X + szsum Y.
Proof. unfold szsum. induction X as [|a X IH]; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.
Lemma nonnegX_app {ptr : Type} (X Y : list (ptr * Z)) : nonnegX X -> nonnegX Y -> nonnegX (X ++ Y).
Proof. intros HX HY. unfold nonnegX in *. apply Forall_app. split; assumption. Qed.

(* One harness call allocates at most: compr (100 + 2 * compressBound), uncompr (the input size), and seven
   zlib blocks of at most 65536. *)
Definition UF : Z := (100 + 2 * (2 * ZF_MAX)) + ZF_MAX + 7 * 65536.

Definition SUMMAX : Z := 2 * (MAX_INPUT + 1) + 4 * UF.

Section TargetL.
Context {St ptr : Type}.
Variable B : Z.
Variable za : zapiF.
Hypothesis ZOK : zapiF_ok za.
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

Hypothesis OK_tgt : forall X n, (length X <= 31)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n.

Let ops : target_ops (Monad.M St) ptr := Target.ops raw_malloc raw_free get_so set_so.
Ltac red_ops := cbn [ret bind unreachable lib_malloc lib_free out_stderr out_stdout msg_store out_stderr_fw ops Target.ops lib_free_opt].
Ltac difL := match goal with |- mspecL _ _ (if ?b then _ else _) _ => destruct b end; cbv beta iota.

(* [Y]: blocks left allocated by earlier CHECK_ERR returns: at most [c] of them, [w] bytes in all. *)
Definition lownL (c : nat) (w : Z) (X : list (ptr * Z)) : assn St :=
  fun s mo => exists Y, own (Y ++ X) s mo /\ (length Y <= c)%nat /\ szsum Y <= w /\ nonnegX Y.

Definition fits (c : nat) (w : Z) (X : list (ptr * Z)) : Prop :=
  (length X + c <= 31)%nat /\ nonnegX X /\ szsum X + w <= SUMMAX.

Definition optz (r : option ptr) (n : Z) : list (ptr * Z) := match r with Some p => [(p, n)] | None => [] end.

Lemma optz_facts : forall r n, 0 <= n -> (length (optz r n) <= 1)%nat /\ nonnegX (optz r n) /\ szsum (optz r n) <= n.
Proof.
  intros [p|] n Hn; cbn [optz length szsum fold_right snd].
  - split; [lia|]. split; [repeat constructor; cbn [snd]; lia| lia].
  - split; [lia|]. split; [constructor| lia].
Qed.

Lemma lownL_perm : forall c w X X' s mo, Permutation X X' -> lownL c w X s mo -> lownL c w X' s mo.
Proof. intros c w X X' s mo HP (Y & H & R). exists Y. split; [|exact R]. eapply Hperm; [|exact H]. apply Permutation_app_head. exact HP. Qed.

Lemma lownL_weaken : forall c w c' w' X s mo, (c <= c')%nat -> w <= w' -> lownL c w X s mo -> lownL c' w' X s mo.
Proof.
  intros c w c' w' X s mo Hc Hw (Y & H & R1 & R2 & R3). exists Y.
  split; [exact H|]. split; [lia|]. split; [lia| exact R3].
Qed.

(* a CHECK_ERR return: the blocks [L] stay allocated and are no longer tracked *)
Lemma lownL_leak_list : forall L c w X s mo, nonnegX L ->
  lownL c w (L ++ X) s mo -> lownL (c + length L) (w + szsum L) X s mo.
Proof.
  intros L c w X s mo HL (Y & H & R1 & R2 & R3). exists (Y ++ L).
  split; [rewrite <- app_assoc; exact H|]. split; [rewrite length_app; lia|].
  split; [rewrite szsum_app; lia| apply nonnegX_app; assumption].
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

Lemma free_opt_L : forall c w X r n, mspecL B (lownL c w (optz r n ++ X)) (lib_free ops r) (fun _ => lownL c w X).
Proof. intros c w X [p|] n; cbn [optz app]; [apply free_L|]. red_ops. apply mspecL_ret. auto. Qed.

Lemma mspecL_ret_ops {A} (a : A) (P : assn St) (Q : A -> assn St) :
  (forall s mo, P s mo -> Q a s mo) -> mspecL B P (ret ops a) Q.
Proof. intros H. red_ops. apply mspecL_ret. exact H. Qed.
Lemma mspecL_bind_ops {A C} (m : Monad.M St A) (f : A -> Monad.M St C) P Q1 Q :
  mspecL B P m Q1 -> (forall a, mspecL B (Q1 a) (f a) Q) -> mspecL B P (bind ops m f) Q.
Proof. intros H1 H2. red_ops. eapply mspecL_bind; eauto. Qed.

(* the harness's stderr lines *)
Lemma err_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr ops bs) (fun _ => lownL c w X).
Proof. intros c w X bs. red_ops. apply (lownL_frame _ (fun X' => Herr X' _)). Qed.
Lemma fw_L : forall c w X bs, mspecL B (lownL c w X) (out_stderr_fw ops bs) (fun _ => lownL c w X).
Proof. intros c w X bs. red_ops. apply (lownL_frame _ (fun X' => Hfw X' _)). Qed.

Lemma zsizesL : 0 < zf_dstate za <= 65536 /\ 0 < zf_dwin za <= 65536 /\ 0 < zf_dprev za <= 65536 /\ 0 < zf_dhead za <= 65536
                /\ 0 < zf_dpend za <= 65536 /\ 0 < zf_isize za <= 65536 /\ 0 < zf_wsize za <= 65536.
Proof.
  pose proof (zfo_sizes za ZOK) as H.
  repeat (match type of H with Forall _ (_ :: _) => let a := fresh "Ha" in let b := fresh "Hb" in inversion H as [|? ? a b]; subst; clear H; rename b into H end).
  repeat split; lia.
Qed.

Definition blk5z (b : ptr * ptr * ptr * ptr * ptr) : list (ptr * Z) :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, zf_dpend za); (hp, zf_dhead za); (pp, zf_dprev za); (wp, zf_dwin za); (sp, zf_dstate za)].

Lemma blk5z_facts : forall b, length (blk5z b) = 5%nat /\ nonnegX (blk5z b) /\ szsum (blk5z b) <= 5 * 65536.
Proof.
  intros [[[[sp wp] pp] hp] bp]. destruct zsizesL as (H1 & H2 & H3 & H4 & H5 & _). unfold blk5z.
  split; [reflexivity|]. split; [repeat constructor; cbn [snd]; lia| cbn [szsum fold_right snd]; lia].
Qed.

(* One harness call.  [X]: the blocks owned outside it; [c0], [w0]: what earlier calls left behind. *)
Section Call.
Variable X : list (ptr * Z).
Variables (c0 : nat) (w0 : Z).

Hypothesis FX : (length X + c0 + 8 <= 31)%nat /\ nonnegX X /\ szsum X + w0 + UF <= SUMMAX.

(* inside the call: [L] is live and tracked, ([c] - [c0], [w] - [w0]) was left behind by this call so far;
   together at most [K] blocks and [V] bytes *)
Definition inb (c : nat) (w : Z) (L : list (ptr * Z)) (K : nat) (V : Z) : Prop :=
  (c0 <= c)%nat /\ w0 <= w /\ nonnegX L /\ (length L + (c - c0) <= K)%nat /\ szsum L + (w - w0) <= V.

Lemma inb_mono : forall c w L K V K' V', inb c w L K V -> (K <= K')%nat -> V <= V' -> inb c w L K' V'.
Proof. intros c w L K V K' V' (I1 & I2 & I3 & I4 & I5) HK HV. unfold inb. split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; lia. Qed.

Lemma inb_cons : forall c w L K V r n, inb c w L K V -> 0 <= n -> inb c w (optz r n ++ L) (S K) (V + n).
Proof.
  intros c w L K V r n (I1 & I2 & I3 & I4 & I5) Hn. unfold inb. rewrite length_app, szsum_app.
  destruct (optz_facts r n Hn) as (O1 & O2 & O3).
  split; [exact I1|]. split; [exact I2|]. split; [apply nonnegX_app; assumption|]. split; lia.
Qed.

Lemma fits_in : forall c w L K V, inb c w L K V -> (K <= 8)%nat -> V <= UF -> fits c w (L ++ X).
Proof.
  intros c w L K V (I1 & I2 & I3 & I4 & I5) HK HV. destruct FX as (F1 & F2 & F3). unfold fits. rewrite length_app, szsum_app.
  split; [lia|]. split; [apply nonnegX_app; assumption| lia].
Qed.

Lemma malloc_in : forall c w L n K V, inb c w L K V -> (K <= 8)%nat -> V <= UF -> 0 <= n <= MAX_INPUT + 1 ->
  mspecL B (lownL c w (L ++ X)) (lib_malloc ops n) (fun r => lownL c w ((optz r n ++ L) ++ X)).
Proof.
  intros c w L n K V IB HK HV Hn. eapply mspecL_post; [apply malloc_L; [eapply fits_in; eassumption| exact Hn]|].
  intros r s mo H. rewrite <- app_assoc. exact H.
Qed.

(* leave [Lk] behind and go on at larger counters *)
Lemma leak_ret : forall {A} (m : Monad.M St A) c w c' w' Lk Zl L,
  Zl = Lk ++ (L ++ X) -> nonnegX Lk -> (c + length Lk <= c')%nat -> w + szsum Lk <= w' ->
  mspecL B (lownL c' w' (L ++ X)) m (fun _ => lownL c' w' (L ++ X)) ->
  mspecL B (lownL c w Zl) m (fun _ => lownL c' w' (L ++ X)).
Proof.
  intros A m c w c' w' Lk Zl L -> HN HC HW H. eapply mspecL_pre; [exact H|]. intros s mo Ho.
  apply (lownL_leak_list Lk) in Ho; [|exact HN]. eapply lownL_weaken; [| |exact Ho]; lia.
Qed.

Lemma deflate_init_L : forall c w L V, inb c w L 3 V -> V + 5 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (deflate_initF ops za)
         (fun r => match r with Some b => lownL c w ((blk5z b ++ L) ++ X) | None => lownL c w (L ++ X) end).
Proof.
  intros c w L V IB HV. destruct zsizesL as (H1 & H2 & H3 & H4 & H5 & _). unfold deflate_initF.
  assert (MX : 65536 <= MAX_INPUT + 1) by (unfold MAX_INPUT; lia).
  eapply mspecL_bind_ops; [apply (malloc_in c w L (zf_dstate za) 3 V IB); lia|].
  intros [sp|]; cbv beta iota; [|cbn [optz app]; apply mspecL_ret_ops; auto].
  pose proof (inb_cons c w L 3 V (Some sp) (zf_dstate za) IB ltac:(lia)) as I1.
  set (E1 := optz (Some sp) (zf_dstate za) ++ L) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E1 (zf_dwin za) _ _ I1); lia|]. intros wr. cbv beta iota.
  pose proof (inb_cons c w E1 _ _ wr (zf_dwin za) I1 ltac:(lia)) as I2.
  set (E2 := optz wr (zf_dwin za) ++ E1) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E2 (zf_dprev za) _ _ I2); lia|]. intros pr. cbv beta iota.
  pose proof (inb_cons c w E2 _ _ pr (zf_dprev za) I2 ltac:(lia)) as I3.
  set (E3 := optz pr (zf_dprev za) ++ E2) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E3 (zf_dhead za) _ _ I3); lia|]. intros hr. cbv beta iota.
  pose proof (inb_cons c w E3 _ _ hr (zf_dhead za) I3 ltac:(lia)) as I4.
  set (E4 := optz hr (zf_dhead za) ++ E3) in *.
  eapply mspecL_bind_ops; [apply (malloc_in c w E4 (zf_dpend za) _ _ I4); lia|]. intros br. cbv beta iota.
  subst E4 E3 E2 E1. rewrite <- !app_assoc.
  assert (FAIL : mspecL B (lownL c w (optz br (zf_dpend za) ++ optz hr (zf_dhead za) ++ optz pr (zf_dprev za) ++ optz wr (zf_dwin za) ++ optz (Some sp) (zf_dstate za) ++ L ++ X))
                        (bind ops (lib_free ops br) (fun _ => bind ops (lib_free ops hr) (fun _ => bind ops (lib_free ops pr) (fun _ =>
                         bind ops (lib_free ops wr) (fun _ => bind ops (lib_free ops (Some sp)) (fun _ => ret ops None))))))
                        (fun r => match r with Some b => lownL c w ((blk5z b ++ L) ++ X) | None => lownL c w (L ++ X) end)).
  { eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro.
    eapply mspecL_bind_ops; [apply free_opt_L|]. intro. apply mspecL_ret_ops. auto. }
  destruct wr as [wp|]; [|exact FAIL]. destruct pr as [pp|]; [|exact FAIL]. destruct hr as [hp|]; [|exact FAIL].
  destruct br as [bp|]; [|exact FAIL].
  apply mspecL_ret_ops. intros s mo H. exact H.
Qed.

Lemma deflate_end_L : forall c w L b, mspecL B (lownL c w ((blk5z b ++ L) ++ X)) (deflate_endF ops b) (fun _ => lownL c w (L ++ X)).
Proof.
  intros c w L [[[[sp wp] pp] hp] bp]. unfold deflate_endF, blk5z. cbn [app].
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  eapply mspecL_bind_ops; [apply free_L|]. intro. eapply mspecL_bind_ops; [apply free_L|]. intro. apply free_L.
Qed.

(* test_flush: a CHECK_ERR return after deflateInit leaves deflate's five blocks. *)
Lemma test_flush_L : forall c w L V d8 cl, inb c w L 3 V -> V + 5 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (test_flushM ops za d8 cl) (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X)).
Proof.
  intros c w L V d8 cl IB HV. unfold test_flushM.
  eapply mspecL_bind_ops; [apply (deflate_init_L c w L V IB HV)|].
  intros [blk|]; cbv beta iota zeta.
  2:{ eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia. }
  destruct (blk5z_facts blk) as (BL & BN & BS).
  assert (LK : forall (A : Type) (m : Monad.M St A),
             mspecL B (lownL (c + 5) (w + 5 * 65536) (L ++ X)) m (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X)) ->
             mspecL B (lownL c w ((blk5z blk ++ L) ++ X)) m (fun _ => lownL (c + 5) (w + 5 * 65536) (L ++ X))).
  { intros A m H. apply (leak_ret m c w _ _ (blk5z blk) _ L); [rewrite <- app_assoc; reflexivity| exact BN| lia| lia| exact H]. }
  match goal with |- context [df_deflate ?a ?b ?c' ?d ?e ?f] =>
    destruct (df_deflate a b c' d e f) as [[[[ds1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difL.
  { apply LK. eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. auto. }
  match goal with |- context [df_deflate ?a ?b ?c' ?d ?e ?f] =>
    destruct (df_deflate a b c' d e f) as [[[[ds2 ai2] ao2] bs2] rc2] end. cbv beta iota.
  difL.
  { apply LK. eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. auto. }
  eapply mspecL_bind_ops; [apply deflate_end_L|]. intro. cbv beta iota.
  difL.
  - eapply mspecL_bind_ops; [apply err_L|]. intro. apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
  - apply mspecL_ret_ops. intros s mo H. eapply lownL_weaken; [| |exact H]; lia.
Qed.

(* test_sync: an early return leaves inflate's state and at most one window. *)
Lemma test_sync_L : forall c w L V comp clen ulen, inb c w L 7 V -> V + 2 * 65536 <= UF ->
  mspecL B (lownL c w (L ++ X)) (test_syncM ops za comp clen ulen) (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X)).
Proof.
  intros c w L V comp clen ulen IB HV. destruct zsizesL as (_ & _ & _ & _ & _ & HI & HW). unfold test_syncM.
  assert (MX : 65536 <= MAX_INPUT + 1) by (unfold MAX_INPUT; lia).
  eapply mspecL_bind_ops; [apply (malloc_in c w L (zf_isize za) 7 V IB); lia|].
  intros [sp|]; cbv beta iota zeta.
  2:{ cbn [optz app]. eapply mspecL_post; [apply err_L|]. intros u s mo H. eapply lownL_weaken; [| |exact H]; lia. }
  pose proof (inb_cons c w L 7 V (Some sp) (zf_isize za) IB ltac:(lia)) as I1. cbn [optz app] in I1. cbn [optz app].
  set (ws := zf_wsize za) in *. set (isz := zf_isize za) in *.
  (* leaving the state and whatever window there is: at most two blocks *)
  assert (LKW : forall (r1 r2 : option ptr) (A : Type) (m : Monad.M St A), r1 = None \/ r2 = None ->
             mspecL B (lownL (c + 2) (w + 2 * 65536) (L ++ X)) m (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X)) ->
             mspecL B (lownL c w ((optz r2 ws ++ optz r1 ws ++ (sp, isz) :: L) ++ X)) m (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X))).
  { intros r1 r2 A m W12 H. destruct r1 as [p1|], r2 as [p2|]; cbn [optz app].
    - exfalso. destruct W12 as [W|W]; discriminate W.
    - apply (leak_ret m c w _ _ [(p1, ws); (sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H].
    - apply (leak_ret m c w _ _ [(p2, ws); (sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H].
    - apply (leak_ret m c w _ _ [(sp, isz)] _ L eq_refl); [repeat constructor; cbn [snd]; lia| cbn [length]; lia| cbn [szsum fold_right snd]; lia| exact H]. }
  (* the first inflate's window *)
  eapply mspecL_bind_ops with (Q1 := fun r1 => lownL c w ((optz r1 ws ++ (sp, isz) :: L) ++ X)).
  { difL.
    - apply (malloc_in c w ((sp, isz) :: L) ws 8 _ I1); lia.
    - apply mspecL_ret_ops. intros s mo H. exact H. }
  intros r1. cbv beta iota.
  match goal with |- context [if_inflate ?a ?b ?c' ?d ?e ?f ?g] =>
    destruct (if_inflate a b c' d e f g) as [[[[is1 ai1] ao1] bs1] rc1] end. cbv beta iota.
  difL.
  { apply (LKW r1 None _ _ (or_intror eq_refl)). apply err_L. }
  match goal with |- context [if_sync ?a ?b ?c' ?d] => destruct (if_sync a b c' d) as [[is2 ai2] rc2] end. cbv beta iota.
  difL.
  { apply (LKW r1 None _ _ (or_intror eq_refl)). apply err_L. }
  (* the second inflate's window: asked for only when the first call got none *)
  eapply mspecL_bind_ops with (Q1 := fun r2 s mo => lownL c w ((optz r2 ws ++ optz r1 ws ++ (sp, isz) :: L) ++ X) s mo /\ (r1 = None \/ r2 = None)).
  { match goal with |- mspecL _ _ (if ?b then _ else _) _ => destruct b eqn:W2 end; cbv beta iota.
    - apply andb_true_iff in W2. destruct W2 as [_ W2]. destruct r1 as [q|]; [cbv in W2; discriminate W2|]. cbn [optz app].
      eapply mspecL_post; [apply (malloc_in c w ((sp, isz) :: L) ws 8 _ I1); lia|].
      intros r s mo H. split; [exact H| left; reflexivity].
    - apply mspecL_ret_ops. intros s mo H. split; [exact H| right; reflexivity]. }
  intros r2. apply mspecL_pure. intros W12. cbv beta iota.
  match goal with |- context [if_inflate ?a ?b ?c' ?d ?e ?f ?g] =>
    destruct (if_inflate a b c' d e f g) as [[[[is3 ai3] ao3] bs3] rc3] end. cbv beta iota.
  difL.
  { apply (LKW r1 r2 _ _ W12). apply fw_L. }
  (* inflateEnd frees the window it finds and the state; a window it does not find stays *)
  assert (TAIL : forall ro, mspecL B (lownL c w ((optz ro ws ++ (sp, isz) :: L) ++ X))
            (bind ops (lib_free ops (Some sp)) (fun _ => if if_end za is3 =? Z_OK then ret ops tt
                                                         else out_stderr ops (msg_err NF_inflateEnd (if_end za is3))))
            (fun _ => lownL (c + 2) (w + 2 * 65536) (L ++ X))).
  { intros ro. destruct (optz_facts ro ws ltac:(lia)) as (O1 & O2 & O3).
    eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_L c w (optz ro ws ++ L ++ X) sp isz)|]|].
    { intros s mo H. eapply lownL_perm; [|exact H]. rewrite <- app_assoc. cbn [app]. apply Permutation_sym, Permutation_middle. }
    intro. cbv beta iota.
    apply (leak_ret _ c w _ _ (optz ro ws) _ L eq_refl); [exact O2| lia| lia|].
    difL; [apply mspecL_ret_ops; auto| apply err_L]. }
  match goal with |- context [lib_free ops (if ?b then _ else _)] => destruct b end; cbv beta iota.
  - eapply mspecL_bind_ops; [rewrite <- app_assoc; apply free_opt_L|]. intro. exact (TAIL r1).
  - eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_opt_L c w ((optz r2 ws ++ (sp, isz) :: L) ++ X) r1 ws)|]|].
    { intros s mo H. eapply lownL_perm; [|exact H]. rewrite <- !app_assoc. apply Permutation_app_swap_app. }
    intro. exact (TAIL r2).
Qed.

(* One harness call: at most 7 more blocks and [UF] more bytes are left behind. *)
Lemma fuzz_one_L : forall d,
  mspecL B (lownL c0 w0 X) (fuzz_oneF ops za d) (fun rc s mo => lownL (c0 + 7) (w0 + UF) X s mo /\ rc = 0).
Proof.
  intros d. unfold fuzz_oneF. cbv zeta.
  assert (UP : 0 <= UF) by (unfold UF, ZF_MAX; lia).
  destruct ((zlength d <? ZF_MIN) || (ZF_MAX <? zlength d)) eqn:ER.
  { apply mspecL_ret_ops. intros s mo H. split; [|reflexivity]. eapply lownL_weaken; [| |exact H]; lia. }
  apply orb_false_iff in ER. destruct ER as [E1 E2]. apply Z.ltb_ge in E1, E2.
  pose proof (zfo_bound za ZOK (zlength d) ltac:(unfold ZF_MIN in E1; lia)) as HB. unfold ZBF_MAX in HB.
  set (cl := CLENF za (zlength d)).
  assert (Hcl : 0 <= cl <= 100 + 2 * (2 * ZF_MAX)) by (subst cl; unfold CLENF; unfold ZF_MIN, ZF_MAX in *; lia).
  assert (Hn : 0 <= zlength d <= ZF_MAX) by (unfold ZF_MIN in *; lia).
  assert (MX : 100 + 2 * (2 * ZF_MAX) <= MAX_INPUT + 1) by (unfold MAX_INPUT, ZF_MAX; lia).
  assert (I0 : inb c0 w0 [] 0 0).
  { unfold inb. split; [lia|]. split; [lia|]. split; [constructor|]. split; [cbn [length]; lia| cbn [szsum fold_right]; lia]. }
  eapply mspecL_bind_ops; [apply (malloc_in c0 w0 [] cl 0 0 I0); lia|].
  intros [cp|]; cbv beta; cbn [optz app].
  2:{
      eapply mspecL_bind_ops; [apply (malloc_in c0 w0 [] (zlength d) 0 0 I0); unfold UF; unfold ZF_MAX in *; lia|].
      intros [up|]; cbv beta; cbn [optz app].
      - eapply mspecL_bind_ops; [apply (free_opt_L c0 w0 ((up, zlength d) :: X) None cl)|]. intro.
        eapply mspecL_bind_ops; [apply free_L|]. intro.
        apply mspecL_ret_ops. intros s mo H. split; [|reflexivity]. eapply lownL_weaken; [| |exact H]; lia.
      - eapply mspecL_bind_ops; [apply (free_opt_L c0 w0 X None cl)|]. intro.
        eapply mspecL_bind_ops; [apply (free_opt_L c0 w0 X None (zlength d))|]. intro.
        apply mspecL_ret_ops. intros s mo H. split; [|reflexivity]. eapply lownL_weaken; [| |exact H]; lia. }
  assert (I1 : inb c0 w0 [(cp, cl)] 1 cl).
  { unfold inb. split; [lia|]. split; [lia|]. split; [repeat constructor; cbn [snd]; lia|].
    split; [cbn [length]; lia| cbn [szsum fold_right snd]; lia]. }
  eapply mspecL_bind_ops; [apply (malloc_in c0 w0 [(cp, cl)] (zlength d) 1 cl I1); unfold UF; unfold ZF_MAX in *; lia|].
  intros [up|]; cbv beta; cbn [optz app].
  2:{
      eapply mspecL_bind_ops; [apply free_L|]. intro.
      eapply mspecL_bind_ops; [apply (free_opt_L c0 w0 X None (zlength d))|]. intro.
      apply mspecL_ret_ops. intros s mo H. split; [|reflexivity]. eapply lownL_weaken; [| |exact H]; lia. }
  set (L2 := [(up, zlength d); (cp, cl)]).
  assert (I2 : inb c0 w0 L2 3 (cl + zlength d)).
  { unfold inb, L2. split; [lia|]. split; [lia|]. split; [repeat constructor; cbn [snd]; lia|].
    split; [cbn [length]; lia| cbn [szsum fold_right snd]; lia]. }
  assert (I3 : inb (c0 + 5) (w0 + 5 * 65536) L2 7 (cl + zlength d + 5 * 65536)).
  { unfold inb, L2. split; [lia|]. split; [lia|]. split; [repeat constructor; cbn [snd]; lia|].
    split; [cbn [length]; lia| cbn [szsum fold_right snd]; lia]. }
  change ((up, zlength d) :: (cp, cl) :: X) with (L2 ++ X).
  eapply mspecL_bind_ops; [apply (test_flush_L c0 w0 L2 _ _ _ I2); unfold UF; unfold ZF_MAX in *; lia|].
  intros [clen comp]. cbv beta iota.
  eapply mspecL_bind_ops; [apply (test_sync_L _ _ L2 _ comp clen (zlength d) I3); unfold UF; unfold ZF_MAX in *; lia|]. intro.
  subst L2. cbn [app].
  eapply mspecL_bind_ops; [eapply mspecL_pre; [apply (free_L (c0 + 5 + 2)%nat (w0 + 5 * 65536 + 2 * 65536) ((up, zlength d) :: X) cp cl)|]|].
  { intros s mo H. eapply lownL_perm; [apply perm_swap| exact H]. }
  intro. eapply mspecL_bind_ops; [apply free_L|]. intro.
  apply mspecL_ret_ops. intros s mo H. split; [|reflexivity].
  eapply lownL_weaken; [| |exact H]; [lia| unfold UF; unfold ZF_MAX in *; lia].
Qed.
End Call.

(* [j] calls done, [n] to go: each leaves at most 7 blocks and [UF] bytes. *)
Lemma run_calls_L : forall X d n j rc, (length X <= 2)%nat -> nonnegX X -> szsum X <= 2 * (MAX_INPUT + 1) ->
  (j + n <= 4)%nat -> rc = 0 ->
  mspecL B (lownL (7 * j) (Z.of_nat j * UF) X) (run_callsF ops za d n rc)
         (fun rc' s mo => lownL (7 * (j + n)) (Z.of_nat (j + n) * UF) X s mo /\ rc' = 0).
Proof.
  intros X d n. induction n as [|n IH]; intros j rc HX1 HX2 HX3 Hj Hrc; cbn [run_callsF].
  - apply mspecL_ret_ops. intros s mo H. rewrite Nat.add_0_r. auto.
  - assert (UP : 0 <= UF) by (unfold UF, ZF_MAX; lia).
    assert (HU : Z.of_nat j * UF <= 3 * UF) by (apply Z.mul_le_mono_nonneg_r; lia).
    eapply mspecL_bind_ops.
    { apply (fuzz_one_L X (7 * j)%nat (Z.of_nat j * UF)). split; [lia|]. split; [exact HX2|]. unfold SUMMAX. lia. }
    intros rc'. apply mspecL_pure. intros ->.
    eapply mspecL_bind_ops; [red_ops; apply (lownL_frame _ (fun X' => Hout X' _))|]. intro.
    eapply mspecL_conseq; [apply (IH (S j) 0 HX1 HX2 HX3 ltac:(lia) eq_refl)| |].
    + intros s mo H. eapply lownL_weaken; [| |exact H]; [lia| rewrite Nat2Z.inj_succ; lia].
    + intros rc2 s mo [H ->]. split; [|reflexivity]. replace (j + S n)%nat with (S j + n)%nat by lia. exact H.
Qed.
End TargetL.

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
  (forall X n, (length X <= 31)%nat -> nonnegX X -> szsum X <= SUMMAX -> 0 <= n <= MAX_INPUT + 1 -> mal_ok X n) ->
  forall X0 cfg payload, (length X0 <= 1)%nat -> nonnegX X0 -> szsum X0 <= MAX_INPUT + 1 -> zlength payload <= MAX_INPUT ->
  mspecL B (own X0) (Target.target_run raw_malloc raw_free get_so set_so cfg payload) (fun _ s mo => exists Y, own (Y ++ X0) s mo).
Proof.
  intros Hdm Hdf Hperm Herr Hfw Hout OK X0 cfg payload HX1 HX2 HX3 Hpl.
  unfold Target.target_run, ZTargetF.target_runF.
  pose proof (@run_calls_L St ptr B the_zapiF the_zapiF_ok raw_malloc raw_free get_so set_so own mal_ok Hdm Hdf Hperm Herr Hfw Hout OK) as RC.
  assert (Hpl0 : 0 <= zlength payload) by (unfold zlength; lia).
  assert (UP : 0 <= UF) by (unfold UF, ZF_MAX; lia).
  assert (Hc : (0 + Z.to_nat (Z.land cfg 3 + 1) <= 4)%nat).
  { change 3 with (Z.ones 2). rewrite Z.land_ones by lia.
    pose proof (Z.mod_pos_bound cfg (2^2) ltac:(lia)) as H. change (2^2) with 4 in *. lia. }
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
        intros s mo H. split; [exact H|]. apply OK; [lia| exact HX2| unfold SUMMAX, MAX_INPUT in *; lia| unfold MAX_INPUT in *; lia].
      * intros [p|]; apply mspecL_ret; intros s mo H; [exact (proj1 H)| exact H].
  - intros [[p|]|]; [| |cbn; apply mspecL_ret; intros s mo H; exists []; exact H].
    + cbn -[run_callsF MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC ((p, zlength payload) :: X0) payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - cbn [length]; lia. - constructor; [cbn; lia| exact HX2]. - cbn [szsum fold_right snd]. fold (@szsum ptr X0). lia.
        - exact Hc. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply mspecL_bind; [eapply (free_L B raw_malloc raw_free get_so set_so own Hdf Hperm)|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
    + cbn -[run_callsF MAX_INPUT].
      eapply mspecL_bind.
      { eapply mspecL_conseq; [apply (RC X0 payload (Z.to_nat (Z.land cfg 3 + 1)) 0%nat 0)| |intros r s mo H; exact H].
        - lia. - exact HX2. - lia. - exact Hc. - reflexivity.
        - intros s mo H. apply IN. exact H. }
      intros rc. apply mspecL_pure. intros _.
      eapply (mspecL_bind B _ _ _ (fun _ => @lownL St ptr own _ _ X0)); [apply mspecL_ret; intros s mo H; exact H|].
      intros u. apply mspecL_ret. intros s mo H. eapply OUT. exact H.
Qed.
