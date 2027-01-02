(** * Mg3.MgWInit — the allocations keep the ghost's files, and deflateInit2's state (       , minigzip S3,
      2026-11-03)

    [gq s0 s]: [s] has [s0]'s fd table and file system.  malloc, free, fresh bytes ([lift] runs on the program part
    only, [mpick] changes nothing) and gz_error keep it.  [gd_init2_gq]: deflateInit2 (GzW/DInstance's
    [gd_init2_of]) keeps it, and its state is [DInit2c.dinitG2_of G cs0 lv st] for some junk [G], at checked
    arguments: G12's and J2's form of the initial state. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgS5Sess.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition gq (s0 s : GSt) : Prop := gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0.

Lemma gq_refl : forall s, gq s s. Proof. intros s. split; reflexivity. Qed.

Lemma wfile_gq : forall s0 s fd p file, gq s0 s -> wfile s0 fd p file -> wfile s fd p file.
Proof. intros s0 s fd p file [E1 E2] (G & F & L). unfold wfile, gfd in *. rewrite E1, E2. exact (conj G (conj F L)). Qed.

Lemma wfile_w_gq : forall s0 s fd p, gq s0 s -> wfile_w s0 fd p -> wfile_w s fd p.
Proof. intros s0 s fd p [E1 E2] (o & dt & G & F). exists o, dt. unfold gfd in *. rewrite E1, E2. exact (conj G F). Qed.

Section GQ.
Context {CE__ : Ceiling}.
Variable s0 : GSt.

Lemma lift_gq : forall {A} (c : @M PState A), SALL (gq s0) (lift c) (fun _ => gq s0).
Proof.
  intros A c s Hs. unfold lift, ebind. eapply all_ret_bind; [apply all_ret_true|].
  intros [|[a ps]] _; cbn; [exact I| exact Hs].
Qed.

Lemma mpick_gq : forall n, SALL (gq s0) (mpick n) (fun _ => gq s0).
Proof. intros n. apply SALL_pick. intros s bs Hs. exact Hs. Qed.

Lemma ret_gq : forall {A} (a : A), SALL (gq s0) (mret a) (fun _ => gq s0).
Proof. intros A a. apply SALL_ret. intros s Hs. exact Hs. Qed.

Lemma g_malloc_gq : forall n, SALL (gq s0) (g_malloc n) (fun _ => gq s0).
Proof.
  intros n. unfold g_malloc. eapply SALL_bind; [apply lift_gq|]. intros [b|].
  - unfold pick_z. eapply SALL_bind; [eapply SALL_bind; [apply mpick_gq| intros; apply ret_gq]|].
    intros a. apply ret_gq.
  - apply ret_gq.
Qed.

Lemma g_free_gq : forall o, SALL (gq s0) (g_free o) (fun _ => gq s0).
Proof. intros [p|]; unfold g_free; [apply lift_gq| apply ret_gq]. Qed.

Lemma g_fresh_gq : forall p n, 0 <= n ->
  SALL (gq s0) (g_fresh p n) (fun r s => gq s0 s /\ zlen r = n /\ bytes_ok r).
Proof.
  intros p n Hn. unfold g_fresh.
  eapply SALL_bind with (Q := fun bs s => gq s0 s /\ length bs = Z.to_nat n).
  { apply SALL_pick. intros s bs Hs. split; [exact Hs| apply fit_length]. }
  intros bs. apply SALL_ret.
  intros s [Hs Hl]. split; [exact Hs|]. split.
  - unfold zlen. rewrite length_map, Hl. lia.
  - unfold bytes_ok. rewrite Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & _).
    unfold byte_of. split; apply Z.mod_pos_bound; lia.
Qed.

Lemma g_fresh_gq' : forall p n, SALL (gq s0) (g_fresh p n) (fun _ => gq s0).
Proof.
  intros p n. unfold g_fresh. eapply SALL_bind; [apply mpick_gq|]. intros bs. apply ret_gq.
Qed.

(** deflateInit2 at the instance. *)
Theorem gd_init2_gq : forall level st,
  SALL (gq s0) (gd_init2_of g_malloc g_free g_fresh level st)
    (fun r s => gq s0 s /\ forall d, r = inl d ->
       exists G, dd_x d = dinitG2_of G cs0 (if level =? Z_DEFAULT_COMPRESSION then 6 else level) st
                 /\ 0 <= (if level =? Z_DEFAULT_COMPRESSION then 6 else level) <= 9 /\ 0 <= st <= Z_FIXED).
Proof.
  intros level st. unfold gd_init2_of. cbv zeta.
  set (lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level).
  destruct ((lv <? 0) || (9 <? lv) || (st <? 0) || (Z_FIXED <? st)) eqn:Ebad.
  { apply SALL_ret. intros s Hs. split; [exact Hs| intros d E; discriminate E]. }
  assert (Hok : 0 <= lv <= 9 /\ 0 <= st <= Z_FIXED).
  { rewrite !orb_false_iff in Ebad. destruct Ebad as [[[E1 E2] E3] E4].
    apply Z.ltb_ge in E1, E2, E3, E4. lia. }
  assert (FAIL : forall (A : Type) (m : @M GSt A) (k : A -> @M GSt (dstate gptr + Z)),
            SALL (gq s0) m (fun a => gq s0) ->
            (forall a, SALL (gq s0) (k a) (fun r s => gq s0 s /\ forall d, r = inl d ->
               exists G, dd_x d = dinitG2_of G cs0 lv st /\ 0 <= lv <= 9 /\ 0 <= st <= Z_FIXED)) ->
            SALL (gq s0) (mbind m k) (fun r s => gq s0 s /\ forall d, r = inl d ->
               exists G, dd_x d = dinitG2_of G cs0 lv st /\ 0 <= lv <= 9 /\ 0 <= st <= Z_FIXED)).
  { intros A m k Hm Hk. eapply SALL_bind; [exact Hm| exact Hk]. }
  eapply FAIL; [apply g_malloc_gq|]. intros [p0|].
  2:{ apply SALL_ret. intros s Hs. split; [exact Hs| intros d E; discriminate E]. }
  eapply FAIL; [apply g_fresh_gq'|]. intros j0.
  eapply FAIL; [apply g_malloc_gq|]. intros rw.
  eapply FAIL; [destruct rw; [apply g_fresh_gq'| apply ret_gq]|]. intros jw.
  eapply FAIL; [apply g_malloc_gq|]. intros rp.
  eapply FAIL; [destruct rp; [apply g_fresh_gq'| apply ret_gq]|]. intros jp.
  eapply FAIL; [apply g_malloc_gq|]. intros rh.
  eapply FAIL; [destruct rh; [apply g_fresh_gq'| apply ret_gq]|]. intros jh.
  eapply FAIL; [apply g_malloc_gq|]. intros rb.
  eapply FAIL; [destruct rb; [apply g_fresh_gq'| apply ret_gq]|]. intros jb.
  destruct rw as [pw|]; destruct rp as [pp|]; destruct rh as [ph|]; destruct rb as [pb|]; cbv beta iota.
  1:{ apply SALL_ret. intros s Hs. split; [exact Hs|]. intros d E. injection E as <-. cbn [dd_x].
      eexists. split; [reflexivity| exact Hok]. }
  all: apply FAIL; [cbn [ofree]; first [apply g_free_gq | apply ret_gq] | intros []].
  all: apply FAIL; [cbn [ofree]; first [apply g_free_gq | apply ret_gq] | intros []].
  all: apply FAIL; [cbn [ofree]; first [apply g_free_gq | apply ret_gq] | intros []].
  all: apply FAIL; [cbn [ofree]; first [apply g_free_gq | apply ret_gq] | intros []].
  all: apply FAIL; [first [apply g_free_gq | apply ret_gq] | intros []].
  all: apply SALL_ret; intros s Hs; split; [exact Hs| intros d E; discriminate E].
Qed.

End GQ.
