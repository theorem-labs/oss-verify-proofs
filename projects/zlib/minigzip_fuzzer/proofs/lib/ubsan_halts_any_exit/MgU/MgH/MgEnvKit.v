(** * MgH.MgEnvKit — moving blocks between a call's own allocations and its caller's blocks at the W env
    (       , minigzip S2 harness walk, 2026-11-03)

    The harness holds a gz handle's allocations and a FILE block at once, but each callee owns only its own: the
    gz layer the handle's, musl's stdio the FILE's.  At such a call the other allocations are handed to the callee
    as its caller's blocks ([cl_add O c]); the env is the same heap list ([genvW_split]), the callee's frame keeps
    more ([gframeW_add] gives back the caller's frame), and the caller's memory is still the caller's
    ([gclientW_add]). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The caller [c] with the allocations [O] added to its blocks. *)
Definition cl_add (O : list (gptr * Z)) (c : gcl) : gcl := mkGCl (oblocks O ++ cl_LB c) (cl_B c).

Lemma oblocks_app : forall O1 O2, oblocks (O1 ++ O2) = oblocks O1 ++ oblocks O2.
Proof. intros O1 O2. unfold oblocks. apply map_app. Qed.

Lemma genv_split : forall c s m O1 O2 sp tp lo,
  genv c s m (O1 ++ O2) sp tp lo <-> genv (cl_add O2 c) s m O1 sp tp lo.
Proof.
  intros c s m O1 O2 sp tp lo. unfold genv, cl_add. cbn [cl_LB cl_B].
  rewrite oblocks_app, <- app_assoc. tauto.
Qed.

Lemma genvW_split : forall c s m O1 O2 sp tp lo,
  genvW c s m (O1 ++ O2) sp tp lo <-> genvW (cl_add O2 c) s m O1 sp tp lo.
Proof.
  intros c s m O1 O2 sp tp lo. rewrite !genvW_genv. rewrite genv_split. tauto.
Qed.

Lemma in_block_app_r : forall LB1 LB2 a, in_block LB2 a -> in_block (LB1 ++ LB2) a.
Proof.
  intros LB1 LB2 a (b & Hin & Hr). exists b. split; [apply in_or_app; right; exact Hin| exact Hr].
Qed.

Lemma gkept_add : forall O c sp a, gkept c sp a -> gkept (cl_add O c) sp a.
Proof.
  intros O c sp a [H|[H|H]]; [left; exact H| right; left| right; right; exact H].
  unfold cl_add. cbn [cl_LB]. apply in_block_app_r. exact H.
Qed.

Lemma gframe_add : forall O c s s' m m' sp X, gframe (cl_add O c) s s' m m' sp X -> gframe c s s' m m' sp X.
Proof.
  intros O c s s' m m' sp X (Hk & H2 & H3 & H4). split; [| exact (conj H2 (conj H3 H4))].
  intros a Ha Hkept Hout. exact (Hk a Ha (gkept_add O c _ a Hkept) Hout).
Qed.

Lemma gframeW_add : forall O c s s' m m' sp X, gframeW (cl_add O c) s s' m m' sp X -> gframeW c s s' m m' sp X.
Proof.
  intros O c s s' m m' sp X H. apply gframeW_gframe in H. apply gframeW_gframe.
  destruct H as [H1 H2]. split; [exact (gframe_add O c _ _ m m' sp X H1)| exact H2].
Qed.

Lemma gclient_add : forall O c s sp A n, gclient c s sp A n -> gclient (cl_add O c) s sp A n.
Proof.
  intros O c s sp A n [H|[(b & Hin & H1 & H2)|H]]; [left; exact H| right; left| right; right; exact H].
  exists b. unfold cl_add. cbn [cl_LB]. split; [apply in_or_app; right; exact Hin| split; assumption].
Qed.

Lemma gclientW_add : forall O c s sp A n, gclientW c s sp A n -> gclientW (cl_add O c) s sp A n.
Proof.
  intros O c s sp A n H. apply gclientW_gclient in H. apply gclientW_gclient.
  destruct H as [H1 H2]. split; [exact (gclient_add O c s sp A n H1)| exact H2].
Qed.

(** A callee's frame at its lower [sp'] is its caller's at [sp]: what the callee may change ([X]) is, outside the
    caller's own interval list [X0], free stack of the caller ([lo, sp)). *)
Lemma gframe_up : forall c s0 m0 O sp tp lo s s' m m' sp' X X0,
  genv c s0 m0 O sp tp lo -> gframe c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X0 x -> (x < lo \/ bv_unsigned sp <= x) -> outside X x) ->
  gframe c s s' m m' sp X0.
Proof.
  intros c s0 m0 O sp tp lo s s' m m' sp' X X0 E (Hk & H2 & H3 & H4) Hsp HX.
  split; [| exact (conj H2 (conj H3 H4))].
  intros a Ha Hkept Hout. apply Hk; [exact Ha | | ].
  - destruct Hkept as [H|[H|H]]; [left; lia| right; left; exact H| right; right; exact H].
  - apply HX; [exact Hout|].
    destruct (Z.ltb_spec0 a (bv_unsigned sp)) as [Hlt|Hge]; [left| right; lia].
    exact (gkept_below c s0 m0 O sp tp lo a E Hkept Hlt).
Qed.

Lemma gframeW_up : forall c s0 m0 O sp tp lo s s' m m' sp' X X0,
  genvW c s0 m0 O sp tp lo -> gframeW c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X0 x -> (x < lo \/ bv_unsigned sp <= x) -> outside X x) ->
  gframeW c s s' m m' sp X0.
Proof.
  intros c s0 m0 O sp tp lo s s' m m' sp' X X0 E H Hsp HX.
  apply genvW_genv in E. apply gframeW_gframe in H. apply gframeW_gframe.
  destruct H as [H1 H2]. split; [| exact H2].
  exact (gframe_up c (gclean s0) m0 O sp tp lo _ _ m m' sp' X X0 (proj1 E) H1 Hsp HX).
Qed.

(** [genvW] reads only the process part of the state. *)
Lemma genvW_p : forall c s s' m O sp tp lo, gs_p s' = gs_p s -> genvW c s m O sp tp lo -> genvW c s' m O sp tp lo.
Proof.
  intros c s s' m O sp tp lo Ep H. apply genvW_genv in H. apply genvW_genv. destruct H as [H L]. split; [| exact L].
  unfold genv in *. rewrite !gclean_p in *. rewrite Ep.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
          (conj H12 (conj (gfd_ok_gclean s') H14))))))))))))).
Qed.

(** The env's numeric facts. *)
Lemma genvW_nums : forall c s m O sp tp lo, genvW c s m O sp tp lo ->
  GLOBALS_TOP <= lo /\ alloc_ceiling <= lo /\ lo <= bv_unsigned sp /\ bv_unsigned sp <= cl_B c /\ cl_B c < 2 ^ 62
  /\ bv_unsigned sp <= 2 ^ 47 /\ tp = Z_to_bv 64 RATP.
Proof.
  intros c s m O sp tp lo H. apply genvW_genv in H. destruct H as [H _].
  destruct H as (_ & _ & _ & H4 & H5 & _ & H7 & H8 & H9 & _ & H11 & _ & _ & H14).
  repeat split; assumption.
Qed.

End WithCeiling.
