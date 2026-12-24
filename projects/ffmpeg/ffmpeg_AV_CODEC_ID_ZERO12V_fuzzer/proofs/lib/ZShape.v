(* SPDX-License-Identifier: MIT *)
(** VNULL's lib_shape: one harness call takes at most 5 small allocations (of at most RES_N bytes each), so it
    needs room for them (lib_room) and leaves the bound 5 small allocations further on (lib_delta).  The driver's
    bound DRB has room for 4 calls, which is all the driver makes (vnull_ROOMX), and the trace specification over this
    shape exits only with the allowed statuses (vnull_SPECX_exits_allowed). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO03 YO0p YO0j YO0m YO0n YO0o YO09 YO04 YO06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import TraceHalting ZTraceSpec.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

(** * The bound after k small allocations. *)
Definition rb_step (b : rbound) : rbound :=
RB (rb_bytes b + MMAX) (rb_cnt b + 1) (rb_hand b + 65) (rb_brk b + 2 * PGSZ).
Fixpoint rb_iter (k : nat) (b : rbound) : rbound :=
match k with O => b | S k' => rb_step (rb_iter k' b) end.
Lemma rb_le_step b : rb_le b (rb_step b).
Proof. unfold rb_le, rb_step, MMAX, PGSZ. cbn. lia. Qed.
Lemma rb_iter_le i j b : (i <= j)%nat -> rb_le (rb_iter i b) (rb_iter j b).
Proof.
intros H. induction H as [|j H IH]; [apply rb_le_refl|].
eapply rb_le_trans; [exact IH | apply rb_le_step].
Qed.
Lemma rb_iter_add i j b : rb_iter i (rb_iter j b) = rb_iter (i + j) b.
Proof. induction i as [|i IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(** The harness's allocation sizes are at most this (880 is the largest). *)
Definition RES_N : Z := 2 ^ 12.

#[global] Instance vnull_shape : lib_shape.
Proof.
refine {| LIBK := fun pl fs K => K (LL 0 fs []);
  lib_delta := fun n b => rb_iter 5 b; lib_room := fun b n => room (rb_iter 4 b) RES_N |}.
intros pl fs K K' H. apply H.
Defined.

Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
(** up to 4 calls, each from the state the previous one left, from any bound with room for 20 allocations *)
Lemma room_calls_gen : forall b n k i, (i + 5 * k <= 20)%nat -> room (rb_iter 19 b) RES_N ->
@room_calls vnull_shape n k (rb_iter i b).
Proof.
intros b n k. induction k as [|k IH]; intros i Hi HR; cbn [room_calls lib_room lib_delta vnull_shape]; [exact I|].
split.
- rewrite rb_iter_add. apply (room_mono _ (rb_iter 19 b) RES_N RES_N); [apply rb_iter_le; lia | unfold RES_N; lia | exact HR].
- rewrite rb_iter_add. apply IH; [lia | exact HR].
Qed.
Lemma room_DRB19 : room (rb_iter 19 DRB) RES_N.
Proof. vm_compute. repeat split; intros H; discriminate H. Qed.
Theorem vnull_room_calls_DRB : forall n k, (k <= 4)%nat -> @room_calls vnull_shape n k DRB.
Proof. intros n k Hk. apply (room_calls_gen DRB n k 0); [lia | exact room_DRB19]. Qed.
Theorem vnull_ROOMX : forall data, @room_calls vnull_shape (payload_len data) (calls data) DRB.
Proof.
intros data. apply vnull_room_calls_DRB. unfold calls.
pose proof (Z.mod_pos_bound (cfg_byte data) 4 ltac:(lia)). lia.
Qed.

(** the trace specification over vnull_shape: ZTraceSpec's checksum_SPECX_exits_allowed, whose shape has the same LIBK *)
Lemma vnull_iter_identity : forall pl j K fs, lib_iter (LS:=vnull_shape) pl j K fs = K fs.
Proof. intros pl j. induction j; intros; cbn [lib_iter LIBK vnull_shape ll_fs]; auto. Qed.
Lemma vnull_permitted_run : forall pl k fs, permitted_traces zallowed (run_shape (LS:=vnull_shape) pl k fs).
Proof.
intros pl [|k] fs; cbn [run_shape LIBK vnull_shape ll_fs].
- apply permitted_ex. left; reflexivity.
- apply permitted_wr. rewrite vnull_iter_identity.
  unfold run_tail. destruct k; try apply permitted_wr; apply permitted_ex; left; reflexivity.
Qed.
Lemma vnull_permitted_leafX : forall data fs r, permitted_traces zallowed (leaf_shapeX (LS:=vnull_shape) data fs r).
Proof.
intros data fs [dl a]. destruct dl; cbn [leaf_shapeX fst]; try apply zpermitted_leaf; apply vnull_permitted_run.
Qed.
Theorem vnull_SPECX_exits_allowed : forall inp, permitted_traces zallowed (SPECX (LS:=vnull_shape) inp).
Proof.
intros inp. unfold SPECX, SPECX_args.
destruct (in_argv inp) as [|a [|p [|b rest]]]; try solve [apply zpermitted_diag].
destruct (classify_open p (in_fs inp)) as [| |data].
- apply zpermitted_diag.
- apply permitted_alt2; [apply zpermitted_diag|].
  unfold SPEC_dir. apply permitted_tset. intros [b s]. destruct b; apply zpermitted_diag.
- apply permitted_alt2; [apply zpermitted_diag|].
  unfold SPECX_loaded. apply permitted_tset. apply vnull_permitted_leafX.
Qed.
End a.
