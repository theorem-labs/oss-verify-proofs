(* ANULL's lib_delta / lib_room, the return condition, repeated calls, and the ok04 form of a constant-K site. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO03 YO0p YO0j YO0m YO0n YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

(** The harness's allocation sizes are at most this (880 is the largest). *)
Definition RES_N : Z := 2 ^ 12.

(** Deliverable 2's pair: each call takes at most 5 small allocations (rb_step each), and needs room for them. *)
#[global] Instance anull_shape : lib_shape.
Proof.
refine {| LIBK := fun pl fs K => K (LL 0 fs []);
  lib_delta := fun n b => rb_iter 5 b; lib_room := fun b n => room (rb_iter 4 b) RES_N |}.
intros pl fs K K' H. apply H.
Defined.

Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

(** Deliverables 1 and 2, instantiated: from lib_pre_x's res_ok A b /\ lib_room b n, every call of a run of at most
    5 allocations of at most 2^12 bytes meets its side conditions, and the state it ends in satisfies the
    return condition res_ok A' (lib_delta n b). *)
Theorem anull_side_ok : forall n b evs A,
@lib_room anull_shape b n -> WF A -> res_ok A b ->
sizes_le RES_N evs -> (nmal evs <= 5)%nat ->
side_ok A evs (fun A' => res_ok A' (@lib_delta anull_shape n b)).
Proof.
intros n b evs A HRm HW HR HS Hk. cbn [lib_room lib_delta anull_shape] in *.
apply (side_ok_run b 4 RES_N ltac:(unfold RES_N, MMAP_THRESHOLD; lia) HRm evs A HS Hk HW HR).
Qed.

(** Deliverable 3: up to 4 calls, each from the state the previous one left, from any bound with room for 20
    allocations; in particular from the driver's DRB, so ZComplete's ROOMX holds. *)
Lemma room_calls_gen : forall b n k i, (i + 5 * k <= 20)%nat -> room (rb_iter 19 b) RES_N ->
@room_calls anull_shape n k (rb_iter i b).
Proof.
intros b n k. induction k as [|k IH]; intros i Hi HR; cbn [room_calls lib_room lib_delta anull_shape]; [exact I|].
split.
- rewrite rb_iter_add. apply (room_mono _ (rb_iter 19 b) RES_N RES_N); [apply rb_iter_le; lia | unfold RES_N; lia | exact HR].
- rewrite rb_iter_add. apply IH; [lia | exact HR].
Qed.
Lemma room_DRB19 : room (rb_iter 19 DRB) RES_N.
Proof. vm_compute. repeat split; intros H; discriminate H. Qed.
Theorem anull_room_calls_DRB : forall n k, (k <= 4)%nat -> @room_calls anull_shape n k DRB.
Proof. intros n k Hk. apply (room_calls_gen DRB n k 0); [lia | exact room_DRB19]. Qed.
Theorem anull_ROOMX : forall data, @room_calls anull_shape (payload_len data) (calls data) DRB.
Proof.
intros data. apply anull_room_calls_DRB. unfold calls.
pose proof (Z.mod_pos_bound (cfg_byte data) 4 ltac:(lia)). lia.
Qed.
Theorem anull_rb_calls : forall n k, (k <= 4)%nat -> rb_le (@rb_calls anull_shape n k DRB) (rb_iter 20 DRB).
Proof.
intros n k Hk. assert (E : forall j b, @rb_calls anull_shape n j b = rb_iter (5 * j) b).
{ intros j. induction j as [|j IH]; intros b; cbn [rb_calls lib_delta anull_shape]; [reflexivity|].
  rewrite IH, rb_iter_add. f_equal. lia. }
rewrite E. apply rb_iter_le. lia.
Qed.

(** For the driver: the ok04 form of a site with one trace set T for every granted result. mreal_SR04 keeps only
    granted paths (cpath04), on which malloc never returns NULL (malloc_cpath04_some), so no NULL branch has to be
    run, and neither gtree nor jinv is needed. *)
Theorem mreal_const04 {R} segs : forall (t : itree astate R) c (Q : R -> config -> Prop) (T : TSet),
mreal segs c t Q -> safe t -> ok04 mgrant t ->
(forall r c' tr, cpath04 t tr r -> Q r c' -> realizes segs c' T) ->
realizes segs c T.
Proof.
intros t c Q T H Hs Ho HK. eapply SR_realizes; [exact (mreal_SR04 segs t c Q H Hs Ho)|].
intros c' (r & tr & Hp & HQ). exact (HK r c' tr Hp HQ).
Qed.
End a.

Print Assumptions anull_side_ok.
Print Assumptions anull_ROOMX.
Print Assumptions anull_rb_calls.
Print Assumptions mreal_const04.
Print Assumptions gtree_free_any.
