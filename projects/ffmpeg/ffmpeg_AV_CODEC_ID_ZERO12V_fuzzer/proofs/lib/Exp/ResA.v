(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0o.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0o.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0o.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO0o.v: its malloc_leaf04_res and free_leaf04_keep, renamed malloc_cpath_res and free_cpath_keep and restated for every path. *)
(* Allocator resource side conditions for the VNULL harness run.
   Per call: what malloc_site / pm_site / free_site / malloc_SR_res need about the allocator state,
   discharged along a run of allocate/free events from the harness entry's res_ok. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Export ZShape.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

(** * free never makes a fallible request, so its grant tree holds in every state. *)
Lemma GT_free_any p s : GT TT (free p s).
Proof.
unfold free. destruct p as [p|]; [|apply GT_ret; exact I].
repeat (tstep || (apply GT_TT_presK; apply k_nontrivial_free)).
Qed.
Corollary gtree_free_any p s : gtree mgrant (free p s).
Proof. exact (GT_gtree _ _ (GT_free_any p s)). Qed.

(** * Leaves on every path (cpath), not only on granted ones (cpath04). *)
Lemma malloc_cpath_res s b n tr r s' : WF s -> res_ok s b -> room b n ->
cpath (malloc n s) tr (r, s') -> res_ok s' (rb_malloc b n).
Proof.
intros HW HR HRm Hp. pose proof (room_size n b HRm) as [Ho Hn].
pose proof (OK4_malloc n s (malloc_reqs_ok s n HW ltac:(lia)) (proj1 HR) ltac:(lia) (res_room s b n HR HRm)) as [_ HL].
pose proof (leaves_cpath _ _ _ _ HL Hp) as HP. unfold MPost in HP. cbn [snd] in HP.
destruct HR as (_ & B1 & B2 & B3 & B4). destruct HP as (II' & P1 & P2 & P3 & P4 & P5).
unfold res_ok, rb_malloc. cbn. repeat split; try exact II'; try lia. all: apply II'.
Qed.
Lemma free_cpath_keep s b p n tr u s' : WF s -> In (p, n) (user_blocks s) -> res_ok s b ->
cpath (free (Some p) s) tr (u, s') -> res_ok s' b.
Proof.
intros HW Hin HR Hp. pose proof (free_reqs_ok s p n HW Hin) as RQ.
pose proof (OK4_free (Some p) s RQ (proj1 HR)) as [_ HL].
pose proof (leaves_cpath _ _ _ _ HL Hp) as HP. unfold FPost in HP. cbn [snd] in HP.
destruct HR as (_ & B1 & B2 & B3 & B4). destruct HP as (II' & P1 & P2 & P3 & P4 & P5 & _).
unfold res_ok. repeat split; try exact II'; try lia. all: apply II'.
Qed.

(** * The bound after k small allocations. *)
Lemma rb_malloc_small b n : n < MMAP_THRESHOLD -> rb_malloc b n = rb_step b.
Proof.
intros H. unfold rb_malloc, rb_step, mdelta. destruct (MMAP_THRESHOLD <=? n) eqn:E; [apply Z.leb_le in E; lia | reflexivity].
Qed.
(** * A run: allocations, block frees and NULL frees. *)
Inductive aev := AMalloc (n : Z) | AFree (p : sptr) | AFreeNull.
Fixpoint nmal (evs : list aev) : nat :=
match evs with
| [] => O
| AMalloc _ :: e => S (nmal e)
| _ :: e => nmal e
end.
Definition sizes_le (N : Z) (evs : list aev) : Prop :=
forall n, In (AMalloc n) evs -> 0 <= n <= N.

(** What every call of the run needs, and the final condition [Fin] on the state the run ends in.
    After a call, the site lemma hands the next state A' with WF A' and the path it came by. *)
Fixpoint side_ok (A : astate) (evs : list aev) (Fin : astate -> Prop) : Prop :=
match evs with
| [] => Fin A
| AMalloc n :: e =>
    ok04 mgrant (malloc n A) /\ safe (malloc n A) /\ reqs_ok (malloc n A) /\
    size_overflows n = false /\ 0 <= n < 2 ^ 62 /\
    (forall tr r A', cpath (malloc n A) tr (r, A') -> WF A' -> side_ok A' e Fin)
| AFree p :: e =>
    forall n, In (p, n) (user_blocks A) ->
    gtree mgrant (free (Some p) A) /\ safe (free (Some p) A) /\ reqs_ok (free (Some p) A) /\
    ok04 mgrant (free (Some p) A) /\
    (forall tr u A', cpath (free (Some p) A) tr (u, A') -> WF A' -> side_ok A' e Fin)
| AFreeNull :: e => gtree mgrant (free None A) /\ side_ok A e Fin
end.

Section run.
Variable b0 : rbound.
Variable k : nat.
Variable N : Z.
Hypothesis HN : N < MMAP_THRESHOLD.
Hypothesis ROOM : room (rb_iter k b0) N.

Lemma side_ok_gen : forall evs j A, sizes_le N evs -> (j + nmal evs <= S k)%nat ->
WF A -> res_ok A (rb_iter j b0) ->
side_ok A evs (fun A' => res_ok A' (rb_iter (j + nmal evs) b0)).
Proof.
induction evs as [|ev evs IH]; intros j A HS Hj HW HR.
- cbn. rewrite Nat.add_0_r. exact HR.
- destruct ev as [n|p|].
  + cbn [nmal] in Hj |- *.
    assert (Hn : 0 <= n <= N) by (apply HS; left; reflexivity).
    assert (HRm : room (rb_iter j b0) n).
    { apply (room_mono _ (rb_iter k b0) n N); [apply rb_iter_le; lia | exact Hn | exact ROOM]. }
    pose proof (room_size n _ HRm) as [Ho Hn62].
    split; [exact (malloc_ok04_res A _ n HW HR HRm)|].
    split; [apply malloc_safe; [exact HW | lia]|].
    split; [apply malloc_reqs_ok; [exact HW | lia]|].
    split; [exact Ho|]. split; [exact Hn62|].
    intros tr r A' Hp HW'.
    pose proof (malloc_cpath_res A _ n tr r A' HW HR HRm Hp) as HR'.
    rewrite rb_malloc_small in HR' by lia. change (rb_step (rb_iter j b0)) with (rb_iter (S j) b0) in HR'.
    replace (j + S (nmal evs))%nat with (S j + nmal evs)%nat by lia.
    apply IH; [intros m Hm; apply HS; right; exact Hm | lia | exact HW' | exact HR'].
  + cbn [nmal] in Hj |- *. intros n Hin.
    split; [apply gtree_free_any|].
    split; [eapply free_safe; [exact HW | exact Hin]|].
    split; [eapply free_reqs_ok; [exact HW | exact Hin]|].
    split; [eapply free_ok04_res; [eapply free_reqs_ok; [exact HW | exact Hin] | exact HR]|].
    intros tr u A' Hp HW'.
    apply IH; [intros m Hm; apply HS; right; exact Hm | lia | exact HW' |].
    eapply free_cpath_keep; [exact HW | exact Hin | exact HR | exact Hp].
  + cbn [nmal] in Hj |- *. split; [apply gtree_free_any|].
    apply IH; [intros m Hm; apply HS; right; exact Hm | lia | exact HW | exact HR].
Qed.

(** Deliverable 1: from the entry's res_ok, every call of a run with at most k+1 allocations of at most N bytes
    meets its side conditions, and the run ends within rb_iter (nmal evs) b0, hence within rb_iter (S k) b0. *)
Theorem side_ok_run : forall evs A, sizes_le N evs -> (nmal evs <= S k)%nat ->
WF A -> res_ok A b0 -> side_ok A evs (fun A' => res_ok A' (rb_iter (S k) b0)).
Proof.
intros evs A HS Hk HW HR.
assert (G : forall evs A (F F' : astate -> Prop), (forall s, F s -> F' s) -> side_ok A evs F -> side_ok A evs F').
{ clear. induction evs as [|[n|p|] evs IH]; intros A F F' HF H; cbn in H |- *.
  - apply HF, H.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat (split; [assumption|]). intros tr r A' Hp HW'. eapply IH; [exact HF | exact (H6 tr r A' Hp HW')].
  - intros n Hin. destruct (H n Hin) as (H1 & H2 & H3 & H4 & H6). repeat (split; [assumption|]). intros tr u A' Hp HW'. eapply IH; [exact HF | exact (H6 tr u A' Hp HW')].
  - destruct H as [H1 H2]. split; [exact H1|]. eapply IH; [exact HF | exact H2]. }
eapply G; [|apply (side_ok_gen evs 0 A HS ltac:(lia) HW HR)].
intros s Hs. eapply res_ok_mono; [apply rb_iter_le; exact Hk | exact Hs].
Qed.
End run.
End a.
