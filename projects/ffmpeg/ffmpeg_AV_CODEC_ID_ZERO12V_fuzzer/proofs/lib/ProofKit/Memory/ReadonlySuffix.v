(* SPDX-License-Identifier: MIT *)
(* Native segment lookup is prefix-first. Readonly suffixes preserve writable
   views everywhere and preserve memory/access frames in both directions.
   No allocator, syscall or execution contract is asserted. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Memory Require Import Frame Overlay.
Import ListNotations.
Open Scope Z_scope.

(* Exact core-only body of Common.PropExec.seg_rom; clients using that
   name bridge by conversion, without requiring Common in this module. *)
Definition segment_byte (segs : list Segment) (a : word) : option byte :=
  match memory_read segs a 1 with Some (b :: _) => Some b | _ => None end.

Lemma find_segment_append_hit : forall segs extra addr n s,
find_segment segs addr n = Some s ->
find_segment (segs ++ extra) addr n = Some s.
Proof.
induction segs as [|h t IH]; intros extra addr n s H; [discriminate|].
cbn [find_segment app] in H |- *.
destruct (Z.leb (Z.of_N (seg_base h)) addr && Z.leb (addr+n) (Z.of_N (seg_base h)+Z.of_N (seg_size h)));
[exact H|apply IH; exact H].
Qed.
Lemma find_segment_append_miss : forall segs extra addr n,
find_segment segs addr n = None ->
find_segment (segs ++ extra) addr n = find_segment extra addr n.
Proof.
induction segs as [|h t IH]; intros extra addr n H; [reflexivity|].
cbn [app find_segment] in H |- *.
destruct (Z.leb (Z.of_N (seg_base h)) addr && Z.leb (addr+n) (Z.of_N (seg_base h)+Z.of_N (seg_size h)));
[discriminate|apply IH; exact H].
Qed.
Lemma find_segment_member : forall segs addr n s,
find_segment segs addr n = Some s -> In s segs.
Proof.
induction segs as [|h t IH]; intros addr n s H; [discriminate|].
cbn [find_segment] in H.
destruct (Z.leb (Z.of_N (seg_base h)) addr && Z.leb (addr+n) (Z.of_N (seg_base h)+Z.of_N (seg_size h))).
- inversion H; subst; left; reflexivity.
- right; eapply IH; exact H.
Qed.
Definition readonly_segments (segs : list Segment) : Prop :=
  forall s, In s segs -> seg_writable s = false.
Theorem readonly_suffix_wview : forall segs suffix,
readonly_segments suffix ->
forall m a, wview (segs ++ suffix) m a = wview segs m a.
Proof.
intros segs suffix Hro m a. unfold wview.
destruct (m a); [reflexivity|].
destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:Hf.
- rewrite (find_segment_append_hit _ _ _ _ _ Hf). reflexivity.
- rewrite (find_segment_append_miss _ _ _ _ Hf).
  destruct (find_segment suffix (bv_unsigned a) 1) as [s|] eqn:Hg; [|reflexivity].
  rewrite (Hro s (find_segment_member _ _ _ _ Hg)). reflexivity.
Qed.
Lemma seg_rom_append_success : forall segs suffix a b,
segment_byte segs a = Some b -> segment_byte (segs ++ suffix) a = Some b.
Proof.
intros segs suffix a b H. unfold segment_byte, memory_read in H |- *.
destruct (find_segment segs (bv_unsigned a) (Z.of_N 1)) as [s|] eqn:Hf; [|discriminate].
rewrite (find_segment_append_hit _ _ _ _ _ Hf). exact H.
Qed.
Definition observed_byte (segs : list Segment) (m : word -> option byte) (a : word) : option byte :=
  overlay_byte m (segment_byte segs) a.
Definition writable_byte (segs : list Segment) (m : word -> option byte) (a : word) : Prop :=
  wview segs m a <> None.
Definition prefix_dominates (segs : list Segment) (m : word -> option byte) (a : word) : Prop :=
  raw_present m a \/ exists b, segment_byte segs a = Some b.
Lemma observed_suffix_prefix : forall segs suffix m a,
prefix_dominates segs m a ->
observed_byte (segs ++ suffix) m a = observed_byte segs m a.
Proof.
intros segs suffix m a [Hp|[b Hb]].
- unfold observed_byte. apply overlay_fallback_irrelevant. exact Hp.
- unfold observed_byte, overlay_byte. destruct (m a); [reflexivity|].
  rewrite Hb, (seg_rom_append_success _ _ _ _ Hb). reflexivity.
Qed.
Lemma segment_byte_append_hit : forall segs suffix a s,
find_segment segs (bv_unsigned a) 1 = Some s ->
segment_byte (segs ++ suffix) a = segment_byte segs a.
Proof.
intros segs suffix a s H. unfold segment_byte, memory_read.
change (Z.of_N 1) with 1%Z.
rewrite (find_segment_append_hit _ _ _ _ _ H), H. reflexivity.
Qed.
Lemma wview_of_segment_miss : forall segs m a,
find_segment segs (bv_unsigned a) 1 = None -> wview segs m a = m a.
Proof.
intros segs m a H. unfold wview. destruct (m a); [reflexivity|].
rewrite H. reflexivity.
Qed.
Theorem observed_suffix_equal_forward : forall segs suffix before after a,
observed_byte segs before a = observed_byte segs after a ->
observed_byte (segs ++ suffix) before a = observed_byte (segs ++ suffix) after a.
Proof.
intros segs suffix before after a Heq. unfold observed_byte in *.
eapply overlay_eq_fallback_extension; [|exact Heq].
intros b Hb. apply seg_rom_append_success. exact Hb.
Qed.
Theorem readonly_suffix_frame_on_forward {Address : Type} :
forall (address : Address -> word) segs suffix domain footprint before after,
readonly_segments suffix ->
frame_on (fun m a => observed_byte segs m (address a))
  (fun m a => writable_byte segs m (address a)) domain footprint before after ->
frame_on (fun m a => observed_byte (segs ++ suffix) m (address a))
  (fun m a => writable_byte (segs ++ suffix) m (address a)) domain footprint before after.
Proof.
intros address segs suffix domain footprint before after Hro Hframe a HD HF.
destruct (Hframe a HD HF) as [HR HW]. split.
- apply observed_suffix_equal_forward. exact HR.
- unfold writable_byte in *. rewrite !readonly_suffix_wview by exact Hro. exact HW.
Qed.
Theorem readonly_suffix_observed_equal_backward : forall segs suffix before after a,
readonly_segments suffix ->
observed_byte (segs ++ suffix) before a = observed_byte (segs ++ suffix) after a ->
(writable_byte (segs ++ suffix) before a <-> writable_byte (segs ++ suffix) after a) ->
observed_byte segs before a = observed_byte segs after a.
Proof.
intros segs suffix before after a Hro HR HW.
destruct (find_segment segs (bv_unsigned a) 1) as [s|] eqn:Hfind.
- unfold observed_byte, overlay_byte in HR |- *.
  rewrite (segment_byte_append_hit _ _ _ _ Hfind) in HR. exact HR.
- assert (Hrom : segment_byte segs a = None).
  { unfold segment_byte, memory_read. change (Z.of_N 1) with 1%Z. rewrite Hfind. reflexivity. }
  unfold writable_byte in HW.
  rewrite !readonly_suffix_wview in HW by exact Hro.
  rewrite !wview_of_segment_miss in HW by exact Hfind.
  unfold observed_byte, overlay_byte in HR |- *. rewrite Hrom.
  destruct (before a) eqn:Hbefore, (after a) eqn:Hafter;
    try exact HR; try reflexivity.
  + exfalso. exact ((proj1 HW ltac:(discriminate)) eq_refl).
  + exfalso. exact ((proj2 HW ltac:(discriminate)) eq_refl).
Qed.
Theorem readonly_suffix_frame_on_backward {Address : Type} :
forall (address : Address -> word) segs suffix domain footprint before after,
readonly_segments suffix ->
frame_on (fun m a => observed_byte (segs ++ suffix) m (address a))
  (fun m a => writable_byte (segs ++ suffix) m (address a)) domain footprint before after ->
frame_on (fun m a => observed_byte segs m (address a))
  (fun m a => writable_byte segs m (address a)) domain footprint before after.
Proof.
intros address segs suffix domain footprint before after Hro Hframe a HD HF.
destruct (Hframe a HD HF) as [HR HW]. split.
- eapply (readonly_suffix_observed_equal_backward segs suffix after before (address a));
    [exact Hro|exact HR|symmetry; exact HW].
- unfold writable_byte in HW |- *. rewrite !readonly_suffix_wview in HW by exact Hro. exact HW.
Qed.
Theorem readonly_suffix_frame_on_iff {Address : Type} :
forall (address : Address -> word) segs suffix domain footprint before after,
readonly_segments suffix ->
(frame_on (fun m a => observed_byte segs m (address a))
  (fun m a => writable_byte segs m (address a)) domain footprint before after <->
frame_on (fun m a => observed_byte (segs ++ suffix) m (address a))
  (fun m a => writable_byte (segs ++ suffix) m (address a)) domain footprint before after).
Proof.
intros. split; [apply readonly_suffix_frame_on_forward|apply readonly_suffix_frame_on_backward]; assumption.
Qed.
Theorem readonly_suffix_frame_on {Address : Type} :
forall (address : Address -> word) segs suffix domain footprint before after,
readonly_segments suffix ->
(forall a, domain a -> ~ footprint a -> prefix_dominates segs before (address a)) ->
(forall a, domain a -> ~ footprint a -> prefix_dominates segs after (address a)) ->
frame_on (fun m a => observed_byte segs m (address a))
  (fun m a => writable_byte segs m (address a)) domain footprint before after ->
frame_on (fun m a => observed_byte (segs ++ suffix) m (address a))
  (fun m a => writable_byte (segs ++ suffix) m (address a)) domain footprint before after.
Proof.
intros address segs suffix domain footprint before after Hro Hb Ha Hframe.
apply readonly_suffix_frame_on_forward; assumption.
Qed.
Definition readonly_suffix_checked :=
(@readonly_suffix_wview, @seg_rom_append_success,
 @observed_suffix_prefix, @readonly_suffix_frame_on,
 @observed_suffix_equal_forward, @readonly_suffix_frame_on_forward,
 @readonly_suffix_frame_on_backward, @readonly_suffix_frame_on_iff).
