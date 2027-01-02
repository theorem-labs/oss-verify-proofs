(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtTrunc — the harness model never reads past byte 2^63 - 1 of its file, so FS_LEN can be replaced by
      FS_BYTES (pc-inflate,           ;           s2, unit-d's wiring price). NEW.

    In file mode, rtl_entry reads one file: the one the bare name in the input resolves to (RtLoop.stream_file),
    held by [rt_fs] as [fs_file].  Every read either fails, because off + want passes 2^63 - 1 (RtLoop.fs_read, as
    lps answers -EINVAL), or reads below byte 2^63 - 1. Every want is at most RT_PIECE_MAX: Z.min .. RT_PIECE_MAX,
    RT_PIECE_MAX, or a decoded deflate step's piece size, which is 1 + (p - 1) mod RT_PIECE_MAX.  So:
    - [rtl_entry_trunc]: rtl_entry gives the same answer on the file and on its first 2^63 - 1 bytes;
    - [fs_len_trunc]: the cut file meets FS_LEN as soon as the file is bytes ([FS_BYTES]).
    The congruence ([Cong]) needs no invariant on the run: two file systems whose opens agree and whose reads
    agree at every want up to RT_PIECE_MAX give the same rtl_entry. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtGlueIface.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rbind_ext : forall {A B} (m m' : rres A) (f f' : A -> rres B),
  m = m' -> (forall a, f a = f' a) -> rbind m f = rbind m' f'.
Proof. intros A B m m' f f' -> H. destruct m'; cbn; auto. Qed.

(** ** 1. The congruence *)
Section Cong.
Variable zo : zops.
Variable pl : rt_plan.
Variables fs fs' : rt_fs.
Hypothesis HO : forall k, fs_open fs k = fs_open fs' k.
Hypothesis HR : forall k off want, want <= RT_PIECE_MAX -> fs_read fs k off want = fs_read fs' k off want.
Hypothesis HPL : forall k, st_in (dstep pl k) <= RT_PIECE_MAX.

Lemma expect_file_eq : forall fuel r q, expect_file zo fs fuel r q = expect_file zo fs' fuel r q.
Proof.
  induction fuel as [|fuel IH]; intros r q; cbn [expect_file]; [reflexivity|].
  destruct q as [|b q]; [reflexivity|].
  destruct (r_es zo r) as [exp off|off2 buf]; [reflexivity|].
  destruct buf as [|c buf].
  - rewrite HR by lia.
    destruct (fs_read fs' _ _ _) as [bs|]; [|reflexivity].
    destruct (rlen bs =? 0); [reflexivity|]. apply IH.
  - destruct (leqb _ _); [apply IH|reflexivity].
Qed.

Lemma expect_eq : forall fuel r q, expect zo fs fuel r q = expect zo fs' fuel r q.
Proof. intros fuel r q. unfold expect. destruct (r_es zo r); [reflexivity|]. apply expect_file_eq. Qed.

Lemma inflate_call_eq : forall fuel r, inflate_call zo pl fs fuel r = inflate_call zo pl fs' fuel r.
Proof.
  intros fuel r. unfold inflate_call. cbv zeta.
  destruct (i_call zo _ _ _ _) as [[[ret is1] used] outb].
  apply rbind_ext; [reflexivity|]. intros _.
  apply rbind_ext; [apply expect_eq|]. intros [go r2]. reflexivity.
Qed.

Lemma inflate_feed_eq : forall fuel r rest stall last,
  inflate_feed zo pl fs fuel r rest stall last = inflate_feed zo pl fs' fuel r rest stall last.
Proof.
  induction fuel as [|fuel IH]; intros r rest stall last; cbn [inflate_feed]; [reflexivity|].
  match goal with |- (match ?x with _ => _ end) = _ => destruct x as [r1 rest1] end.
  destruct (is_nil (r_iin zo r1) && is_nil rest1 && (negb last || r_end zo r1)); [reflexivity|].
  destruct (r_end zo r1); [reflexivity|].
  apply rbind_ext; [apply inflate_call_eq|]. intros [[go moved] r'].
  destruct (negb go); [reflexivity|].
  destruct (RT_STALL_MAX <? _); [reflexivity|]. apply IH.
Qed.

Lemma inflate_drain_eq : forall fuel r stall,
  inflate_drain zo pl fs fuel r stall = inflate_drain zo pl fs' fuel r stall.
Proof.
  induction fuel as [|fuel IH]; intros r stall; cbn [inflate_drain]; [reflexivity|].
  destruct (i_tout zo (r_is zo r) <? d_tin zo (r_ds zo r)); [|reflexivity].
  destruct (r_end zo r); [reflexivity|].
  apply rbind_ext; [apply inflate_call_eq|]. intros [[go moved] r'].
  destruct (negb go); [reflexivity|].
  destruct (RT_STALL_MAX <? _); [reflexivity|]. apply IH.
Qed.

Lemma dloop_eq : forall fuel r fl room stall, dloop zo pl fs fuel r fl room stall = dloop zo pl fs' fuel r fl room stall.
Proof.
  induction fuel as [|fuel IH]; intros r fl room stall; cbn [dloop]; [reflexivity|].
  destruct (d_call zo (r_ds zo r) (r_din zo r) room fl) as [[[ret ds1] used] made].
  apply rbind_ext; [reflexivity|]. intros _.
  apply rbind_ext; [apply inflate_feed_eq|]. intros [go r2].
  destruct (negb go); [reflexivity|].
  destruct (ret =? RZ_STREAM_END); [reflexivity|].
  destruct (negb (fl =? RZ_FINISH) && is_nil (r_din zo r2) && negb _); [reflexivity|].
  destruct (RT_STALL_MAX <? _); [reflexivity|]. apply IH.
Qed.

Lemma deflate_step_eq : forall fuel r p fl room,
  deflate_step zo pl fs fuel r p fl room = deflate_step zo pl fs' fuel r p fl room.
Proof.
  intros fuel r p fl room. unfold deflate_step.
  apply rbind_ext; [apply dloop_eq|]. intros [x r'].
  destruct x; try reflexivity.
  destruct (_ || _ || _); [apply inflate_drain_eq|reflexivity].
Qed.

Lemma mem_loop_eq : forall fuel r data off dk finished,
  mem_loop zo pl fs fuel r data off dk finished = mem_loop zo pl fs' fuel r data off dk finished.
Proof.
  induction fuel as [|fuel IH]; intros r data off dk finished; cbn [mem_loop]; [reflexivity|].
  destruct (off <? rlen data); [|reflexivity].
  apply rbind_ext; [apply deflate_step_eq|]. intros [? r']. apply IH.
Qed.

Lemma stream_mem_eq : forall fuel data tr, stream_mem zo pl fs fuel data tr = stream_mem zo pl fs' fuel data tr.
Proof.
  intros fuel data tr. unfold stream_mem.
  apply rbind_ext; [reflexivity|]. intros r0.
  apply rbind_ext; [apply mem_loop_eq|]. intros [[r1 dk] finished].
  apply rbind_ext.
  - destruct finished; [reflexivity|]. apply rbind_ext; [apply deflate_step_eq|]. intros [? ?]. reflexivity.
  - intros r2. reflexivity.
Qed.

Lemma file_loop_eq : forall fuel r off1 total dk,
  file_loop zo pl fs fuel r off1 total dk = file_loop zo pl fs' fuel r off1 total dk.
Proof.
  induction fuel as [|fuel IH]; intros r off1 total dk; cbn [file_loop]; [reflexivity|].
  rewrite HR by apply HPL.
  destruct (fs_read fs' _ _ _) as [bs|]; [|reflexivity].
  destruct (rlen bs =? 0).
  - apply rbind_ext; [apply deflate_step_eq|]. intros [go r2]. reflexivity.
  - apply rbind_ext; [apply deflate_step_eq|]. intros [go r2].
    destruct go; [apply IH|reflexivity].
Qed.

Lemma file_tail_eq : forall r total, file_tail zo fs r total = file_tail zo fs' r total.
Proof.
  intros r total. unfold file_tail.
  apply rbind_ext; [reflexivity|]. intros _.
  destruct (r_es zo r) as [exp off|off2 buf]; [reflexivity|].
  destruct (negb (is_nil buf)); [reflexivity|].
  rewrite HR by lia. reflexivity.
Qed.

Lemma stream_file_eq : forall fuel name tr, stream_file zo pl fs fuel name tr = stream_file zo pl fs' fuel name tr.
Proof.
  intros fuel name tr. unfold stream_file.
  destruct (_ || _ || _); [reflexivity|].
  rewrite !HO.
  destruct (negb (fs_open fs' 0%nat)); [reflexivity|].
  destruct (negb (fs_open fs' 1%nat)); [reflexivity|].
  apply rbind_ext; [reflexivity|]. intros r0.
  apply rbind_ext; [apply file_loop_eq|]. intros [[go r1] total].
  apply rbind_ext.
  - destruct go; [apply file_tail_eq|reflexivity].
  - intros [finished r2]. reflexivity.
Qed.

End Cong.

(** ** 2. Every decoded deflate step takes at most RT_PIECE_MAX bytes *)
Lemma piece_of_le : forall c max, 0 < max -> fst (piece_of c max) <= max.
Proof.
  intros c max Hm. unfold piece_of.
  destruct (rd8 c) as [s c1]. destruct (rd16 c1) as [v c2]. cbn [fst].
  pose proof (Z.mod_pos_bound (1 + Z.shiftr v (s mod 17) - 1) max Hm). lia.
Qed.

Lemma steps_of_le : forall n fl c, Forall (fun st => st_in st <= RT_PIECE_MAX) (fst (steps_of n fl c)).
Proof.
  induction n as [|n IH]; intros fl c; cbn [steps_of]; [constructor|].
  destruct (piece_of c RT_PIECE_MAX) as [i c1] eqn:Ei.
  destruct (piece_of c1 RT_PIECE_MAX) as [o c2].
  destruct (rd8 c2) as [f c3].
  destruct (steps_of n fl c3) as [rest c4] eqn:Er.
  cbn [fst]. constructor.
  - cbn [st_in]. pose proof (piece_of_le c RT_PIECE_MAX) as P. rewrite Ei in P. cbn [fst] in P.
    apply P. unfold RT_PIECE_MAX. lia.
  - specialize (IH fl c3). rewrite Er in IH. exact IH.
Qed.

Lemma plan_dstep_le : forall inp k, st_in (dstep (fst (plan_decode inp)) k) <= RT_PIECE_MAX.
Proof.
  intros inp k. unfold plan_decode.
  destruct (settings_decode inp) as [s c1].
  destruct (rd8 c1) as [m c2].
  destruct (rd8 c2) as [bd c3].
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4] eqn:Ed.
  destruct (rd8 c4) as [bi c5].
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6].
  cbn [fst]. unfold dstep. cbn [p_d p_nd].
  pose proof (steps_of_le RT_STEPS dflush_of c3) as F. rewrite Ed in F. cbn [fst] in F.
  set (j := Nat.modulo k _).
  destruct (Nat.lt_ge_cases j (length ds)) as [Hj|Hj].
  - exact (proj1 (Forall_forall _ _) F _ (nth_In ds _ Hj)).
  - rewrite nth_overflow by exact Hj. cbn [st_in]. unfold RT_PIECE_MAX. lia.
Qed.

(** ** 3. The cut *)
Definition N63 : Z := 2 ^ 63 - 1.

Definition fs_trunc (fs : rt_fs) : rt_fs :=
  mkFs (match fs_file fs with RFReg d => RFReg (firstn (Z.to_nat N63) d) | f => f end) (fs_fail fs).

Definition FS_BYTES (fs : rt_fs) : Prop := match fs_file fs with RFReg d => bytes d | _ => True end.

Lemma N63_val : N63 = 9223372036854775807.
Proof. reflexivity. Qed.

Lemma trunc_open : forall fs k, fs_open fs k = fs_open (fs_trunc fs) k.
Proof. intros fs k. unfold fs_open, fs_trunc. cbn [fs_file fs_fail]. destruct (fs_file fs); reflexivity. Qed.

Lemma trunc_read : forall fs k off want, want <= RT_PIECE_MAX ->
  fs_read fs k off want = fs_read (fs_trunc fs) k off want.
Proof.
  intros fs k off want Hw. unfold fs_read, fs_trunc. cbn [fs_file fs_fail].
  destruct (fs_fail fs k); [reflexivity|].
  destruct (2 ^ 63 - 1 <? off + want) eqn:E; [reflexivity|].
  apply Z.ltb_ge in E.
  destruct (fs_file fs) as [| |d]; try reflexivity.
  cbv beta iota. f_equal. rewrite skipn_firstn_comm, firstn_firstn. f_equal.
  symmetry. apply Nat.min_l. rewrite N63_val. unfold RT_PIECE_MAX in Hw.
  change (2 ^ 63 - 1) with 9223372036854775807 in E. lia.
Qed.

Lemma fs_len_trunc : forall fs, FS_BYTES fs -> FS_LEN (fs_trunc fs).
Proof.
  intros fs H. unfold FS_BYTES in H. unfold FS_LEN, fs_trunc. cbn [fs_file]. revert H.
  destruct (fs_file fs) as [| |d]; intros H; try exact I. cbv beta iota in H |- *. split.
  - unfold bytes in *. rewrite <- (firstn_skipn (Z.to_nat N63) d) in H.
    apply Forall_app in H. exact (proj1 H).
  - unfold rlen. rewrite length_firstn. rewrite N63_val. change (2 ^ 63) with 9223372036854775808. lia.
Qed.

(** ** 4. The result *)
Theorem rtl_entry_trunc : forall zo fs fuel inp, rtl_entry zo fs fuel inp = rtl_entry zo (fs_trunc fs) fuel inp.
Proof.
  intros zo fs fuel inp. unfold rtl_entry.
  pose proof (plan_dstep_le inp) as HP.
  destruct (plan_decode inp) as [pl rest] eqn:Ep. try rewrite Ep in HP. cbn [fst] in HP.
  destruct (p_file pl).
  - apply stream_file_eq; first [apply trunc_open | apply trunc_read | exact HP].
  - apply rbind_ext; [reflexivity|]. intros _.
    apply stream_mem_eq; first [apply trunc_open | apply trunc_read | exact HP].
Qed.

(** Any round trip proved under FS_LEN holds under FS_BYTES. *)
Theorem rt_of_fs_len : forall zo (B : Z -> Prop),
  (forall fs, FS_LEN fs -> forall inp, bytes inp -> B (rlen inp) -> exists fuel tr, rtl_entry zo fs fuel inp = ROk tr) ->
  forall fs, FS_BYTES fs -> forall inp, bytes inp -> B (rlen inp) -> exists fuel tr, rtl_entry zo fs fuel inp = ROk tr.
Proof.
  intros zo B H fs HB inp Hi HL.
  destruct (H (fs_trunc fs) (fs_len_trunc fs HB) inp Hi HL) as (fuel & tr & E).
  exists fuel, tr. rewrite rtl_entry_trunc. exact E.
Qed.
