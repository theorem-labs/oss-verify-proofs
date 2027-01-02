(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtDeflAdlerA — deflate() at GZIP_STATE does not read the stream's adler before it writes it
      (              ,           ; the AX deflate bridge's model step).  NEW.  Pure Gallina over Z.Deflate.

    RtM0DRepB's [zrelA] lets the private cells' adler differ from the model state's at GZIP_STATE (deflateInit2
    writes crc32's start 0 at gzip; g-residue       ).  So at a deflate call the machine's call state and the model's
    differ only in the stream's adler, and only at GZIP_STATE.  [deflate_core_adler_gzip]: then the two calls return
    the same code, and their states differ only in the stream's adler; when the call leaves GZIP_STATE (it ran the
    gzip header, whose first step sets adler to crc32_init) the states are equal.
    - [setA a s]: [s] with the stream's adler set to [a];
    - the early steps before the gzip header commute with [setA] ([set_last_flush], [err_return], [flush_pending])
      and keep the status. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate.
Import ListNotations.
Local Open Scope Z_scope.

Definition setA (a : Z) (s : deflate_state) : deflate_state := set_strm s (cset_adler (ds_strm s) a).

Lemma setA_strm : forall a s, ds_strm (setA a s) = cset_adler (ds_strm s) a. Proof. reflexivity. Qed.
Lemma setA_id : forall s, setA (cs_adler (ds_strm s)) s = s.
Proof. intros s. destruct s. destruct ds_strm. reflexivity. Qed.
Lemma setA_adler : forall a s, cs_adler (ds_strm (setA a s)) = a. Proof. reflexivity. Qed.

Lemma set_last_flush_A : forall a s v, set_last_flush (setA a s) v = setA a (set_last_flush s v).
Proof. reflexivity. Qed.

Lemma err_return_A : forall a s e, err_return (setA a s) e = (setA a (fst (err_return s e)), snd (err_return s e)).
Proof. reflexivity. Qed.

Lemma bi_flush_A : forall a s, bi_flush (setA a s) = setA a (bi_flush s).
Proof.
  intros a s. unfold bi_flush.
  change (ds_bi_valid (setA a s)) with (ds_bi_valid s).
  destruct (ds_bi_valid s =? 16); [reflexivity|].
  destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma flush_pending_A : forall a s, flush_pending (setA a s) = setA a (flush_pending s).
Proof.
  intros a s. unfold flush_pending, tr_flush_bits. rewrite bi_flush_A.
  set (s1 := bi_flush s). clearbody s1. cbv zeta.
  change (ds_pending (setA a s1)) with (ds_pending s1).
  change (cs_avail_out (ds_strm (setA a s1))) with (cs_avail_out (ds_strm s1)).
  destruct ((if cs_avail_out (ds_strm s1) <? wrap32 (ds_pending s1) then cs_avail_out (ds_strm s1)
             else wrap32 (ds_pending s1)) =? 0); [reflexivity|].
  match goal with |- (if ?c then _ else _) = setA _ (if ?d then _ else _) =>
    change c with d; destruct d; reflexivity end.
Qed.

(** the status these steps keep *)
Lemma bi_flush_status : forall s, ds_status (bi_flush s) = ds_status s.
Proof.
  intros s. unfold bi_flush. destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma flush_pending_status : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  intros s. unfold flush_pending, tr_flush_bits. rewrite <- (bi_flush_status s).
  set (s1 := bi_flush s). clearbody s1. cbv zeta.
  destruct ((if cs_avail_out (ds_strm s1) <? wrap32 (ds_pending s1) then cs_avail_out (ds_strm s1)
             else wrap32 (ds_pending s1)) =? 0); [reflexivity|].
  match goal with |- ds_status (if ?c then _ else _) = _ => destruct c; reflexivity end.
Qed.

(** the gzip header writes adler first (by a rewrite of its first step: a conversion of the whole let chain is
    exponential) *)
Lemma gzA_first : forall a s c, set_strm (setA a s) (cset_adler (ds_strm (setA a s)) c) = set_strm s (cset_adler (ds_strm s) c).
Proof. reflexivity. Qed.

Lemma deflate_gzip_header_A : forall a s, deflate_gzip_header (setA a s) = deflate_gzip_header s.
Proof. intros a s. unfold deflate_gzip_header. rewrite gzA_first. reflexivity. Qed.

(** the relation of the two results *)
Definition RA (p q : deflate_state * Z) : Prop :=
  snd p = snd q /\ fst p = setA (cs_adler (ds_strm (fst p))) (fst q)
  /\ (ds_status (fst q) <> GZIP_STATE -> fst p = fst q).

Lemma RA_A : forall a X r, ds_status X = GZIP_STATE -> RA (setA a X, r) (X, r).
Proof.
  intros a X r HX. split; [reflexivity|]. split; [reflexivity|]. intros N. exfalso. exact (N HX).
Qed.

Lemma RA_refl : forall p, RA p p.
Proof.
  intros [x r]. split; [reflexivity|]. split; [cbn [fst]; symmetry; apply setA_id| intros _; reflexivity].
Qed.

Arguments setA : simpl never.

Lemma setA_status : forall a s, ds_status (setA a s) = ds_status s. Proof. reflexivity. Qed.
Lemma setA_wrap : forall a s, ds_wrap (setA a s) = ds_wrap s. Proof. reflexivity. Qed.
Lemma EGF : (GZIP_STATE =? FINISH_STATE) = false. Proof. reflexivity. Qed.
Lemma EGI : (GZIP_STATE =? INIT_STATE) = false. Proof. reflexivity. Qed.
Lemma EGG : (GZIP_STATE =? GZIP_STATE) = true. Proof. reflexivity. Qed.

(** the status tests after the early returns, at a GZIP_STATE state on both sides *)
Ltac gz_tail HX :=
  do 4 (rewrite ?setA_status, ?HX, ?EGF, ?EGI, ?EGG; cbn [andb negb]; cbv iota beta);
  rewrite deflate_gzip_header_A; apply RA_refl.

(** THE LEMMA *)
Theorem deflate_core_adler_gzip : forall a s fl, ds_status s = GZIP_STATE ->
  RA (deflate_core (setA a s) fl) (deflate_core s fl).
Proof.
  intros a s fl HS. unfold deflate_core. cbv zeta.
  change (deflateStateCheck (setA a s)) with (deflateStateCheck s).
  change (ds_status (setA a s)) with (ds_status s).
  change (cs_avail_out (ds_strm (setA a s))) with (cs_avail_out (ds_strm s)).
  change (ds_last_flush (setA a s)) with (ds_last_flush s).
  destruct (deflateStateCheck s || (Z_BLOCK <? fl) || (fl <? 0)); [apply RA_A; exact HS|].
  rewrite HS. change (GZIP_STATE =? FINISH_STATE) with false. cbn [andb].
  destruct (cs_avail_out (ds_strm s) =? 0).
  { rewrite err_return_A. apply RA_A. exact HS. }
  rewrite set_last_flush_A.
  set (s1 := set_last_flush s fl).
  assert (HS1 : ds_status s1 = GZIP_STATE) by exact HS.
  clearbody s1.
  change (ds_pending (setA a s1)) with (ds_pending s1).
  change (cs_avail_in (ds_strm (setA a s1))) with (cs_avail_in (ds_strm s1)).
  destruct (negb (ds_pending s1 =? 0)).
  - rewrite flush_pending_A.
    pose proof (flush_pending_status s1) as HF. rewrite HS1 in HF.
    set (s2 := flush_pending s1) in *. clearbody s2.
    change (cs_avail_out (ds_strm (setA a s2))) with (cs_avail_out (ds_strm s2)).
    destruct (cs_avail_out (ds_strm s2) =? 0).
    + rewrite set_last_flush_A. cbv iota beta. apply RA_A. exact HF.
    + cbv iota beta. gz_tail HF.
  - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK fl <=? RANK (ds_last_flush s)) && negb (fl =? Z_FINISH)).
    + rewrite err_return_A. cbv iota beta. apply RA_A. exact HS1.
    + cbv iota beta. gz_tail HS1.
Qed.
