(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShiftE14 — W3's RD half at zlib 1.4 (              ,           ;           s1, round B of the 1.4 top).
      NEW, 1.4 tree only.

    The 1.4 twin's deflate (ZL2.D4d14Twin.deflate14c, which RtDeflate14.deflate is) commutes with the total_out
    shift, as RT's 1.3.1 deflate does (DShiftE.deflate_sh): [deflate14c_sh], [rd_shift14] and the call form
    [rd_shift_call14] (DShiftStmt's RD_SHIFT / RD_SHIFT_CALL at D4d14.rt_dcall14 RtDeflate14.deflate).  The only
    rule the twin changes is flush_block14 at a last block; its test reads the output room, the pending bytes and
    wrap, none of which the shift moves, so every 1.3.1 lemma of DShiftA-E carries, with the *14 functions walked
    by the same tactics.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.D4d14Twin
  Core.ZL2.RtDeflate14 Core.RtSession.
Import ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.


(** ** 1. The changed rule and the tails *)

Lemma flush_block14_sh : forall d last s,
  D4d14Twin.flush_block14 last (shift_out d s)
  = (fst (D4d14Twin.flush_block14 last s), shift_out d (snd (D4d14Twin.flush_block14 last s))).
Proof.
  intros d last s. unfold D4d14Twin.flush_block14. cbv zeta. rewrite flush_block_only_sh. autorewrite with shdb.
  destruct (_ =? 0); [|reflexivity].
  destruct (last =? 0); [reflexivity|].
  destruct (_ || _); reflexivity.
Qed.

#[local] Hint Rewrite flush_block14_sh : shdb.

Lemma ds_tail14_sh : forall d fl e i s,
  D4d14Twin.ds_tail14 fl e i (shift_out d s) = pmap (shift_out d) (D4d14Twin.ds_tail14 fl e i s).
Proof. intros d fl e i s. cbv beta delta [D4d14Twin.ds_tail14]. sh_walk d. Qed.

Lemma deflate_slow14_sh : forall d fl s,
  D4d14Twin.deflate_slow14 fl (shift_out d s) = pmap (shift_out d) (D4d14Twin.deflate_slow14 fl s).
Proof.
  intros d fl s. unfold D4d14Twin.deflate_slow14. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite ds_loop_sh.
  destruct (ds_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail14_sh].
Qed.

Lemma deflate_fast14_sh : forall d fl s,
  D4d14Twin.deflate_fast14 fl (shift_out d s) = pmap (shift_out d) (D4d14Twin.deflate_fast14 fl s).
Proof.
  intros d fl s. unfold D4d14Twin.deflate_fast14. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite df_loop_sh.
  destruct (df_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail14_sh].
Qed.

Lemma deflate_rle14_sh : forall d fl s,
  D4d14Twin.deflate_rle14 fl (shift_out d s) = pmap (shift_out d) (D4d14Twin.deflate_rle14 fl s).
Proof.
  intros d fl s. unfold D4d14Twin.deflate_rle14. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite dr_loop_sh.
  destruct (dr_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail14_sh].
Qed.

Lemma deflate_huff14_sh : forall d fl s,
  D4d14Twin.deflate_huff14 fl (shift_out d s) = pmap (shift_out d) (D4d14Twin.deflate_huff14 fl s).
Proof.
  intros d fl s. unfold D4d14Twin.deflate_huff14. change (ds_fuel (shift_out d s)) with (ds_fuel s). rewrite dh_loop_sh.
  destruct (dh_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [pmap fst snd]; [reflexivity | apply ds_tail14_sh].
Qed.

(** ** 2. The dispatcher *)

Ltac rw_dsp14 d :=
  first
    [ match goal with |- context [deflate_stored ?f ?x] => rwH (deflate_stored_sh d f x) end
    | match goal with |- context [D4d14Twin.deflate_huff14 ?f ?x] => rwH (deflate_huff14_sh d f x) end
    | match goal with |- context [D4d14Twin.deflate_rle14 ?f ?x] => rwH (deflate_rle14_sh d f x) end
    | match goal with |- context [D4d14Twin.deflate_fast14 ?f ?x] => rwH (deflate_fast14_sh d f x) end
    | match goal with |- context [D4d14Twin.deflate_slow14 ?f ?x] => rwH (deflate_slow14_sh d f x) end ].

Lemma dispatch14_sh : forall d fl s, D4d14Twin.dispatch14 fl (shift_out d s) = pmap (shift_out d) (D4d14Twin.dispatch14
  fl s).
Proof. intros d fl s. cbv delta [D4d14Twin.dispatch14]. recnorm. walk2 rw_dsp14 d. all: finish2. Qed.

(** ** 3. run, body and deflate at the twin's dispatcher *)

Ltac rw_run14 d :=
  first
    [ rw_base d
    | match goal with |- context [D4d14Twin.dispatch14 ?f ?x] => rwH (dispatch14_sh d f x) end
    | match goal with |- context [deflate_trailer ?x] => rwH (deflate_trailer_sh d x) end ].

Lemma deflate_run14_sh : forall d fl s,
  D4d14Twin.deflate_run_p D4d14Twin.dispatch14 fl (shift_out d s) = dfmap (shift_out d) (D4d14Twin.deflate_run_p
    D4d14Twin.dispatch14 fl s).
Proof. intros d fl s. cbv delta [D4d14Twin.deflate_run_p]. recnorm. walk3 rw_run14 d. all: finish3. Qed.

Ltac rw_body14 d :=
  first
    [ rw_base d
    | match goal with |- context [zlib_header ?x] => rwH (zlib_header_sh d x) end
    | match goal with |- context [gzip_header ?x] => rwH (gzip_header_sh d x) end
    | match goal with |- context [D4d14Twin.deflate_run_p D4d14Twin.dispatch14 ?f ?x] => rwH (deflate_run14_sh d f x)
      end ].

Lemma deflate_body14_sh : forall d fl s,
  D4d14Twin.deflate_body_p D4d14Twin.dispatch14 fl (shift_out d s) = dfmap (shift_out d) (D4d14Twin.deflate_body_p
    D4d14Twin.dispatch14 fl s).
Proof. intros d fl s. cbv delta [D4d14Twin.deflate_body_p]. recnorm. walk3 rw_body14 d. all: finish3. Qed.

Ltac rw_top14 d :=
  first
    [ rw_base d
    | match goal with |- context [D4d14Twin.deflate_body_p D4d14Twin.dispatch14 ?f ?x] => rwH (deflate_body14_sh d f x)
      end ].

Lemma deflate14c_sh : forall d fl s, D4d14Twin.deflate14c fl (shift_out d s) = dfmap (shift_out d) (D4d14Twin.deflate14c
  fl s).
Proof. intros d fl s. cbv delta [D4d14Twin.deflate14c D4d14Twin.deflate_p]. recnorm. walk3 rw_top14 d. all: finish3.
  Qed.

(** ** 4. The 1.4 statements: DShiftStmt's RD_SHIFT / RD_SHIFT_CALL at the 1.4 call *)

Definition RD_SHIFT14 : Prop :=
  forall (f d : Z) (t : DSt),
    RtDeflate14.deflate f (shift_out d t)
    = match RtDeflate14.deflate f t with
      | DfRet c t1 => DfRet c (shift_out d t1)
      | DfUnmodelled => DfUnmodelled
      end.

Definition RD_SHIFT_CALL14 : Prop :=
  forall (d : Z) (t : DSt) (din : list Z) (room fl : Z),
    D4d14.rt_dcall14 RtDeflate14.deflate (shift_out d t) din room fl
    = let '(c, t1, used, made) := D4d14.rt_dcall14 RtDeflate14.deflate t din room fl in (c, shift_out d t1, used, made).

Theorem rd_shift14 : RD_SHIFT14.
Proof. intros f d t. rewrite !RtDeflate14.deflate_tw. exact (deflate14c_sh d f t). Qed.

Theorem rd_shift_call14 : RD_SHIFT_CALL14.
Proof.
  intros d t din room fl. unfold D4d14.rt_dcall14.
  change (RtSession.next_call_rt (shift_out d t) din room) with (shift_out d (RtSession.next_call_rt t din room)).
  rewrite rd_shift14. destruct (RtDeflate14.deflate fl (RtSession.next_call_rt t din room)) as [c t1|]; reflexivity.
Qed.
