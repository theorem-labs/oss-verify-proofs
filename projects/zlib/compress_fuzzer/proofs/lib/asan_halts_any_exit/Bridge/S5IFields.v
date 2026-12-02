(* SPDX-License-Identifier: MIT *)
(** * Bridge.S5IFields — GENERATED mechanically from the record definitions.

    Projection-over-setter equations for S5's inflate records: [inflate_state]
    ([iset_*], databases [s5i_<field>]), [icall] ([icset_*], [s5ic_<field>]), [iregs]
    ([irset_*], [s5ir_<field>]), and the [iw] triple ([wset_*], [s5w]).  Rewrite with
    these and name only the databases a goal needs; never [unfold] an S5 setter. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require InflateState.
Module IS := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z.InflateState.

Lemma is_mode__iset_mode : forall x v, IS.is_mode (IS.iset_mode x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_mode : s5i_mode.
Lemma is_last__iset_mode : forall x v, IS.is_last (IS.iset_mode x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_mode : s5i_mode.
Lemma is_wrap__iset_mode : forall x v, IS.is_wrap (IS.iset_mode x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_mode : s5i_mode.
Lemma is_havedict__iset_mode : forall x v, IS.is_havedict (IS.iset_mode x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_mode : s5i_mode.
Lemma is_flags__iset_mode : forall x v, IS.is_flags (IS.iset_mode x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_mode : s5i_mode.
Lemma is_dmax__iset_mode : forall x v, IS.is_dmax (IS.iset_mode x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_mode : s5i_mode.
Lemma is_check__iset_mode : forall x v, IS.is_check (IS.iset_mode x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_mode : s5i_mode.
Lemma is_total__iset_mode : forall x v, IS.is_total (IS.iset_mode x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_mode : s5i_mode.
Lemma is_head__iset_mode : forall x v, IS.is_head (IS.iset_mode x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_mode : s5i_mode.
Lemma is_wbits__iset_mode : forall x v, IS.is_wbits (IS.iset_mode x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_mode : s5i_mode.
Lemma is_wsize__iset_mode : forall x v, IS.is_wsize (IS.iset_mode x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_mode : s5i_mode.
Lemma is_whave__iset_mode : forall x v, IS.is_whave (IS.iset_mode x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_mode : s5i_mode.
Lemma is_wnext__iset_mode : forall x v, IS.is_wnext (IS.iset_mode x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_mode : s5i_mode.
Lemma is_window__iset_mode : forall x v, IS.is_window (IS.iset_mode x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_mode : s5i_mode.
Lemma is_window_blk__iset_mode : forall x v, IS.is_window_blk (IS.iset_mode x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_mode : s5i_mode.
Lemma is_hold__iset_mode : forall x v, IS.is_hold (IS.iset_mode x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_mode : s5i_mode.
Lemma is_bits__iset_mode : forall x v, IS.is_bits (IS.iset_mode x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_mode : s5i_mode.
Lemma is_length__iset_mode : forall x v, IS.is_length (IS.iset_mode x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_mode : s5i_mode.
Lemma is_offset__iset_mode : forall x v, IS.is_offset (IS.iset_mode x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_mode : s5i_mode.
Lemma is_extra__iset_mode : forall x v, IS.is_extra (IS.iset_mode x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_mode : s5i_mode.
Lemma is_lencode__iset_mode : forall x v, IS.is_lencode (IS.iset_mode x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_mode : s5i_mode.
Lemma is_distcode__iset_mode : forall x v, IS.is_distcode (IS.iset_mode x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_mode : s5i_mode.
Lemma is_lenbits__iset_mode : forall x v, IS.is_lenbits (IS.iset_mode x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_mode : s5i_mode.
Lemma is_distbits__iset_mode : forall x v, IS.is_distbits (IS.iset_mode x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_mode : s5i_mode.
Lemma is_ncode__iset_mode : forall x v, IS.is_ncode (IS.iset_mode x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_mode : s5i_mode.
Lemma is_nlen__iset_mode : forall x v, IS.is_nlen (IS.iset_mode x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_mode : s5i_mode.
Lemma is_ndist__iset_mode : forall x v, IS.is_ndist (IS.iset_mode x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_mode : s5i_mode.
Lemma is_have__iset_mode : forall x v, IS.is_have (IS.iset_mode x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_mode : s5i_mode.
Lemma is_next__iset_mode : forall x v, IS.is_next (IS.iset_mode x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_mode : s5i_mode.
Lemma is_lens__iset_mode : forall x v, IS.is_lens (IS.iset_mode x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_mode : s5i_mode.
Lemma is_work__iset_mode : forall x v, IS.is_work (IS.iset_mode x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_mode : s5i_mode.
Lemma is_codes__iset_mode : forall x v, IS.is_codes (IS.iset_mode x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_mode : s5i_mode.
Lemma is_sane__iset_mode : forall x v, IS.is_sane (IS.iset_mode x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_mode : s5i_mode.
Lemma is_back__iset_mode : forall x v, IS.is_back (IS.iset_mode x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_mode : s5i_mode.
Lemma is_was__iset_mode : forall x v, IS.is_was (IS.iset_mode x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_mode : s5i_mode.
Lemma is_self_blk__iset_mode : forall x v, IS.is_self_blk (IS.iset_mode x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_mode : s5i_mode.
Lemma is_mode__iset_last : forall x v, IS.is_mode (IS.iset_last x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_last : s5i_last.
Lemma is_last__iset_last : forall x v, IS.is_last (IS.iset_last x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_last : s5i_last.
Lemma is_wrap__iset_last : forall x v, IS.is_wrap (IS.iset_last x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_last : s5i_last.
Lemma is_havedict__iset_last : forall x v, IS.is_havedict (IS.iset_last x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_last : s5i_last.
Lemma is_flags__iset_last : forall x v, IS.is_flags (IS.iset_last x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_last : s5i_last.
Lemma is_dmax__iset_last : forall x v, IS.is_dmax (IS.iset_last x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_last : s5i_last.
Lemma is_check__iset_last : forall x v, IS.is_check (IS.iset_last x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_last : s5i_last.
Lemma is_total__iset_last : forall x v, IS.is_total (IS.iset_last x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_last : s5i_last.
Lemma is_head__iset_last : forall x v, IS.is_head (IS.iset_last x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_last : s5i_last.
Lemma is_wbits__iset_last : forall x v, IS.is_wbits (IS.iset_last x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_last : s5i_last.
Lemma is_wsize__iset_last : forall x v, IS.is_wsize (IS.iset_last x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_last : s5i_last.
Lemma is_whave__iset_last : forall x v, IS.is_whave (IS.iset_last x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_last : s5i_last.
Lemma is_wnext__iset_last : forall x v, IS.is_wnext (IS.iset_last x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_last : s5i_last.
Lemma is_window__iset_last : forall x v, IS.is_window (IS.iset_last x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_last : s5i_last.
Lemma is_window_blk__iset_last : forall x v, IS.is_window_blk (IS.iset_last x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_last : s5i_last.
Lemma is_hold__iset_last : forall x v, IS.is_hold (IS.iset_last x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_last : s5i_last.
Lemma is_bits__iset_last : forall x v, IS.is_bits (IS.iset_last x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_last : s5i_last.
Lemma is_length__iset_last : forall x v, IS.is_length (IS.iset_last x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_last : s5i_last.
Lemma is_offset__iset_last : forall x v, IS.is_offset (IS.iset_last x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_last : s5i_last.
Lemma is_extra__iset_last : forall x v, IS.is_extra (IS.iset_last x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_last : s5i_last.
Lemma is_lencode__iset_last : forall x v, IS.is_lencode (IS.iset_last x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_last : s5i_last.
Lemma is_distcode__iset_last : forall x v, IS.is_distcode (IS.iset_last x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_last : s5i_last.
Lemma is_lenbits__iset_last : forall x v, IS.is_lenbits (IS.iset_last x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_last : s5i_last.
Lemma is_distbits__iset_last : forall x v, IS.is_distbits (IS.iset_last x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_last : s5i_last.
Lemma is_ncode__iset_last : forall x v, IS.is_ncode (IS.iset_last x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_last : s5i_last.
Lemma is_nlen__iset_last : forall x v, IS.is_nlen (IS.iset_last x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_last : s5i_last.
Lemma is_ndist__iset_last : forall x v, IS.is_ndist (IS.iset_last x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_last : s5i_last.
Lemma is_have__iset_last : forall x v, IS.is_have (IS.iset_last x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_last : s5i_last.
Lemma is_next__iset_last : forall x v, IS.is_next (IS.iset_last x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_last : s5i_last.
Lemma is_lens__iset_last : forall x v, IS.is_lens (IS.iset_last x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_last : s5i_last.
Lemma is_work__iset_last : forall x v, IS.is_work (IS.iset_last x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_last : s5i_last.
Lemma is_codes__iset_last : forall x v, IS.is_codes (IS.iset_last x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_last : s5i_last.
Lemma is_sane__iset_last : forall x v, IS.is_sane (IS.iset_last x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_last : s5i_last.
Lemma is_back__iset_last : forall x v, IS.is_back (IS.iset_last x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_last : s5i_last.
Lemma is_was__iset_last : forall x v, IS.is_was (IS.iset_last x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_last : s5i_last.
Lemma is_self_blk__iset_last : forall x v, IS.is_self_blk (IS.iset_last x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_last : s5i_last.
Lemma is_mode__iset_wrap : forall x v, IS.is_mode (IS.iset_wrap x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_wrap : s5i_wrap.
Lemma is_last__iset_wrap : forall x v, IS.is_last (IS.iset_wrap x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_wrap : s5i_wrap.
Lemma is_wrap__iset_wrap : forall x v, IS.is_wrap (IS.iset_wrap x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_wrap : s5i_wrap.
Lemma is_havedict__iset_wrap : forall x v, IS.is_havedict (IS.iset_wrap x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_wrap : s5i_wrap.
Lemma is_flags__iset_wrap : forall x v, IS.is_flags (IS.iset_wrap x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_wrap : s5i_wrap.
Lemma is_dmax__iset_wrap : forall x v, IS.is_dmax (IS.iset_wrap x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_wrap : s5i_wrap.
Lemma is_check__iset_wrap : forall x v, IS.is_check (IS.iset_wrap x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_wrap : s5i_wrap.
Lemma is_total__iset_wrap : forall x v, IS.is_total (IS.iset_wrap x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_wrap : s5i_wrap.
Lemma is_head__iset_wrap : forall x v, IS.is_head (IS.iset_wrap x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_wrap : s5i_wrap.
Lemma is_wbits__iset_wrap : forall x v, IS.is_wbits (IS.iset_wrap x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_wrap : s5i_wrap.
Lemma is_wsize__iset_wrap : forall x v, IS.is_wsize (IS.iset_wrap x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_wrap : s5i_wrap.
Lemma is_whave__iset_wrap : forall x v, IS.is_whave (IS.iset_wrap x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_wrap : s5i_wrap.
Lemma is_wnext__iset_wrap : forall x v, IS.is_wnext (IS.iset_wrap x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_wrap : s5i_wrap.
Lemma is_window__iset_wrap : forall x v, IS.is_window (IS.iset_wrap x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_wrap : s5i_wrap.
Lemma is_window_blk__iset_wrap : forall x v, IS.is_window_blk (IS.iset_wrap x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_wrap : s5i_wrap.
Lemma is_hold__iset_wrap : forall x v, IS.is_hold (IS.iset_wrap x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_wrap : s5i_wrap.
Lemma is_bits__iset_wrap : forall x v, IS.is_bits (IS.iset_wrap x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_wrap : s5i_wrap.
Lemma is_length__iset_wrap : forall x v, IS.is_length (IS.iset_wrap x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_wrap : s5i_wrap.
Lemma is_offset__iset_wrap : forall x v, IS.is_offset (IS.iset_wrap x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_wrap : s5i_wrap.
Lemma is_extra__iset_wrap : forall x v, IS.is_extra (IS.iset_wrap x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_wrap : s5i_wrap.
Lemma is_lencode__iset_wrap : forall x v, IS.is_lencode (IS.iset_wrap x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_wrap : s5i_wrap.
Lemma is_distcode__iset_wrap : forall x v, IS.is_distcode (IS.iset_wrap x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_wrap : s5i_wrap.
Lemma is_lenbits__iset_wrap : forall x v, IS.is_lenbits (IS.iset_wrap x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_wrap : s5i_wrap.
Lemma is_distbits__iset_wrap : forall x v, IS.is_distbits (IS.iset_wrap x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_wrap : s5i_wrap.
Lemma is_ncode__iset_wrap : forall x v, IS.is_ncode (IS.iset_wrap x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_wrap : s5i_wrap.
Lemma is_nlen__iset_wrap : forall x v, IS.is_nlen (IS.iset_wrap x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_wrap : s5i_wrap.
Lemma is_ndist__iset_wrap : forall x v, IS.is_ndist (IS.iset_wrap x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_wrap : s5i_wrap.
Lemma is_have__iset_wrap : forall x v, IS.is_have (IS.iset_wrap x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_wrap : s5i_wrap.
Lemma is_next__iset_wrap : forall x v, IS.is_next (IS.iset_wrap x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_wrap : s5i_wrap.
Lemma is_lens__iset_wrap : forall x v, IS.is_lens (IS.iset_wrap x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_wrap : s5i_wrap.
Lemma is_work__iset_wrap : forall x v, IS.is_work (IS.iset_wrap x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_wrap : s5i_wrap.
Lemma is_codes__iset_wrap : forall x v, IS.is_codes (IS.iset_wrap x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_wrap : s5i_wrap.
Lemma is_sane__iset_wrap : forall x v, IS.is_sane (IS.iset_wrap x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_wrap : s5i_wrap.
Lemma is_back__iset_wrap : forall x v, IS.is_back (IS.iset_wrap x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_wrap : s5i_wrap.
Lemma is_was__iset_wrap : forall x v, IS.is_was (IS.iset_wrap x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_wrap : s5i_wrap.
Lemma is_self_blk__iset_wrap : forall x v, IS.is_self_blk (IS.iset_wrap x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_wrap : s5i_wrap.
Lemma is_mode__iset_havedict : forall x v, IS.is_mode (IS.iset_havedict x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_havedict : s5i_havedict.
Lemma is_last__iset_havedict : forall x v, IS.is_last (IS.iset_havedict x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_havedict : s5i_havedict.
Lemma is_wrap__iset_havedict : forall x v, IS.is_wrap (IS.iset_havedict x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_havedict : s5i_havedict.
Lemma is_havedict__iset_havedict : forall x v, IS.is_havedict (IS.iset_havedict x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_havedict : s5i_havedict.
Lemma is_flags__iset_havedict : forall x v, IS.is_flags (IS.iset_havedict x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_havedict : s5i_havedict.
Lemma is_dmax__iset_havedict : forall x v, IS.is_dmax (IS.iset_havedict x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_havedict : s5i_havedict.
Lemma is_check__iset_havedict : forall x v, IS.is_check (IS.iset_havedict x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_havedict : s5i_havedict.
Lemma is_total__iset_havedict : forall x v, IS.is_total (IS.iset_havedict x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_havedict : s5i_havedict.
Lemma is_head__iset_havedict : forall x v, IS.is_head (IS.iset_havedict x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_havedict : s5i_havedict.
Lemma is_wbits__iset_havedict : forall x v, IS.is_wbits (IS.iset_havedict x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_havedict : s5i_havedict.
Lemma is_wsize__iset_havedict : forall x v, IS.is_wsize (IS.iset_havedict x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_havedict : s5i_havedict.
Lemma is_whave__iset_havedict : forall x v, IS.is_whave (IS.iset_havedict x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_havedict : s5i_havedict.
Lemma is_wnext__iset_havedict : forall x v, IS.is_wnext (IS.iset_havedict x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_havedict : s5i_havedict.
Lemma is_window__iset_havedict : forall x v, IS.is_window (IS.iset_havedict x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_havedict : s5i_havedict.
Lemma is_window_blk__iset_havedict : forall x v, IS.is_window_blk (IS.iset_havedict x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_havedict : s5i_havedict.
Lemma is_hold__iset_havedict : forall x v, IS.is_hold (IS.iset_havedict x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_havedict : s5i_havedict.
Lemma is_bits__iset_havedict : forall x v, IS.is_bits (IS.iset_havedict x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_havedict : s5i_havedict.
Lemma is_length__iset_havedict : forall x v, IS.is_length (IS.iset_havedict x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_havedict : s5i_havedict.
Lemma is_offset__iset_havedict : forall x v, IS.is_offset (IS.iset_havedict x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_havedict : s5i_havedict.
Lemma is_extra__iset_havedict : forall x v, IS.is_extra (IS.iset_havedict x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_havedict : s5i_havedict.
Lemma is_lencode__iset_havedict : forall x v, IS.is_lencode (IS.iset_havedict x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_havedict : s5i_havedict.
Lemma is_distcode__iset_havedict : forall x v, IS.is_distcode (IS.iset_havedict x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_havedict : s5i_havedict.
Lemma is_lenbits__iset_havedict : forall x v, IS.is_lenbits (IS.iset_havedict x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_havedict : s5i_havedict.
Lemma is_distbits__iset_havedict : forall x v, IS.is_distbits (IS.iset_havedict x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_havedict : s5i_havedict.
Lemma is_ncode__iset_havedict : forall x v, IS.is_ncode (IS.iset_havedict x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_havedict : s5i_havedict.
Lemma is_nlen__iset_havedict : forall x v, IS.is_nlen (IS.iset_havedict x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_havedict : s5i_havedict.
Lemma is_ndist__iset_havedict : forall x v, IS.is_ndist (IS.iset_havedict x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_havedict : s5i_havedict.
Lemma is_have__iset_havedict : forall x v, IS.is_have (IS.iset_havedict x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_havedict : s5i_havedict.
Lemma is_next__iset_havedict : forall x v, IS.is_next (IS.iset_havedict x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_havedict : s5i_havedict.
Lemma is_lens__iset_havedict : forall x v, IS.is_lens (IS.iset_havedict x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_havedict : s5i_havedict.
Lemma is_work__iset_havedict : forall x v, IS.is_work (IS.iset_havedict x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_havedict : s5i_havedict.
Lemma is_codes__iset_havedict : forall x v, IS.is_codes (IS.iset_havedict x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_havedict : s5i_havedict.
Lemma is_sane__iset_havedict : forall x v, IS.is_sane (IS.iset_havedict x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_havedict : s5i_havedict.
Lemma is_back__iset_havedict : forall x v, IS.is_back (IS.iset_havedict x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_havedict : s5i_havedict.
Lemma is_was__iset_havedict : forall x v, IS.is_was (IS.iset_havedict x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_havedict : s5i_havedict.
Lemma is_self_blk__iset_havedict : forall x v, IS.is_self_blk (IS.iset_havedict x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_havedict : s5i_havedict.
Lemma is_mode__iset_flags : forall x v, IS.is_mode (IS.iset_flags x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_flags : s5i_flags.
Lemma is_last__iset_flags : forall x v, IS.is_last (IS.iset_flags x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_flags : s5i_flags.
Lemma is_wrap__iset_flags : forall x v, IS.is_wrap (IS.iset_flags x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_flags : s5i_flags.
Lemma is_havedict__iset_flags : forall x v, IS.is_havedict (IS.iset_flags x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_flags : s5i_flags.
Lemma is_flags__iset_flags : forall x v, IS.is_flags (IS.iset_flags x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_flags : s5i_flags.
Lemma is_dmax__iset_flags : forall x v, IS.is_dmax (IS.iset_flags x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_flags : s5i_flags.
Lemma is_check__iset_flags : forall x v, IS.is_check (IS.iset_flags x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_flags : s5i_flags.
Lemma is_total__iset_flags : forall x v, IS.is_total (IS.iset_flags x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_flags : s5i_flags.
Lemma is_head__iset_flags : forall x v, IS.is_head (IS.iset_flags x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_flags : s5i_flags.
Lemma is_wbits__iset_flags : forall x v, IS.is_wbits (IS.iset_flags x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_flags : s5i_flags.
Lemma is_wsize__iset_flags : forall x v, IS.is_wsize (IS.iset_flags x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_flags : s5i_flags.
Lemma is_whave__iset_flags : forall x v, IS.is_whave (IS.iset_flags x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_flags : s5i_flags.
Lemma is_wnext__iset_flags : forall x v, IS.is_wnext (IS.iset_flags x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_flags : s5i_flags.
Lemma is_window__iset_flags : forall x v, IS.is_window (IS.iset_flags x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_flags : s5i_flags.
Lemma is_window_blk__iset_flags : forall x v, IS.is_window_blk (IS.iset_flags x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_flags : s5i_flags.
Lemma is_hold__iset_flags : forall x v, IS.is_hold (IS.iset_flags x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_flags : s5i_flags.
Lemma is_bits__iset_flags : forall x v, IS.is_bits (IS.iset_flags x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_flags : s5i_flags.
Lemma is_length__iset_flags : forall x v, IS.is_length (IS.iset_flags x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_flags : s5i_flags.
Lemma is_offset__iset_flags : forall x v, IS.is_offset (IS.iset_flags x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_flags : s5i_flags.
Lemma is_extra__iset_flags : forall x v, IS.is_extra (IS.iset_flags x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_flags : s5i_flags.
Lemma is_lencode__iset_flags : forall x v, IS.is_lencode (IS.iset_flags x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_flags : s5i_flags.
Lemma is_distcode__iset_flags : forall x v, IS.is_distcode (IS.iset_flags x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_flags : s5i_flags.
Lemma is_lenbits__iset_flags : forall x v, IS.is_lenbits (IS.iset_flags x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_flags : s5i_flags.
Lemma is_distbits__iset_flags : forall x v, IS.is_distbits (IS.iset_flags x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_flags : s5i_flags.
Lemma is_ncode__iset_flags : forall x v, IS.is_ncode (IS.iset_flags x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_flags : s5i_flags.
Lemma is_nlen__iset_flags : forall x v, IS.is_nlen (IS.iset_flags x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_flags : s5i_flags.
Lemma is_ndist__iset_flags : forall x v, IS.is_ndist (IS.iset_flags x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_flags : s5i_flags.
Lemma is_have__iset_flags : forall x v, IS.is_have (IS.iset_flags x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_flags : s5i_flags.
Lemma is_next__iset_flags : forall x v, IS.is_next (IS.iset_flags x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_flags : s5i_flags.
Lemma is_lens__iset_flags : forall x v, IS.is_lens (IS.iset_flags x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_flags : s5i_flags.
Lemma is_work__iset_flags : forall x v, IS.is_work (IS.iset_flags x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_flags : s5i_flags.
Lemma is_codes__iset_flags : forall x v, IS.is_codes (IS.iset_flags x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_flags : s5i_flags.
Lemma is_sane__iset_flags : forall x v, IS.is_sane (IS.iset_flags x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_flags : s5i_flags.
Lemma is_back__iset_flags : forall x v, IS.is_back (IS.iset_flags x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_flags : s5i_flags.
Lemma is_was__iset_flags : forall x v, IS.is_was (IS.iset_flags x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_flags : s5i_flags.
Lemma is_self_blk__iset_flags : forall x v, IS.is_self_blk (IS.iset_flags x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_flags : s5i_flags.
Lemma is_mode__iset_dmax : forall x v, IS.is_mode (IS.iset_dmax x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_dmax : s5i_dmax.
Lemma is_last__iset_dmax : forall x v, IS.is_last (IS.iset_dmax x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_dmax : s5i_dmax.
Lemma is_wrap__iset_dmax : forall x v, IS.is_wrap (IS.iset_dmax x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_dmax : s5i_dmax.
Lemma is_havedict__iset_dmax : forall x v, IS.is_havedict (IS.iset_dmax x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_dmax : s5i_dmax.
Lemma is_flags__iset_dmax : forall x v, IS.is_flags (IS.iset_dmax x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_dmax : s5i_dmax.
Lemma is_dmax__iset_dmax : forall x v, IS.is_dmax (IS.iset_dmax x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_dmax : s5i_dmax.
Lemma is_check__iset_dmax : forall x v, IS.is_check (IS.iset_dmax x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_dmax : s5i_dmax.
Lemma is_total__iset_dmax : forall x v, IS.is_total (IS.iset_dmax x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_dmax : s5i_dmax.
Lemma is_head__iset_dmax : forall x v, IS.is_head (IS.iset_dmax x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_dmax : s5i_dmax.
Lemma is_wbits__iset_dmax : forall x v, IS.is_wbits (IS.iset_dmax x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_dmax : s5i_dmax.
Lemma is_wsize__iset_dmax : forall x v, IS.is_wsize (IS.iset_dmax x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_dmax : s5i_dmax.
Lemma is_whave__iset_dmax : forall x v, IS.is_whave (IS.iset_dmax x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_dmax : s5i_dmax.
Lemma is_wnext__iset_dmax : forall x v, IS.is_wnext (IS.iset_dmax x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_dmax : s5i_dmax.
Lemma is_window__iset_dmax : forall x v, IS.is_window (IS.iset_dmax x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_dmax : s5i_dmax.
Lemma is_window_blk__iset_dmax : forall x v, IS.is_window_blk (IS.iset_dmax x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_dmax : s5i_dmax.
Lemma is_hold__iset_dmax : forall x v, IS.is_hold (IS.iset_dmax x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_dmax : s5i_dmax.
Lemma is_bits__iset_dmax : forall x v, IS.is_bits (IS.iset_dmax x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_dmax : s5i_dmax.
Lemma is_length__iset_dmax : forall x v, IS.is_length (IS.iset_dmax x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_dmax : s5i_dmax.
Lemma is_offset__iset_dmax : forall x v, IS.is_offset (IS.iset_dmax x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_dmax : s5i_dmax.
Lemma is_extra__iset_dmax : forall x v, IS.is_extra (IS.iset_dmax x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_dmax : s5i_dmax.
Lemma is_lencode__iset_dmax : forall x v, IS.is_lencode (IS.iset_dmax x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_dmax : s5i_dmax.
Lemma is_distcode__iset_dmax : forall x v, IS.is_distcode (IS.iset_dmax x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_dmax : s5i_dmax.
Lemma is_lenbits__iset_dmax : forall x v, IS.is_lenbits (IS.iset_dmax x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_dmax : s5i_dmax.
Lemma is_distbits__iset_dmax : forall x v, IS.is_distbits (IS.iset_dmax x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_dmax : s5i_dmax.
Lemma is_ncode__iset_dmax : forall x v, IS.is_ncode (IS.iset_dmax x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_dmax : s5i_dmax.
Lemma is_nlen__iset_dmax : forall x v, IS.is_nlen (IS.iset_dmax x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_dmax : s5i_dmax.
Lemma is_ndist__iset_dmax : forall x v, IS.is_ndist (IS.iset_dmax x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_dmax : s5i_dmax.
Lemma is_have__iset_dmax : forall x v, IS.is_have (IS.iset_dmax x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_dmax : s5i_dmax.
Lemma is_next__iset_dmax : forall x v, IS.is_next (IS.iset_dmax x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_dmax : s5i_dmax.
Lemma is_lens__iset_dmax : forall x v, IS.is_lens (IS.iset_dmax x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_dmax : s5i_dmax.
Lemma is_work__iset_dmax : forall x v, IS.is_work (IS.iset_dmax x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_dmax : s5i_dmax.
Lemma is_codes__iset_dmax : forall x v, IS.is_codes (IS.iset_dmax x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_dmax : s5i_dmax.
Lemma is_sane__iset_dmax : forall x v, IS.is_sane (IS.iset_dmax x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_dmax : s5i_dmax.
Lemma is_back__iset_dmax : forall x v, IS.is_back (IS.iset_dmax x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_dmax : s5i_dmax.
Lemma is_was__iset_dmax : forall x v, IS.is_was (IS.iset_dmax x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_dmax : s5i_dmax.
Lemma is_self_blk__iset_dmax : forall x v, IS.is_self_blk (IS.iset_dmax x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_dmax : s5i_dmax.
Lemma is_mode__iset_check : forall x v, IS.is_mode (IS.iset_check x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_check : s5i_check.
Lemma is_last__iset_check : forall x v, IS.is_last (IS.iset_check x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_check : s5i_check.
Lemma is_wrap__iset_check : forall x v, IS.is_wrap (IS.iset_check x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_check : s5i_check.
Lemma is_havedict__iset_check : forall x v, IS.is_havedict (IS.iset_check x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_check : s5i_check.
Lemma is_flags__iset_check : forall x v, IS.is_flags (IS.iset_check x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_check : s5i_check.
Lemma is_dmax__iset_check : forall x v, IS.is_dmax (IS.iset_check x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_check : s5i_check.
Lemma is_check__iset_check : forall x v, IS.is_check (IS.iset_check x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_check : s5i_check.
Lemma is_total__iset_check : forall x v, IS.is_total (IS.iset_check x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_check : s5i_check.
Lemma is_head__iset_check : forall x v, IS.is_head (IS.iset_check x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_check : s5i_check.
Lemma is_wbits__iset_check : forall x v, IS.is_wbits (IS.iset_check x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_check : s5i_check.
Lemma is_wsize__iset_check : forall x v, IS.is_wsize (IS.iset_check x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_check : s5i_check.
Lemma is_whave__iset_check : forall x v, IS.is_whave (IS.iset_check x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_check : s5i_check.
Lemma is_wnext__iset_check : forall x v, IS.is_wnext (IS.iset_check x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_check : s5i_check.
Lemma is_window__iset_check : forall x v, IS.is_window (IS.iset_check x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_check : s5i_check.
Lemma is_window_blk__iset_check : forall x v, IS.is_window_blk (IS.iset_check x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_check : s5i_check.
Lemma is_hold__iset_check : forall x v, IS.is_hold (IS.iset_check x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_check : s5i_check.
Lemma is_bits__iset_check : forall x v, IS.is_bits (IS.iset_check x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_check : s5i_check.
Lemma is_length__iset_check : forall x v, IS.is_length (IS.iset_check x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_check : s5i_check.
Lemma is_offset__iset_check : forall x v, IS.is_offset (IS.iset_check x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_check : s5i_check.
Lemma is_extra__iset_check : forall x v, IS.is_extra (IS.iset_check x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_check : s5i_check.
Lemma is_lencode__iset_check : forall x v, IS.is_lencode (IS.iset_check x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_check : s5i_check.
Lemma is_distcode__iset_check : forall x v, IS.is_distcode (IS.iset_check x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_check : s5i_check.
Lemma is_lenbits__iset_check : forall x v, IS.is_lenbits (IS.iset_check x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_check : s5i_check.
Lemma is_distbits__iset_check : forall x v, IS.is_distbits (IS.iset_check x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_check : s5i_check.
Lemma is_ncode__iset_check : forall x v, IS.is_ncode (IS.iset_check x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_check : s5i_check.
Lemma is_nlen__iset_check : forall x v, IS.is_nlen (IS.iset_check x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_check : s5i_check.
Lemma is_ndist__iset_check : forall x v, IS.is_ndist (IS.iset_check x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_check : s5i_check.
Lemma is_have__iset_check : forall x v, IS.is_have (IS.iset_check x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_check : s5i_check.
Lemma is_next__iset_check : forall x v, IS.is_next (IS.iset_check x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_check : s5i_check.
Lemma is_lens__iset_check : forall x v, IS.is_lens (IS.iset_check x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_check : s5i_check.
Lemma is_work__iset_check : forall x v, IS.is_work (IS.iset_check x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_check : s5i_check.
Lemma is_codes__iset_check : forall x v, IS.is_codes (IS.iset_check x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_check : s5i_check.
Lemma is_sane__iset_check : forall x v, IS.is_sane (IS.iset_check x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_check : s5i_check.
Lemma is_back__iset_check : forall x v, IS.is_back (IS.iset_check x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_check : s5i_check.
Lemma is_was__iset_check : forall x v, IS.is_was (IS.iset_check x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_check : s5i_check.
Lemma is_self_blk__iset_check : forall x v, IS.is_self_blk (IS.iset_check x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_check : s5i_check.
Lemma is_mode__iset_total : forall x v, IS.is_mode (IS.iset_total x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_total : s5i_total.
Lemma is_last__iset_total : forall x v, IS.is_last (IS.iset_total x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_total : s5i_total.
Lemma is_wrap__iset_total : forall x v, IS.is_wrap (IS.iset_total x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_total : s5i_total.
Lemma is_havedict__iset_total : forall x v, IS.is_havedict (IS.iset_total x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_total : s5i_total.
Lemma is_flags__iset_total : forall x v, IS.is_flags (IS.iset_total x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_total : s5i_total.
Lemma is_dmax__iset_total : forall x v, IS.is_dmax (IS.iset_total x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_total : s5i_total.
Lemma is_check__iset_total : forall x v, IS.is_check (IS.iset_total x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_total : s5i_total.
Lemma is_total__iset_total : forall x v, IS.is_total (IS.iset_total x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_total : s5i_total.
Lemma is_head__iset_total : forall x v, IS.is_head (IS.iset_total x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_total : s5i_total.
Lemma is_wbits__iset_total : forall x v, IS.is_wbits (IS.iset_total x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_total : s5i_total.
Lemma is_wsize__iset_total : forall x v, IS.is_wsize (IS.iset_total x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_total : s5i_total.
Lemma is_whave__iset_total : forall x v, IS.is_whave (IS.iset_total x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_total : s5i_total.
Lemma is_wnext__iset_total : forall x v, IS.is_wnext (IS.iset_total x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_total : s5i_total.
Lemma is_window__iset_total : forall x v, IS.is_window (IS.iset_total x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_total : s5i_total.
Lemma is_window_blk__iset_total : forall x v, IS.is_window_blk (IS.iset_total x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_total : s5i_total.
Lemma is_hold__iset_total : forall x v, IS.is_hold (IS.iset_total x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_total : s5i_total.
Lemma is_bits__iset_total : forall x v, IS.is_bits (IS.iset_total x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_total : s5i_total.
Lemma is_length__iset_total : forall x v, IS.is_length (IS.iset_total x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_total : s5i_total.
Lemma is_offset__iset_total : forall x v, IS.is_offset (IS.iset_total x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_total : s5i_total.
Lemma is_extra__iset_total : forall x v, IS.is_extra (IS.iset_total x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_total : s5i_total.
Lemma is_lencode__iset_total : forall x v, IS.is_lencode (IS.iset_total x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_total : s5i_total.
Lemma is_distcode__iset_total : forall x v, IS.is_distcode (IS.iset_total x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_total : s5i_total.
Lemma is_lenbits__iset_total : forall x v, IS.is_lenbits (IS.iset_total x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_total : s5i_total.
Lemma is_distbits__iset_total : forall x v, IS.is_distbits (IS.iset_total x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_total : s5i_total.
Lemma is_ncode__iset_total : forall x v, IS.is_ncode (IS.iset_total x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_total : s5i_total.
Lemma is_nlen__iset_total : forall x v, IS.is_nlen (IS.iset_total x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_total : s5i_total.
Lemma is_ndist__iset_total : forall x v, IS.is_ndist (IS.iset_total x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_total : s5i_total.
Lemma is_have__iset_total : forall x v, IS.is_have (IS.iset_total x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_total : s5i_total.
Lemma is_next__iset_total : forall x v, IS.is_next (IS.iset_total x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_total : s5i_total.
Lemma is_lens__iset_total : forall x v, IS.is_lens (IS.iset_total x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_total : s5i_total.
Lemma is_work__iset_total : forall x v, IS.is_work (IS.iset_total x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_total : s5i_total.
Lemma is_codes__iset_total : forall x v, IS.is_codes (IS.iset_total x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_total : s5i_total.
Lemma is_sane__iset_total : forall x v, IS.is_sane (IS.iset_total x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_total : s5i_total.
Lemma is_back__iset_total : forall x v, IS.is_back (IS.iset_total x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_total : s5i_total.
Lemma is_was__iset_total : forall x v, IS.is_was (IS.iset_total x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_total : s5i_total.
Lemma is_self_blk__iset_total : forall x v, IS.is_self_blk (IS.iset_total x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_total : s5i_total.
Lemma is_mode__iset_head : forall x v, IS.is_mode (IS.iset_head x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_head : s5i_head.
Lemma is_last__iset_head : forall x v, IS.is_last (IS.iset_head x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_head : s5i_head.
Lemma is_wrap__iset_head : forall x v, IS.is_wrap (IS.iset_head x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_head : s5i_head.
Lemma is_havedict__iset_head : forall x v, IS.is_havedict (IS.iset_head x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_head : s5i_head.
Lemma is_flags__iset_head : forall x v, IS.is_flags (IS.iset_head x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_head : s5i_head.
Lemma is_dmax__iset_head : forall x v, IS.is_dmax (IS.iset_head x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_head : s5i_head.
Lemma is_check__iset_head : forall x v, IS.is_check (IS.iset_head x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_head : s5i_head.
Lemma is_total__iset_head : forall x v, IS.is_total (IS.iset_head x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_head : s5i_head.
Lemma is_head__iset_head : forall x v, IS.is_head (IS.iset_head x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_head : s5i_head.
Lemma is_wbits__iset_head : forall x v, IS.is_wbits (IS.iset_head x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_head : s5i_head.
Lemma is_wsize__iset_head : forall x v, IS.is_wsize (IS.iset_head x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_head : s5i_head.
Lemma is_whave__iset_head : forall x v, IS.is_whave (IS.iset_head x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_head : s5i_head.
Lemma is_wnext__iset_head : forall x v, IS.is_wnext (IS.iset_head x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_head : s5i_head.
Lemma is_window__iset_head : forall x v, IS.is_window (IS.iset_head x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_head : s5i_head.
Lemma is_window_blk__iset_head : forall x v, IS.is_window_blk (IS.iset_head x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_head : s5i_head.
Lemma is_hold__iset_head : forall x v, IS.is_hold (IS.iset_head x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_head : s5i_head.
Lemma is_bits__iset_head : forall x v, IS.is_bits (IS.iset_head x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_head : s5i_head.
Lemma is_length__iset_head : forall x v, IS.is_length (IS.iset_head x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_head : s5i_head.
Lemma is_offset__iset_head : forall x v, IS.is_offset (IS.iset_head x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_head : s5i_head.
Lemma is_extra__iset_head : forall x v, IS.is_extra (IS.iset_head x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_head : s5i_head.
Lemma is_lencode__iset_head : forall x v, IS.is_lencode (IS.iset_head x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_head : s5i_head.
Lemma is_distcode__iset_head : forall x v, IS.is_distcode (IS.iset_head x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_head : s5i_head.
Lemma is_lenbits__iset_head : forall x v, IS.is_lenbits (IS.iset_head x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_head : s5i_head.
Lemma is_distbits__iset_head : forall x v, IS.is_distbits (IS.iset_head x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_head : s5i_head.
Lemma is_ncode__iset_head : forall x v, IS.is_ncode (IS.iset_head x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_head : s5i_head.
Lemma is_nlen__iset_head : forall x v, IS.is_nlen (IS.iset_head x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_head : s5i_head.
Lemma is_ndist__iset_head : forall x v, IS.is_ndist (IS.iset_head x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_head : s5i_head.
Lemma is_have__iset_head : forall x v, IS.is_have (IS.iset_head x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_head : s5i_head.
Lemma is_next__iset_head : forall x v, IS.is_next (IS.iset_head x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_head : s5i_head.
Lemma is_lens__iset_head : forall x v, IS.is_lens (IS.iset_head x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_head : s5i_head.
Lemma is_work__iset_head : forall x v, IS.is_work (IS.iset_head x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_head : s5i_head.
Lemma is_codes__iset_head : forall x v, IS.is_codes (IS.iset_head x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_head : s5i_head.
Lemma is_sane__iset_head : forall x v, IS.is_sane (IS.iset_head x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_head : s5i_head.
Lemma is_back__iset_head : forall x v, IS.is_back (IS.iset_head x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_head : s5i_head.
Lemma is_was__iset_head : forall x v, IS.is_was (IS.iset_head x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_head : s5i_head.
Lemma is_self_blk__iset_head : forall x v, IS.is_self_blk (IS.iset_head x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_head : s5i_head.
Lemma is_mode__iset_wbits : forall x v, IS.is_mode (IS.iset_wbits x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_wbits : s5i_wbits.
Lemma is_last__iset_wbits : forall x v, IS.is_last (IS.iset_wbits x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_wbits : s5i_wbits.
Lemma is_wrap__iset_wbits : forall x v, IS.is_wrap (IS.iset_wbits x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_wbits : s5i_wbits.
Lemma is_havedict__iset_wbits : forall x v, IS.is_havedict (IS.iset_wbits x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_wbits : s5i_wbits.
Lemma is_flags__iset_wbits : forall x v, IS.is_flags (IS.iset_wbits x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_wbits : s5i_wbits.
Lemma is_dmax__iset_wbits : forall x v, IS.is_dmax (IS.iset_wbits x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_wbits : s5i_wbits.
Lemma is_check__iset_wbits : forall x v, IS.is_check (IS.iset_wbits x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_wbits : s5i_wbits.
Lemma is_total__iset_wbits : forall x v, IS.is_total (IS.iset_wbits x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_wbits : s5i_wbits.
Lemma is_head__iset_wbits : forall x v, IS.is_head (IS.iset_wbits x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_wbits : s5i_wbits.
Lemma is_wbits__iset_wbits : forall x v, IS.is_wbits (IS.iset_wbits x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_wbits : s5i_wbits.
Lemma is_wsize__iset_wbits : forall x v, IS.is_wsize (IS.iset_wbits x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_wbits : s5i_wbits.
Lemma is_whave__iset_wbits : forall x v, IS.is_whave (IS.iset_wbits x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_wbits : s5i_wbits.
Lemma is_wnext__iset_wbits : forall x v, IS.is_wnext (IS.iset_wbits x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_wbits : s5i_wbits.
Lemma is_window__iset_wbits : forall x v, IS.is_window (IS.iset_wbits x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_wbits : s5i_wbits.
Lemma is_window_blk__iset_wbits : forall x v, IS.is_window_blk (IS.iset_wbits x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_wbits : s5i_wbits.
Lemma is_hold__iset_wbits : forall x v, IS.is_hold (IS.iset_wbits x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_wbits : s5i_wbits.
Lemma is_bits__iset_wbits : forall x v, IS.is_bits (IS.iset_wbits x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_wbits : s5i_wbits.
Lemma is_length__iset_wbits : forall x v, IS.is_length (IS.iset_wbits x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_wbits : s5i_wbits.
Lemma is_offset__iset_wbits : forall x v, IS.is_offset (IS.iset_wbits x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_wbits : s5i_wbits.
Lemma is_extra__iset_wbits : forall x v, IS.is_extra (IS.iset_wbits x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_wbits : s5i_wbits.
Lemma is_lencode__iset_wbits : forall x v, IS.is_lencode (IS.iset_wbits x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_wbits : s5i_wbits.
Lemma is_distcode__iset_wbits : forall x v, IS.is_distcode (IS.iset_wbits x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_wbits : s5i_wbits.
Lemma is_lenbits__iset_wbits : forall x v, IS.is_lenbits (IS.iset_wbits x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_wbits : s5i_wbits.
Lemma is_distbits__iset_wbits : forall x v, IS.is_distbits (IS.iset_wbits x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_wbits : s5i_wbits.
Lemma is_ncode__iset_wbits : forall x v, IS.is_ncode (IS.iset_wbits x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_wbits : s5i_wbits.
Lemma is_nlen__iset_wbits : forall x v, IS.is_nlen (IS.iset_wbits x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_wbits : s5i_wbits.
Lemma is_ndist__iset_wbits : forall x v, IS.is_ndist (IS.iset_wbits x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_wbits : s5i_wbits.
Lemma is_have__iset_wbits : forall x v, IS.is_have (IS.iset_wbits x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_wbits : s5i_wbits.
Lemma is_next__iset_wbits : forall x v, IS.is_next (IS.iset_wbits x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_wbits : s5i_wbits.
Lemma is_lens__iset_wbits : forall x v, IS.is_lens (IS.iset_wbits x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_wbits : s5i_wbits.
Lemma is_work__iset_wbits : forall x v, IS.is_work (IS.iset_wbits x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_wbits : s5i_wbits.
Lemma is_codes__iset_wbits : forall x v, IS.is_codes (IS.iset_wbits x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_wbits : s5i_wbits.
Lemma is_sane__iset_wbits : forall x v, IS.is_sane (IS.iset_wbits x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_wbits : s5i_wbits.
Lemma is_back__iset_wbits : forall x v, IS.is_back (IS.iset_wbits x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_wbits : s5i_wbits.
Lemma is_was__iset_wbits : forall x v, IS.is_was (IS.iset_wbits x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_wbits : s5i_wbits.
Lemma is_self_blk__iset_wbits : forall x v, IS.is_self_blk (IS.iset_wbits x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_wbits : s5i_wbits.
Lemma is_mode__iset_wsize : forall x v, IS.is_mode (IS.iset_wsize x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_wsize : s5i_wsize.
Lemma is_last__iset_wsize : forall x v, IS.is_last (IS.iset_wsize x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_wsize : s5i_wsize.
Lemma is_wrap__iset_wsize : forall x v, IS.is_wrap (IS.iset_wsize x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_wsize : s5i_wsize.
Lemma is_havedict__iset_wsize : forall x v, IS.is_havedict (IS.iset_wsize x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_wsize : s5i_wsize.
Lemma is_flags__iset_wsize : forall x v, IS.is_flags (IS.iset_wsize x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_wsize : s5i_wsize.
Lemma is_dmax__iset_wsize : forall x v, IS.is_dmax (IS.iset_wsize x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_wsize : s5i_wsize.
Lemma is_check__iset_wsize : forall x v, IS.is_check (IS.iset_wsize x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_wsize : s5i_wsize.
Lemma is_total__iset_wsize : forall x v, IS.is_total (IS.iset_wsize x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_wsize : s5i_wsize.
Lemma is_head__iset_wsize : forall x v, IS.is_head (IS.iset_wsize x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_wsize : s5i_wsize.
Lemma is_wbits__iset_wsize : forall x v, IS.is_wbits (IS.iset_wsize x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_wsize : s5i_wsize.
Lemma is_wsize__iset_wsize : forall x v, IS.is_wsize (IS.iset_wsize x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_wsize : s5i_wsize.
Lemma is_whave__iset_wsize : forall x v, IS.is_whave (IS.iset_wsize x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_wsize : s5i_wsize.
Lemma is_wnext__iset_wsize : forall x v, IS.is_wnext (IS.iset_wsize x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_wsize : s5i_wsize.
Lemma is_window__iset_wsize : forall x v, IS.is_window (IS.iset_wsize x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_wsize : s5i_wsize.
Lemma is_window_blk__iset_wsize : forall x v, IS.is_window_blk (IS.iset_wsize x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_wsize : s5i_wsize.
Lemma is_hold__iset_wsize : forall x v, IS.is_hold (IS.iset_wsize x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_wsize : s5i_wsize.
Lemma is_bits__iset_wsize : forall x v, IS.is_bits (IS.iset_wsize x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_wsize : s5i_wsize.
Lemma is_length__iset_wsize : forall x v, IS.is_length (IS.iset_wsize x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_wsize : s5i_wsize.
Lemma is_offset__iset_wsize : forall x v, IS.is_offset (IS.iset_wsize x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_wsize : s5i_wsize.
Lemma is_extra__iset_wsize : forall x v, IS.is_extra (IS.iset_wsize x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_wsize : s5i_wsize.
Lemma is_lencode__iset_wsize : forall x v, IS.is_lencode (IS.iset_wsize x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_wsize : s5i_wsize.
Lemma is_distcode__iset_wsize : forall x v, IS.is_distcode (IS.iset_wsize x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_wsize : s5i_wsize.
Lemma is_lenbits__iset_wsize : forall x v, IS.is_lenbits (IS.iset_wsize x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_wsize : s5i_wsize.
Lemma is_distbits__iset_wsize : forall x v, IS.is_distbits (IS.iset_wsize x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_wsize : s5i_wsize.
Lemma is_ncode__iset_wsize : forall x v, IS.is_ncode (IS.iset_wsize x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_wsize : s5i_wsize.
Lemma is_nlen__iset_wsize : forall x v, IS.is_nlen (IS.iset_wsize x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_wsize : s5i_wsize.
Lemma is_ndist__iset_wsize : forall x v, IS.is_ndist (IS.iset_wsize x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_wsize : s5i_wsize.
Lemma is_have__iset_wsize : forall x v, IS.is_have (IS.iset_wsize x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_wsize : s5i_wsize.
Lemma is_next__iset_wsize : forall x v, IS.is_next (IS.iset_wsize x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_wsize : s5i_wsize.
Lemma is_lens__iset_wsize : forall x v, IS.is_lens (IS.iset_wsize x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_wsize : s5i_wsize.
Lemma is_work__iset_wsize : forall x v, IS.is_work (IS.iset_wsize x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_wsize : s5i_wsize.
Lemma is_codes__iset_wsize : forall x v, IS.is_codes (IS.iset_wsize x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_wsize : s5i_wsize.
Lemma is_sane__iset_wsize : forall x v, IS.is_sane (IS.iset_wsize x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_wsize : s5i_wsize.
Lemma is_back__iset_wsize : forall x v, IS.is_back (IS.iset_wsize x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_wsize : s5i_wsize.
Lemma is_was__iset_wsize : forall x v, IS.is_was (IS.iset_wsize x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_wsize : s5i_wsize.
Lemma is_self_blk__iset_wsize : forall x v, IS.is_self_blk (IS.iset_wsize x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_wsize : s5i_wsize.
Lemma is_mode__iset_whave : forall x v, IS.is_mode (IS.iset_whave x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_whave : s5i_whave.
Lemma is_last__iset_whave : forall x v, IS.is_last (IS.iset_whave x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_whave : s5i_whave.
Lemma is_wrap__iset_whave : forall x v, IS.is_wrap (IS.iset_whave x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_whave : s5i_whave.
Lemma is_havedict__iset_whave : forall x v, IS.is_havedict (IS.iset_whave x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_whave : s5i_whave.
Lemma is_flags__iset_whave : forall x v, IS.is_flags (IS.iset_whave x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_whave : s5i_whave.
Lemma is_dmax__iset_whave : forall x v, IS.is_dmax (IS.iset_whave x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_whave : s5i_whave.
Lemma is_check__iset_whave : forall x v, IS.is_check (IS.iset_whave x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_whave : s5i_whave.
Lemma is_total__iset_whave : forall x v, IS.is_total (IS.iset_whave x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_whave : s5i_whave.
Lemma is_head__iset_whave : forall x v, IS.is_head (IS.iset_whave x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_whave : s5i_whave.
Lemma is_wbits__iset_whave : forall x v, IS.is_wbits (IS.iset_whave x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_whave : s5i_whave.
Lemma is_wsize__iset_whave : forall x v, IS.is_wsize (IS.iset_whave x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_whave : s5i_whave.
Lemma is_whave__iset_whave : forall x v, IS.is_whave (IS.iset_whave x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_whave : s5i_whave.
Lemma is_wnext__iset_whave : forall x v, IS.is_wnext (IS.iset_whave x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_whave : s5i_whave.
Lemma is_window__iset_whave : forall x v, IS.is_window (IS.iset_whave x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_whave : s5i_whave.
Lemma is_window_blk__iset_whave : forall x v, IS.is_window_blk (IS.iset_whave x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_whave : s5i_whave.
Lemma is_hold__iset_whave : forall x v, IS.is_hold (IS.iset_whave x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_whave : s5i_whave.
Lemma is_bits__iset_whave : forall x v, IS.is_bits (IS.iset_whave x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_whave : s5i_whave.
Lemma is_length__iset_whave : forall x v, IS.is_length (IS.iset_whave x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_whave : s5i_whave.
Lemma is_offset__iset_whave : forall x v, IS.is_offset (IS.iset_whave x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_whave : s5i_whave.
Lemma is_extra__iset_whave : forall x v, IS.is_extra (IS.iset_whave x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_whave : s5i_whave.
Lemma is_lencode__iset_whave : forall x v, IS.is_lencode (IS.iset_whave x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_whave : s5i_whave.
Lemma is_distcode__iset_whave : forall x v, IS.is_distcode (IS.iset_whave x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_whave : s5i_whave.
Lemma is_lenbits__iset_whave : forall x v, IS.is_lenbits (IS.iset_whave x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_whave : s5i_whave.
Lemma is_distbits__iset_whave : forall x v, IS.is_distbits (IS.iset_whave x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_whave : s5i_whave.
Lemma is_ncode__iset_whave : forall x v, IS.is_ncode (IS.iset_whave x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_whave : s5i_whave.
Lemma is_nlen__iset_whave : forall x v, IS.is_nlen (IS.iset_whave x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_whave : s5i_whave.
Lemma is_ndist__iset_whave : forall x v, IS.is_ndist (IS.iset_whave x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_whave : s5i_whave.
Lemma is_have__iset_whave : forall x v, IS.is_have (IS.iset_whave x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_whave : s5i_whave.
Lemma is_next__iset_whave : forall x v, IS.is_next (IS.iset_whave x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_whave : s5i_whave.
Lemma is_lens__iset_whave : forall x v, IS.is_lens (IS.iset_whave x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_whave : s5i_whave.
Lemma is_work__iset_whave : forall x v, IS.is_work (IS.iset_whave x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_whave : s5i_whave.
Lemma is_codes__iset_whave : forall x v, IS.is_codes (IS.iset_whave x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_whave : s5i_whave.
Lemma is_sane__iset_whave : forall x v, IS.is_sane (IS.iset_whave x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_whave : s5i_whave.
Lemma is_back__iset_whave : forall x v, IS.is_back (IS.iset_whave x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_whave : s5i_whave.
Lemma is_was__iset_whave : forall x v, IS.is_was (IS.iset_whave x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_whave : s5i_whave.
Lemma is_self_blk__iset_whave : forall x v, IS.is_self_blk (IS.iset_whave x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_whave : s5i_whave.
Lemma is_mode__iset_wnext : forall x v, IS.is_mode (IS.iset_wnext x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_wnext : s5i_wnext.
Lemma is_last__iset_wnext : forall x v, IS.is_last (IS.iset_wnext x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_wnext : s5i_wnext.
Lemma is_wrap__iset_wnext : forall x v, IS.is_wrap (IS.iset_wnext x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_wnext : s5i_wnext.
Lemma is_havedict__iset_wnext : forall x v, IS.is_havedict (IS.iset_wnext x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_wnext : s5i_wnext.
Lemma is_flags__iset_wnext : forall x v, IS.is_flags (IS.iset_wnext x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_wnext : s5i_wnext.
Lemma is_dmax__iset_wnext : forall x v, IS.is_dmax (IS.iset_wnext x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_wnext : s5i_wnext.
Lemma is_check__iset_wnext : forall x v, IS.is_check (IS.iset_wnext x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_wnext : s5i_wnext.
Lemma is_total__iset_wnext : forall x v, IS.is_total (IS.iset_wnext x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_wnext : s5i_wnext.
Lemma is_head__iset_wnext : forall x v, IS.is_head (IS.iset_wnext x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_wnext : s5i_wnext.
Lemma is_wbits__iset_wnext : forall x v, IS.is_wbits (IS.iset_wnext x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_wnext : s5i_wnext.
Lemma is_wsize__iset_wnext : forall x v, IS.is_wsize (IS.iset_wnext x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_wnext : s5i_wnext.
Lemma is_whave__iset_wnext : forall x v, IS.is_whave (IS.iset_wnext x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_wnext : s5i_wnext.
Lemma is_wnext__iset_wnext : forall x v, IS.is_wnext (IS.iset_wnext x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_wnext : s5i_wnext.
Lemma is_window__iset_wnext : forall x v, IS.is_window (IS.iset_wnext x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_wnext : s5i_wnext.
Lemma is_window_blk__iset_wnext : forall x v, IS.is_window_blk (IS.iset_wnext x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_wnext : s5i_wnext.
Lemma is_hold__iset_wnext : forall x v, IS.is_hold (IS.iset_wnext x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_wnext : s5i_wnext.
Lemma is_bits__iset_wnext : forall x v, IS.is_bits (IS.iset_wnext x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_wnext : s5i_wnext.
Lemma is_length__iset_wnext : forall x v, IS.is_length (IS.iset_wnext x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_wnext : s5i_wnext.
Lemma is_offset__iset_wnext : forall x v, IS.is_offset (IS.iset_wnext x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_wnext : s5i_wnext.
Lemma is_extra__iset_wnext : forall x v, IS.is_extra (IS.iset_wnext x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_wnext : s5i_wnext.
Lemma is_lencode__iset_wnext : forall x v, IS.is_lencode (IS.iset_wnext x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_wnext : s5i_wnext.
Lemma is_distcode__iset_wnext : forall x v, IS.is_distcode (IS.iset_wnext x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_wnext : s5i_wnext.
Lemma is_lenbits__iset_wnext : forall x v, IS.is_lenbits (IS.iset_wnext x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_wnext : s5i_wnext.
Lemma is_distbits__iset_wnext : forall x v, IS.is_distbits (IS.iset_wnext x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_wnext : s5i_wnext.
Lemma is_ncode__iset_wnext : forall x v, IS.is_ncode (IS.iset_wnext x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_wnext : s5i_wnext.
Lemma is_nlen__iset_wnext : forall x v, IS.is_nlen (IS.iset_wnext x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_wnext : s5i_wnext.
Lemma is_ndist__iset_wnext : forall x v, IS.is_ndist (IS.iset_wnext x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_wnext : s5i_wnext.
Lemma is_have__iset_wnext : forall x v, IS.is_have (IS.iset_wnext x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_wnext : s5i_wnext.
Lemma is_next__iset_wnext : forall x v, IS.is_next (IS.iset_wnext x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_wnext : s5i_wnext.
Lemma is_lens__iset_wnext : forall x v, IS.is_lens (IS.iset_wnext x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_wnext : s5i_wnext.
Lemma is_work__iset_wnext : forall x v, IS.is_work (IS.iset_wnext x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_wnext : s5i_wnext.
Lemma is_codes__iset_wnext : forall x v, IS.is_codes (IS.iset_wnext x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_wnext : s5i_wnext.
Lemma is_sane__iset_wnext : forall x v, IS.is_sane (IS.iset_wnext x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_wnext : s5i_wnext.
Lemma is_back__iset_wnext : forall x v, IS.is_back (IS.iset_wnext x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_wnext : s5i_wnext.
Lemma is_was__iset_wnext : forall x v, IS.is_was (IS.iset_wnext x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_wnext : s5i_wnext.
Lemma is_self_blk__iset_wnext : forall x v, IS.is_self_blk (IS.iset_wnext x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_wnext : s5i_wnext.
Lemma is_mode__iset_window : forall x v, IS.is_mode (IS.iset_window x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_window : s5i_window.
Lemma is_last__iset_window : forall x v, IS.is_last (IS.iset_window x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_window : s5i_window.
Lemma is_wrap__iset_window : forall x v, IS.is_wrap (IS.iset_window x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_window : s5i_window.
Lemma is_havedict__iset_window : forall x v, IS.is_havedict (IS.iset_window x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_window : s5i_window.
Lemma is_flags__iset_window : forall x v, IS.is_flags (IS.iset_window x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_window : s5i_window.
Lemma is_dmax__iset_window : forall x v, IS.is_dmax (IS.iset_window x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_window : s5i_window.
Lemma is_check__iset_window : forall x v, IS.is_check (IS.iset_window x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_window : s5i_window.
Lemma is_total__iset_window : forall x v, IS.is_total (IS.iset_window x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_window : s5i_window.
Lemma is_head__iset_window : forall x v, IS.is_head (IS.iset_window x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_window : s5i_window.
Lemma is_wbits__iset_window : forall x v, IS.is_wbits (IS.iset_window x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_window : s5i_window.
Lemma is_wsize__iset_window : forall x v, IS.is_wsize (IS.iset_window x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_window : s5i_window.
Lemma is_whave__iset_window : forall x v, IS.is_whave (IS.iset_window x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_window : s5i_window.
Lemma is_wnext__iset_window : forall x v, IS.is_wnext (IS.iset_window x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_window : s5i_window.
Lemma is_window__iset_window : forall x v, IS.is_window (IS.iset_window x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_window : s5i_window.
Lemma is_window_blk__iset_window : forall x v, IS.is_window_blk (IS.iset_window x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_window : s5i_window.
Lemma is_hold__iset_window : forall x v, IS.is_hold (IS.iset_window x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_window : s5i_window.
Lemma is_bits__iset_window : forall x v, IS.is_bits (IS.iset_window x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_window : s5i_window.
Lemma is_length__iset_window : forall x v, IS.is_length (IS.iset_window x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_window : s5i_window.
Lemma is_offset__iset_window : forall x v, IS.is_offset (IS.iset_window x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_window : s5i_window.
Lemma is_extra__iset_window : forall x v, IS.is_extra (IS.iset_window x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_window : s5i_window.
Lemma is_lencode__iset_window : forall x v, IS.is_lencode (IS.iset_window x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_window : s5i_window.
Lemma is_distcode__iset_window : forall x v, IS.is_distcode (IS.iset_window x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_window : s5i_window.
Lemma is_lenbits__iset_window : forall x v, IS.is_lenbits (IS.iset_window x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_window : s5i_window.
Lemma is_distbits__iset_window : forall x v, IS.is_distbits (IS.iset_window x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_window : s5i_window.
Lemma is_ncode__iset_window : forall x v, IS.is_ncode (IS.iset_window x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_window : s5i_window.
Lemma is_nlen__iset_window : forall x v, IS.is_nlen (IS.iset_window x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_window : s5i_window.
Lemma is_ndist__iset_window : forall x v, IS.is_ndist (IS.iset_window x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_window : s5i_window.
Lemma is_have__iset_window : forall x v, IS.is_have (IS.iset_window x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_window : s5i_window.
Lemma is_next__iset_window : forall x v, IS.is_next (IS.iset_window x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_window : s5i_window.
Lemma is_lens__iset_window : forall x v, IS.is_lens (IS.iset_window x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_window : s5i_window.
Lemma is_work__iset_window : forall x v, IS.is_work (IS.iset_window x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_window : s5i_window.
Lemma is_codes__iset_window : forall x v, IS.is_codes (IS.iset_window x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_window : s5i_window.
Lemma is_sane__iset_window : forall x v, IS.is_sane (IS.iset_window x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_window : s5i_window.
Lemma is_back__iset_window : forall x v, IS.is_back (IS.iset_window x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_window : s5i_window.
Lemma is_was__iset_window : forall x v, IS.is_was (IS.iset_window x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_window : s5i_window.
Lemma is_self_blk__iset_window : forall x v, IS.is_self_blk (IS.iset_window x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_window : s5i_window.
Lemma is_mode__iset_window_blk : forall x v, IS.is_mode (IS.iset_window_blk x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_window_blk : s5i_window_blk.
Lemma is_last__iset_window_blk : forall x v, IS.is_last (IS.iset_window_blk x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_window_blk : s5i_window_blk.
Lemma is_wrap__iset_window_blk : forall x v, IS.is_wrap (IS.iset_window_blk x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_window_blk : s5i_window_blk.
Lemma is_havedict__iset_window_blk : forall x v, IS.is_havedict (IS.iset_window_blk x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_window_blk : s5i_window_blk.
Lemma is_flags__iset_window_blk : forall x v, IS.is_flags (IS.iset_window_blk x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_window_blk : s5i_window_blk.
Lemma is_dmax__iset_window_blk : forall x v, IS.is_dmax (IS.iset_window_blk x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_window_blk : s5i_window_blk.
Lemma is_check__iset_window_blk : forall x v, IS.is_check (IS.iset_window_blk x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_window_blk : s5i_window_blk.
Lemma is_total__iset_window_blk : forall x v, IS.is_total (IS.iset_window_blk x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_window_blk : s5i_window_blk.
Lemma is_head__iset_window_blk : forall x v, IS.is_head (IS.iset_window_blk x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_window_blk : s5i_window_blk.
Lemma is_wbits__iset_window_blk : forall x v, IS.is_wbits (IS.iset_window_blk x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_window_blk : s5i_window_blk.
Lemma is_wsize__iset_window_blk : forall x v, IS.is_wsize (IS.iset_window_blk x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_window_blk : s5i_window_blk.
Lemma is_whave__iset_window_blk : forall x v, IS.is_whave (IS.iset_window_blk x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_window_blk : s5i_window_blk.
Lemma is_wnext__iset_window_blk : forall x v, IS.is_wnext (IS.iset_window_blk x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_window_blk : s5i_window_blk.
Lemma is_window__iset_window_blk : forall x v, IS.is_window (IS.iset_window_blk x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_window_blk : s5i_window_blk.
Lemma is_window_blk__iset_window_blk : forall x v, IS.is_window_blk (IS.iset_window_blk x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_window_blk : s5i_window_blk.
Lemma is_hold__iset_window_blk : forall x v, IS.is_hold (IS.iset_window_blk x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_window_blk : s5i_window_blk.
Lemma is_bits__iset_window_blk : forall x v, IS.is_bits (IS.iset_window_blk x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_window_blk : s5i_window_blk.
Lemma is_length__iset_window_blk : forall x v, IS.is_length (IS.iset_window_blk x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_window_blk : s5i_window_blk.
Lemma is_offset__iset_window_blk : forall x v, IS.is_offset (IS.iset_window_blk x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_window_blk : s5i_window_blk.
Lemma is_extra__iset_window_blk : forall x v, IS.is_extra (IS.iset_window_blk x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_window_blk : s5i_window_blk.
Lemma is_lencode__iset_window_blk : forall x v, IS.is_lencode (IS.iset_window_blk x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_window_blk : s5i_window_blk.
Lemma is_distcode__iset_window_blk : forall x v, IS.is_distcode (IS.iset_window_blk x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_window_blk : s5i_window_blk.
Lemma is_lenbits__iset_window_blk : forall x v, IS.is_lenbits (IS.iset_window_blk x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_window_blk : s5i_window_blk.
Lemma is_distbits__iset_window_blk : forall x v, IS.is_distbits (IS.iset_window_blk x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_window_blk : s5i_window_blk.
Lemma is_ncode__iset_window_blk : forall x v, IS.is_ncode (IS.iset_window_blk x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_window_blk : s5i_window_blk.
Lemma is_nlen__iset_window_blk : forall x v, IS.is_nlen (IS.iset_window_blk x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_window_blk : s5i_window_blk.
Lemma is_ndist__iset_window_blk : forall x v, IS.is_ndist (IS.iset_window_blk x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_window_blk : s5i_window_blk.
Lemma is_have__iset_window_blk : forall x v, IS.is_have (IS.iset_window_blk x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_window_blk : s5i_window_blk.
Lemma is_next__iset_window_blk : forall x v, IS.is_next (IS.iset_window_blk x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_window_blk : s5i_window_blk.
Lemma is_lens__iset_window_blk : forall x v, IS.is_lens (IS.iset_window_blk x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_window_blk : s5i_window_blk.
Lemma is_work__iset_window_blk : forall x v, IS.is_work (IS.iset_window_blk x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_window_blk : s5i_window_blk.
Lemma is_codes__iset_window_blk : forall x v, IS.is_codes (IS.iset_window_blk x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_window_blk : s5i_window_blk.
Lemma is_sane__iset_window_blk : forall x v, IS.is_sane (IS.iset_window_blk x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_window_blk : s5i_window_blk.
Lemma is_back__iset_window_blk : forall x v, IS.is_back (IS.iset_window_blk x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_window_blk : s5i_window_blk.
Lemma is_was__iset_window_blk : forall x v, IS.is_was (IS.iset_window_blk x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_window_blk : s5i_window_blk.
Lemma is_self_blk__iset_window_blk : forall x v, IS.is_self_blk (IS.iset_window_blk x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_window_blk : s5i_window_blk.
Lemma is_mode__iset_hold : forall x v, IS.is_mode (IS.iset_hold x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_hold : s5i_hold.
Lemma is_last__iset_hold : forall x v, IS.is_last (IS.iset_hold x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_hold : s5i_hold.
Lemma is_wrap__iset_hold : forall x v, IS.is_wrap (IS.iset_hold x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_hold : s5i_hold.
Lemma is_havedict__iset_hold : forall x v, IS.is_havedict (IS.iset_hold x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_hold : s5i_hold.
Lemma is_flags__iset_hold : forall x v, IS.is_flags (IS.iset_hold x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_hold : s5i_hold.
Lemma is_dmax__iset_hold : forall x v, IS.is_dmax (IS.iset_hold x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_hold : s5i_hold.
Lemma is_check__iset_hold : forall x v, IS.is_check (IS.iset_hold x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_hold : s5i_hold.
Lemma is_total__iset_hold : forall x v, IS.is_total (IS.iset_hold x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_hold : s5i_hold.
Lemma is_head__iset_hold : forall x v, IS.is_head (IS.iset_hold x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_hold : s5i_hold.
Lemma is_wbits__iset_hold : forall x v, IS.is_wbits (IS.iset_hold x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_hold : s5i_hold.
Lemma is_wsize__iset_hold : forall x v, IS.is_wsize (IS.iset_hold x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_hold : s5i_hold.
Lemma is_whave__iset_hold : forall x v, IS.is_whave (IS.iset_hold x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_hold : s5i_hold.
Lemma is_wnext__iset_hold : forall x v, IS.is_wnext (IS.iset_hold x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_hold : s5i_hold.
Lemma is_window__iset_hold : forall x v, IS.is_window (IS.iset_hold x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_hold : s5i_hold.
Lemma is_window_blk__iset_hold : forall x v, IS.is_window_blk (IS.iset_hold x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_hold : s5i_hold.
Lemma is_hold__iset_hold : forall x v, IS.is_hold (IS.iset_hold x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_hold : s5i_hold.
Lemma is_bits__iset_hold : forall x v, IS.is_bits (IS.iset_hold x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_hold : s5i_hold.
Lemma is_length__iset_hold : forall x v, IS.is_length (IS.iset_hold x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_hold : s5i_hold.
Lemma is_offset__iset_hold : forall x v, IS.is_offset (IS.iset_hold x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_hold : s5i_hold.
Lemma is_extra__iset_hold : forall x v, IS.is_extra (IS.iset_hold x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_hold : s5i_hold.
Lemma is_lencode__iset_hold : forall x v, IS.is_lencode (IS.iset_hold x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_hold : s5i_hold.
Lemma is_distcode__iset_hold : forall x v, IS.is_distcode (IS.iset_hold x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_hold : s5i_hold.
Lemma is_lenbits__iset_hold : forall x v, IS.is_lenbits (IS.iset_hold x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_hold : s5i_hold.
Lemma is_distbits__iset_hold : forall x v, IS.is_distbits (IS.iset_hold x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_hold : s5i_hold.
Lemma is_ncode__iset_hold : forall x v, IS.is_ncode (IS.iset_hold x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_hold : s5i_hold.
Lemma is_nlen__iset_hold : forall x v, IS.is_nlen (IS.iset_hold x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_hold : s5i_hold.
Lemma is_ndist__iset_hold : forall x v, IS.is_ndist (IS.iset_hold x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_hold : s5i_hold.
Lemma is_have__iset_hold : forall x v, IS.is_have (IS.iset_hold x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_hold : s5i_hold.
Lemma is_next__iset_hold : forall x v, IS.is_next (IS.iset_hold x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_hold : s5i_hold.
Lemma is_lens__iset_hold : forall x v, IS.is_lens (IS.iset_hold x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_hold : s5i_hold.
Lemma is_work__iset_hold : forall x v, IS.is_work (IS.iset_hold x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_hold : s5i_hold.
Lemma is_codes__iset_hold : forall x v, IS.is_codes (IS.iset_hold x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_hold : s5i_hold.
Lemma is_sane__iset_hold : forall x v, IS.is_sane (IS.iset_hold x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_hold : s5i_hold.
Lemma is_back__iset_hold : forall x v, IS.is_back (IS.iset_hold x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_hold : s5i_hold.
Lemma is_was__iset_hold : forall x v, IS.is_was (IS.iset_hold x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_hold : s5i_hold.
Lemma is_self_blk__iset_hold : forall x v, IS.is_self_blk (IS.iset_hold x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_hold : s5i_hold.
Lemma is_mode__iset_bits : forall x v, IS.is_mode (IS.iset_bits x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_bits : s5i_bits.
Lemma is_last__iset_bits : forall x v, IS.is_last (IS.iset_bits x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_bits : s5i_bits.
Lemma is_wrap__iset_bits : forall x v, IS.is_wrap (IS.iset_bits x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_bits : s5i_bits.
Lemma is_havedict__iset_bits : forall x v, IS.is_havedict (IS.iset_bits x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_bits : s5i_bits.
Lemma is_flags__iset_bits : forall x v, IS.is_flags (IS.iset_bits x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_bits : s5i_bits.
Lemma is_dmax__iset_bits : forall x v, IS.is_dmax (IS.iset_bits x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_bits : s5i_bits.
Lemma is_check__iset_bits : forall x v, IS.is_check (IS.iset_bits x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_bits : s5i_bits.
Lemma is_total__iset_bits : forall x v, IS.is_total (IS.iset_bits x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_bits : s5i_bits.
Lemma is_head__iset_bits : forall x v, IS.is_head (IS.iset_bits x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_bits : s5i_bits.
Lemma is_wbits__iset_bits : forall x v, IS.is_wbits (IS.iset_bits x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_bits : s5i_bits.
Lemma is_wsize__iset_bits : forall x v, IS.is_wsize (IS.iset_bits x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_bits : s5i_bits.
Lemma is_whave__iset_bits : forall x v, IS.is_whave (IS.iset_bits x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_bits : s5i_bits.
Lemma is_wnext__iset_bits : forall x v, IS.is_wnext (IS.iset_bits x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_bits : s5i_bits.
Lemma is_window__iset_bits : forall x v, IS.is_window (IS.iset_bits x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_bits : s5i_bits.
Lemma is_window_blk__iset_bits : forall x v, IS.is_window_blk (IS.iset_bits x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_bits : s5i_bits.
Lemma is_hold__iset_bits : forall x v, IS.is_hold (IS.iset_bits x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_bits : s5i_bits.
Lemma is_bits__iset_bits : forall x v, IS.is_bits (IS.iset_bits x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_bits : s5i_bits.
Lemma is_length__iset_bits : forall x v, IS.is_length (IS.iset_bits x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_bits : s5i_bits.
Lemma is_offset__iset_bits : forall x v, IS.is_offset (IS.iset_bits x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_bits : s5i_bits.
Lemma is_extra__iset_bits : forall x v, IS.is_extra (IS.iset_bits x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_bits : s5i_bits.
Lemma is_lencode__iset_bits : forall x v, IS.is_lencode (IS.iset_bits x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_bits : s5i_bits.
Lemma is_distcode__iset_bits : forall x v, IS.is_distcode (IS.iset_bits x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_bits : s5i_bits.
Lemma is_lenbits__iset_bits : forall x v, IS.is_lenbits (IS.iset_bits x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_bits : s5i_bits.
Lemma is_distbits__iset_bits : forall x v, IS.is_distbits (IS.iset_bits x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_bits : s5i_bits.
Lemma is_ncode__iset_bits : forall x v, IS.is_ncode (IS.iset_bits x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_bits : s5i_bits.
Lemma is_nlen__iset_bits : forall x v, IS.is_nlen (IS.iset_bits x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_bits : s5i_bits.
Lemma is_ndist__iset_bits : forall x v, IS.is_ndist (IS.iset_bits x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_bits : s5i_bits.
Lemma is_have__iset_bits : forall x v, IS.is_have (IS.iset_bits x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_bits : s5i_bits.
Lemma is_next__iset_bits : forall x v, IS.is_next (IS.iset_bits x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_bits : s5i_bits.
Lemma is_lens__iset_bits : forall x v, IS.is_lens (IS.iset_bits x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_bits : s5i_bits.
Lemma is_work__iset_bits : forall x v, IS.is_work (IS.iset_bits x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_bits : s5i_bits.
Lemma is_codes__iset_bits : forall x v, IS.is_codes (IS.iset_bits x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_bits : s5i_bits.
Lemma is_sane__iset_bits : forall x v, IS.is_sane (IS.iset_bits x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_bits : s5i_bits.
Lemma is_back__iset_bits : forall x v, IS.is_back (IS.iset_bits x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_bits : s5i_bits.
Lemma is_was__iset_bits : forall x v, IS.is_was (IS.iset_bits x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_bits : s5i_bits.
Lemma is_self_blk__iset_bits : forall x v, IS.is_self_blk (IS.iset_bits x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_bits : s5i_bits.
Lemma is_mode__iset_length : forall x v, IS.is_mode (IS.iset_length x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_length : s5i_length.
Lemma is_last__iset_length : forall x v, IS.is_last (IS.iset_length x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_length : s5i_length.
Lemma is_wrap__iset_length : forall x v, IS.is_wrap (IS.iset_length x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_length : s5i_length.
Lemma is_havedict__iset_length : forall x v, IS.is_havedict (IS.iset_length x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_length : s5i_length.
Lemma is_flags__iset_length : forall x v, IS.is_flags (IS.iset_length x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_length : s5i_length.
Lemma is_dmax__iset_length : forall x v, IS.is_dmax (IS.iset_length x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_length : s5i_length.
Lemma is_check__iset_length : forall x v, IS.is_check (IS.iset_length x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_length : s5i_length.
Lemma is_total__iset_length : forall x v, IS.is_total (IS.iset_length x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_length : s5i_length.
Lemma is_head__iset_length : forall x v, IS.is_head (IS.iset_length x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_length : s5i_length.
Lemma is_wbits__iset_length : forall x v, IS.is_wbits (IS.iset_length x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_length : s5i_length.
Lemma is_wsize__iset_length : forall x v, IS.is_wsize (IS.iset_length x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_length : s5i_length.
Lemma is_whave__iset_length : forall x v, IS.is_whave (IS.iset_length x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_length : s5i_length.
Lemma is_wnext__iset_length : forall x v, IS.is_wnext (IS.iset_length x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_length : s5i_length.
Lemma is_window__iset_length : forall x v, IS.is_window (IS.iset_length x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_length : s5i_length.
Lemma is_window_blk__iset_length : forall x v, IS.is_window_blk (IS.iset_length x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_length : s5i_length.
Lemma is_hold__iset_length : forall x v, IS.is_hold (IS.iset_length x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_length : s5i_length.
Lemma is_bits__iset_length : forall x v, IS.is_bits (IS.iset_length x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_length : s5i_length.
Lemma is_length__iset_length : forall x v, IS.is_length (IS.iset_length x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_length : s5i_length.
Lemma is_offset__iset_length : forall x v, IS.is_offset (IS.iset_length x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_length : s5i_length.
Lemma is_extra__iset_length : forall x v, IS.is_extra (IS.iset_length x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_length : s5i_length.
Lemma is_lencode__iset_length : forall x v, IS.is_lencode (IS.iset_length x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_length : s5i_length.
Lemma is_distcode__iset_length : forall x v, IS.is_distcode (IS.iset_length x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_length : s5i_length.
Lemma is_lenbits__iset_length : forall x v, IS.is_lenbits (IS.iset_length x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_length : s5i_length.
Lemma is_distbits__iset_length : forall x v, IS.is_distbits (IS.iset_length x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_length : s5i_length.
Lemma is_ncode__iset_length : forall x v, IS.is_ncode (IS.iset_length x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_length : s5i_length.
Lemma is_nlen__iset_length : forall x v, IS.is_nlen (IS.iset_length x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_length : s5i_length.
Lemma is_ndist__iset_length : forall x v, IS.is_ndist (IS.iset_length x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_length : s5i_length.
Lemma is_have__iset_length : forall x v, IS.is_have (IS.iset_length x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_length : s5i_length.
Lemma is_next__iset_length : forall x v, IS.is_next (IS.iset_length x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_length : s5i_length.
Lemma is_lens__iset_length : forall x v, IS.is_lens (IS.iset_length x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_length : s5i_length.
Lemma is_work__iset_length : forall x v, IS.is_work (IS.iset_length x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_length : s5i_length.
Lemma is_codes__iset_length : forall x v, IS.is_codes (IS.iset_length x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_length : s5i_length.
Lemma is_sane__iset_length : forall x v, IS.is_sane (IS.iset_length x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_length : s5i_length.
Lemma is_back__iset_length : forall x v, IS.is_back (IS.iset_length x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_length : s5i_length.
Lemma is_was__iset_length : forall x v, IS.is_was (IS.iset_length x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_length : s5i_length.
Lemma is_self_blk__iset_length : forall x v, IS.is_self_blk (IS.iset_length x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_length : s5i_length.
Lemma is_mode__iset_offset : forall x v, IS.is_mode (IS.iset_offset x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_offset : s5i_offset.
Lemma is_last__iset_offset : forall x v, IS.is_last (IS.iset_offset x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_offset : s5i_offset.
Lemma is_wrap__iset_offset : forall x v, IS.is_wrap (IS.iset_offset x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_offset : s5i_offset.
Lemma is_havedict__iset_offset : forall x v, IS.is_havedict (IS.iset_offset x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_offset : s5i_offset.
Lemma is_flags__iset_offset : forall x v, IS.is_flags (IS.iset_offset x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_offset : s5i_offset.
Lemma is_dmax__iset_offset : forall x v, IS.is_dmax (IS.iset_offset x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_offset : s5i_offset.
Lemma is_check__iset_offset : forall x v, IS.is_check (IS.iset_offset x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_offset : s5i_offset.
Lemma is_total__iset_offset : forall x v, IS.is_total (IS.iset_offset x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_offset : s5i_offset.
Lemma is_head__iset_offset : forall x v, IS.is_head (IS.iset_offset x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_offset : s5i_offset.
Lemma is_wbits__iset_offset : forall x v, IS.is_wbits (IS.iset_offset x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_offset : s5i_offset.
Lemma is_wsize__iset_offset : forall x v, IS.is_wsize (IS.iset_offset x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_offset : s5i_offset.
Lemma is_whave__iset_offset : forall x v, IS.is_whave (IS.iset_offset x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_offset : s5i_offset.
Lemma is_wnext__iset_offset : forall x v, IS.is_wnext (IS.iset_offset x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_offset : s5i_offset.
Lemma is_window__iset_offset : forall x v, IS.is_window (IS.iset_offset x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_offset : s5i_offset.
Lemma is_window_blk__iset_offset : forall x v, IS.is_window_blk (IS.iset_offset x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_offset : s5i_offset.
Lemma is_hold__iset_offset : forall x v, IS.is_hold (IS.iset_offset x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_offset : s5i_offset.
Lemma is_bits__iset_offset : forall x v, IS.is_bits (IS.iset_offset x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_offset : s5i_offset.
Lemma is_length__iset_offset : forall x v, IS.is_length (IS.iset_offset x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_offset : s5i_offset.
Lemma is_offset__iset_offset : forall x v, IS.is_offset (IS.iset_offset x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_offset : s5i_offset.
Lemma is_extra__iset_offset : forall x v, IS.is_extra (IS.iset_offset x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_offset : s5i_offset.
Lemma is_lencode__iset_offset : forall x v, IS.is_lencode (IS.iset_offset x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_offset : s5i_offset.
Lemma is_distcode__iset_offset : forall x v, IS.is_distcode (IS.iset_offset x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_offset : s5i_offset.
Lemma is_lenbits__iset_offset : forall x v, IS.is_lenbits (IS.iset_offset x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_offset : s5i_offset.
Lemma is_distbits__iset_offset : forall x v, IS.is_distbits (IS.iset_offset x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_offset : s5i_offset.
Lemma is_ncode__iset_offset : forall x v, IS.is_ncode (IS.iset_offset x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_offset : s5i_offset.
Lemma is_nlen__iset_offset : forall x v, IS.is_nlen (IS.iset_offset x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_offset : s5i_offset.
Lemma is_ndist__iset_offset : forall x v, IS.is_ndist (IS.iset_offset x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_offset : s5i_offset.
Lemma is_have__iset_offset : forall x v, IS.is_have (IS.iset_offset x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_offset : s5i_offset.
Lemma is_next__iset_offset : forall x v, IS.is_next (IS.iset_offset x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_offset : s5i_offset.
Lemma is_lens__iset_offset : forall x v, IS.is_lens (IS.iset_offset x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_offset : s5i_offset.
Lemma is_work__iset_offset : forall x v, IS.is_work (IS.iset_offset x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_offset : s5i_offset.
Lemma is_codes__iset_offset : forall x v, IS.is_codes (IS.iset_offset x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_offset : s5i_offset.
Lemma is_sane__iset_offset : forall x v, IS.is_sane (IS.iset_offset x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_offset : s5i_offset.
Lemma is_back__iset_offset : forall x v, IS.is_back (IS.iset_offset x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_offset : s5i_offset.
Lemma is_was__iset_offset : forall x v, IS.is_was (IS.iset_offset x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_offset : s5i_offset.
Lemma is_self_blk__iset_offset : forall x v, IS.is_self_blk (IS.iset_offset x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_offset : s5i_offset.
Lemma is_mode__iset_extra : forall x v, IS.is_mode (IS.iset_extra x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_extra : s5i_extra.
Lemma is_last__iset_extra : forall x v, IS.is_last (IS.iset_extra x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_extra : s5i_extra.
Lemma is_wrap__iset_extra : forall x v, IS.is_wrap (IS.iset_extra x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_extra : s5i_extra.
Lemma is_havedict__iset_extra : forall x v, IS.is_havedict (IS.iset_extra x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_extra : s5i_extra.
Lemma is_flags__iset_extra : forall x v, IS.is_flags (IS.iset_extra x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_extra : s5i_extra.
Lemma is_dmax__iset_extra : forall x v, IS.is_dmax (IS.iset_extra x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_extra : s5i_extra.
Lemma is_check__iset_extra : forall x v, IS.is_check (IS.iset_extra x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_extra : s5i_extra.
Lemma is_total__iset_extra : forall x v, IS.is_total (IS.iset_extra x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_extra : s5i_extra.
Lemma is_head__iset_extra : forall x v, IS.is_head (IS.iset_extra x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_extra : s5i_extra.
Lemma is_wbits__iset_extra : forall x v, IS.is_wbits (IS.iset_extra x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_extra : s5i_extra.
Lemma is_wsize__iset_extra : forall x v, IS.is_wsize (IS.iset_extra x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_extra : s5i_extra.
Lemma is_whave__iset_extra : forall x v, IS.is_whave (IS.iset_extra x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_extra : s5i_extra.
Lemma is_wnext__iset_extra : forall x v, IS.is_wnext (IS.iset_extra x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_extra : s5i_extra.
Lemma is_window__iset_extra : forall x v, IS.is_window (IS.iset_extra x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_extra : s5i_extra.
Lemma is_window_blk__iset_extra : forall x v, IS.is_window_blk (IS.iset_extra x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_extra : s5i_extra.
Lemma is_hold__iset_extra : forall x v, IS.is_hold (IS.iset_extra x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_extra : s5i_extra.
Lemma is_bits__iset_extra : forall x v, IS.is_bits (IS.iset_extra x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_extra : s5i_extra.
Lemma is_length__iset_extra : forall x v, IS.is_length (IS.iset_extra x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_extra : s5i_extra.
Lemma is_offset__iset_extra : forall x v, IS.is_offset (IS.iset_extra x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_extra : s5i_extra.
Lemma is_extra__iset_extra : forall x v, IS.is_extra (IS.iset_extra x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_extra : s5i_extra.
Lemma is_lencode__iset_extra : forall x v, IS.is_lencode (IS.iset_extra x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_extra : s5i_extra.
Lemma is_distcode__iset_extra : forall x v, IS.is_distcode (IS.iset_extra x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_extra : s5i_extra.
Lemma is_lenbits__iset_extra : forall x v, IS.is_lenbits (IS.iset_extra x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_extra : s5i_extra.
Lemma is_distbits__iset_extra : forall x v, IS.is_distbits (IS.iset_extra x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_extra : s5i_extra.
Lemma is_ncode__iset_extra : forall x v, IS.is_ncode (IS.iset_extra x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_extra : s5i_extra.
Lemma is_nlen__iset_extra : forall x v, IS.is_nlen (IS.iset_extra x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_extra : s5i_extra.
Lemma is_ndist__iset_extra : forall x v, IS.is_ndist (IS.iset_extra x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_extra : s5i_extra.
Lemma is_have__iset_extra : forall x v, IS.is_have (IS.iset_extra x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_extra : s5i_extra.
Lemma is_next__iset_extra : forall x v, IS.is_next (IS.iset_extra x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_extra : s5i_extra.
Lemma is_lens__iset_extra : forall x v, IS.is_lens (IS.iset_extra x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_extra : s5i_extra.
Lemma is_work__iset_extra : forall x v, IS.is_work (IS.iset_extra x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_extra : s5i_extra.
Lemma is_codes__iset_extra : forall x v, IS.is_codes (IS.iset_extra x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_extra : s5i_extra.
Lemma is_sane__iset_extra : forall x v, IS.is_sane (IS.iset_extra x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_extra : s5i_extra.
Lemma is_back__iset_extra : forall x v, IS.is_back (IS.iset_extra x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_extra : s5i_extra.
Lemma is_was__iset_extra : forall x v, IS.is_was (IS.iset_extra x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_extra : s5i_extra.
Lemma is_self_blk__iset_extra : forall x v, IS.is_self_blk (IS.iset_extra x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_extra : s5i_extra.
Lemma is_mode__iset_lencode : forall x v, IS.is_mode (IS.iset_lencode x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_lencode : s5i_lencode.
Lemma is_last__iset_lencode : forall x v, IS.is_last (IS.iset_lencode x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_lencode : s5i_lencode.
Lemma is_wrap__iset_lencode : forall x v, IS.is_wrap (IS.iset_lencode x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_lencode : s5i_lencode.
Lemma is_havedict__iset_lencode : forall x v, IS.is_havedict (IS.iset_lencode x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_lencode : s5i_lencode.
Lemma is_flags__iset_lencode : forall x v, IS.is_flags (IS.iset_lencode x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_lencode : s5i_lencode.
Lemma is_dmax__iset_lencode : forall x v, IS.is_dmax (IS.iset_lencode x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_lencode : s5i_lencode.
Lemma is_check__iset_lencode : forall x v, IS.is_check (IS.iset_lencode x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_lencode : s5i_lencode.
Lemma is_total__iset_lencode : forall x v, IS.is_total (IS.iset_lencode x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_lencode : s5i_lencode.
Lemma is_head__iset_lencode : forall x v, IS.is_head (IS.iset_lencode x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_lencode : s5i_lencode.
Lemma is_wbits__iset_lencode : forall x v, IS.is_wbits (IS.iset_lencode x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_lencode : s5i_lencode.
Lemma is_wsize__iset_lencode : forall x v, IS.is_wsize (IS.iset_lencode x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_lencode : s5i_lencode.
Lemma is_whave__iset_lencode : forall x v, IS.is_whave (IS.iset_lencode x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_lencode : s5i_lencode.
Lemma is_wnext__iset_lencode : forall x v, IS.is_wnext (IS.iset_lencode x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_lencode : s5i_lencode.
Lemma is_window__iset_lencode : forall x v, IS.is_window (IS.iset_lencode x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_lencode : s5i_lencode.
Lemma is_window_blk__iset_lencode : forall x v, IS.is_window_blk (IS.iset_lencode x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_lencode : s5i_lencode.
Lemma is_hold__iset_lencode : forall x v, IS.is_hold (IS.iset_lencode x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_lencode : s5i_lencode.
Lemma is_bits__iset_lencode : forall x v, IS.is_bits (IS.iset_lencode x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_lencode : s5i_lencode.
Lemma is_length__iset_lencode : forall x v, IS.is_length (IS.iset_lencode x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_lencode : s5i_lencode.
Lemma is_offset__iset_lencode : forall x v, IS.is_offset (IS.iset_lencode x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_lencode : s5i_lencode.
Lemma is_extra__iset_lencode : forall x v, IS.is_extra (IS.iset_lencode x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_lencode : s5i_lencode.
Lemma is_lencode__iset_lencode : forall x v, IS.is_lencode (IS.iset_lencode x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_lencode : s5i_lencode.
Lemma is_distcode__iset_lencode : forall x v, IS.is_distcode (IS.iset_lencode x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_lencode : s5i_lencode.
Lemma is_lenbits__iset_lencode : forall x v, IS.is_lenbits (IS.iset_lencode x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_lencode : s5i_lencode.
Lemma is_distbits__iset_lencode : forall x v, IS.is_distbits (IS.iset_lencode x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_lencode : s5i_lencode.
Lemma is_ncode__iset_lencode : forall x v, IS.is_ncode (IS.iset_lencode x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_lencode : s5i_lencode.
Lemma is_nlen__iset_lencode : forall x v, IS.is_nlen (IS.iset_lencode x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_lencode : s5i_lencode.
Lemma is_ndist__iset_lencode : forall x v, IS.is_ndist (IS.iset_lencode x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_lencode : s5i_lencode.
Lemma is_have__iset_lencode : forall x v, IS.is_have (IS.iset_lencode x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_lencode : s5i_lencode.
Lemma is_next__iset_lencode : forall x v, IS.is_next (IS.iset_lencode x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_lencode : s5i_lencode.
Lemma is_lens__iset_lencode : forall x v, IS.is_lens (IS.iset_lencode x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_lencode : s5i_lencode.
Lemma is_work__iset_lencode : forall x v, IS.is_work (IS.iset_lencode x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_lencode : s5i_lencode.
Lemma is_codes__iset_lencode : forall x v, IS.is_codes (IS.iset_lencode x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_lencode : s5i_lencode.
Lemma is_sane__iset_lencode : forall x v, IS.is_sane (IS.iset_lencode x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_lencode : s5i_lencode.
Lemma is_back__iset_lencode : forall x v, IS.is_back (IS.iset_lencode x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_lencode : s5i_lencode.
Lemma is_was__iset_lencode : forall x v, IS.is_was (IS.iset_lencode x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_lencode : s5i_lencode.
Lemma is_self_blk__iset_lencode : forall x v, IS.is_self_blk (IS.iset_lencode x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_lencode : s5i_lencode.
Lemma is_mode__iset_distcode : forall x v, IS.is_mode (IS.iset_distcode x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_distcode : s5i_distcode.
Lemma is_last__iset_distcode : forall x v, IS.is_last (IS.iset_distcode x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_distcode : s5i_distcode.
Lemma is_wrap__iset_distcode : forall x v, IS.is_wrap (IS.iset_distcode x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_distcode : s5i_distcode.
Lemma is_havedict__iset_distcode : forall x v, IS.is_havedict (IS.iset_distcode x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_distcode : s5i_distcode.
Lemma is_flags__iset_distcode : forall x v, IS.is_flags (IS.iset_distcode x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_distcode : s5i_distcode.
Lemma is_dmax__iset_distcode : forall x v, IS.is_dmax (IS.iset_distcode x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_distcode : s5i_distcode.
Lemma is_check__iset_distcode : forall x v, IS.is_check (IS.iset_distcode x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_distcode : s5i_distcode.
Lemma is_total__iset_distcode : forall x v, IS.is_total (IS.iset_distcode x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_distcode : s5i_distcode.
Lemma is_head__iset_distcode : forall x v, IS.is_head (IS.iset_distcode x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_distcode : s5i_distcode.
Lemma is_wbits__iset_distcode : forall x v, IS.is_wbits (IS.iset_distcode x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_distcode : s5i_distcode.
Lemma is_wsize__iset_distcode : forall x v, IS.is_wsize (IS.iset_distcode x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_distcode : s5i_distcode.
Lemma is_whave__iset_distcode : forall x v, IS.is_whave (IS.iset_distcode x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_distcode : s5i_distcode.
Lemma is_wnext__iset_distcode : forall x v, IS.is_wnext (IS.iset_distcode x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_distcode : s5i_distcode.
Lemma is_window__iset_distcode : forall x v, IS.is_window (IS.iset_distcode x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_distcode : s5i_distcode.
Lemma is_window_blk__iset_distcode : forall x v, IS.is_window_blk (IS.iset_distcode x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_distcode : s5i_distcode.
Lemma is_hold__iset_distcode : forall x v, IS.is_hold (IS.iset_distcode x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_distcode : s5i_distcode.
Lemma is_bits__iset_distcode : forall x v, IS.is_bits (IS.iset_distcode x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_distcode : s5i_distcode.
Lemma is_length__iset_distcode : forall x v, IS.is_length (IS.iset_distcode x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_distcode : s5i_distcode.
Lemma is_offset__iset_distcode : forall x v, IS.is_offset (IS.iset_distcode x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_distcode : s5i_distcode.
Lemma is_extra__iset_distcode : forall x v, IS.is_extra (IS.iset_distcode x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_distcode : s5i_distcode.
Lemma is_lencode__iset_distcode : forall x v, IS.is_lencode (IS.iset_distcode x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_distcode : s5i_distcode.
Lemma is_distcode__iset_distcode : forall x v, IS.is_distcode (IS.iset_distcode x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_distcode : s5i_distcode.
Lemma is_lenbits__iset_distcode : forall x v, IS.is_lenbits (IS.iset_distcode x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_distcode : s5i_distcode.
Lemma is_distbits__iset_distcode : forall x v, IS.is_distbits (IS.iset_distcode x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_distcode : s5i_distcode.
Lemma is_ncode__iset_distcode : forall x v, IS.is_ncode (IS.iset_distcode x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_distcode : s5i_distcode.
Lemma is_nlen__iset_distcode : forall x v, IS.is_nlen (IS.iset_distcode x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_distcode : s5i_distcode.
Lemma is_ndist__iset_distcode : forall x v, IS.is_ndist (IS.iset_distcode x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_distcode : s5i_distcode.
Lemma is_have__iset_distcode : forall x v, IS.is_have (IS.iset_distcode x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_distcode : s5i_distcode.
Lemma is_next__iset_distcode : forall x v, IS.is_next (IS.iset_distcode x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_distcode : s5i_distcode.
Lemma is_lens__iset_distcode : forall x v, IS.is_lens (IS.iset_distcode x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_distcode : s5i_distcode.
Lemma is_work__iset_distcode : forall x v, IS.is_work (IS.iset_distcode x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_distcode : s5i_distcode.
Lemma is_codes__iset_distcode : forall x v, IS.is_codes (IS.iset_distcode x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_distcode : s5i_distcode.
Lemma is_sane__iset_distcode : forall x v, IS.is_sane (IS.iset_distcode x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_distcode : s5i_distcode.
Lemma is_back__iset_distcode : forall x v, IS.is_back (IS.iset_distcode x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_distcode : s5i_distcode.
Lemma is_was__iset_distcode : forall x v, IS.is_was (IS.iset_distcode x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_distcode : s5i_distcode.
Lemma is_self_blk__iset_distcode : forall x v, IS.is_self_blk (IS.iset_distcode x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_distcode : s5i_distcode.
Lemma is_mode__iset_lenbits : forall x v, IS.is_mode (IS.iset_lenbits x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_lenbits : s5i_lenbits.
Lemma is_last__iset_lenbits : forall x v, IS.is_last (IS.iset_lenbits x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_lenbits : s5i_lenbits.
Lemma is_wrap__iset_lenbits : forall x v, IS.is_wrap (IS.iset_lenbits x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_lenbits : s5i_lenbits.
Lemma is_havedict__iset_lenbits : forall x v, IS.is_havedict (IS.iset_lenbits x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_lenbits : s5i_lenbits.
Lemma is_flags__iset_lenbits : forall x v, IS.is_flags (IS.iset_lenbits x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_lenbits : s5i_lenbits.
Lemma is_dmax__iset_lenbits : forall x v, IS.is_dmax (IS.iset_lenbits x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_lenbits : s5i_lenbits.
Lemma is_check__iset_lenbits : forall x v, IS.is_check (IS.iset_lenbits x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_lenbits : s5i_lenbits.
Lemma is_total__iset_lenbits : forall x v, IS.is_total (IS.iset_lenbits x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_lenbits : s5i_lenbits.
Lemma is_head__iset_lenbits : forall x v, IS.is_head (IS.iset_lenbits x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_lenbits : s5i_lenbits.
Lemma is_wbits__iset_lenbits : forall x v, IS.is_wbits (IS.iset_lenbits x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_lenbits : s5i_lenbits.
Lemma is_wsize__iset_lenbits : forall x v, IS.is_wsize (IS.iset_lenbits x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_lenbits : s5i_lenbits.
Lemma is_whave__iset_lenbits : forall x v, IS.is_whave (IS.iset_lenbits x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_lenbits : s5i_lenbits.
Lemma is_wnext__iset_lenbits : forall x v, IS.is_wnext (IS.iset_lenbits x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_lenbits : s5i_lenbits.
Lemma is_window__iset_lenbits : forall x v, IS.is_window (IS.iset_lenbits x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_lenbits : s5i_lenbits.
Lemma is_window_blk__iset_lenbits : forall x v, IS.is_window_blk (IS.iset_lenbits x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_lenbits : s5i_lenbits.
Lemma is_hold__iset_lenbits : forall x v, IS.is_hold (IS.iset_lenbits x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_lenbits : s5i_lenbits.
Lemma is_bits__iset_lenbits : forall x v, IS.is_bits (IS.iset_lenbits x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_lenbits : s5i_lenbits.
Lemma is_length__iset_lenbits : forall x v, IS.is_length (IS.iset_lenbits x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_lenbits : s5i_lenbits.
Lemma is_offset__iset_lenbits : forall x v, IS.is_offset (IS.iset_lenbits x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_lenbits : s5i_lenbits.
Lemma is_extra__iset_lenbits : forall x v, IS.is_extra (IS.iset_lenbits x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_lenbits : s5i_lenbits.
Lemma is_lencode__iset_lenbits : forall x v, IS.is_lencode (IS.iset_lenbits x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_lenbits : s5i_lenbits.
Lemma is_distcode__iset_lenbits : forall x v, IS.is_distcode (IS.iset_lenbits x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_lenbits : s5i_lenbits.
Lemma is_lenbits__iset_lenbits : forall x v, IS.is_lenbits (IS.iset_lenbits x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_lenbits : s5i_lenbits.
Lemma is_distbits__iset_lenbits : forall x v, IS.is_distbits (IS.iset_lenbits x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_lenbits : s5i_lenbits.
Lemma is_ncode__iset_lenbits : forall x v, IS.is_ncode (IS.iset_lenbits x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_lenbits : s5i_lenbits.
Lemma is_nlen__iset_lenbits : forall x v, IS.is_nlen (IS.iset_lenbits x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_lenbits : s5i_lenbits.
Lemma is_ndist__iset_lenbits : forall x v, IS.is_ndist (IS.iset_lenbits x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_lenbits : s5i_lenbits.
Lemma is_have__iset_lenbits : forall x v, IS.is_have (IS.iset_lenbits x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_lenbits : s5i_lenbits.
Lemma is_next__iset_lenbits : forall x v, IS.is_next (IS.iset_lenbits x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_lenbits : s5i_lenbits.
Lemma is_lens__iset_lenbits : forall x v, IS.is_lens (IS.iset_lenbits x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_lenbits : s5i_lenbits.
Lemma is_work__iset_lenbits : forall x v, IS.is_work (IS.iset_lenbits x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_lenbits : s5i_lenbits.
Lemma is_codes__iset_lenbits : forall x v, IS.is_codes (IS.iset_lenbits x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_lenbits : s5i_lenbits.
Lemma is_sane__iset_lenbits : forall x v, IS.is_sane (IS.iset_lenbits x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_lenbits : s5i_lenbits.
Lemma is_back__iset_lenbits : forall x v, IS.is_back (IS.iset_lenbits x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_lenbits : s5i_lenbits.
Lemma is_was__iset_lenbits : forall x v, IS.is_was (IS.iset_lenbits x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_lenbits : s5i_lenbits.
Lemma is_self_blk__iset_lenbits : forall x v, IS.is_self_blk (IS.iset_lenbits x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_lenbits : s5i_lenbits.
Lemma is_mode__iset_distbits : forall x v, IS.is_mode (IS.iset_distbits x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_distbits : s5i_distbits.
Lemma is_last__iset_distbits : forall x v, IS.is_last (IS.iset_distbits x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_distbits : s5i_distbits.
Lemma is_wrap__iset_distbits : forall x v, IS.is_wrap (IS.iset_distbits x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_distbits : s5i_distbits.
Lemma is_havedict__iset_distbits : forall x v, IS.is_havedict (IS.iset_distbits x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_distbits : s5i_distbits.
Lemma is_flags__iset_distbits : forall x v, IS.is_flags (IS.iset_distbits x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_distbits : s5i_distbits.
Lemma is_dmax__iset_distbits : forall x v, IS.is_dmax (IS.iset_distbits x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_distbits : s5i_distbits.
Lemma is_check__iset_distbits : forall x v, IS.is_check (IS.iset_distbits x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_distbits : s5i_distbits.
Lemma is_total__iset_distbits : forall x v, IS.is_total (IS.iset_distbits x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_distbits : s5i_distbits.
Lemma is_head__iset_distbits : forall x v, IS.is_head (IS.iset_distbits x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_distbits : s5i_distbits.
Lemma is_wbits__iset_distbits : forall x v, IS.is_wbits (IS.iset_distbits x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_distbits : s5i_distbits.
Lemma is_wsize__iset_distbits : forall x v, IS.is_wsize (IS.iset_distbits x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_distbits : s5i_distbits.
Lemma is_whave__iset_distbits : forall x v, IS.is_whave (IS.iset_distbits x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_distbits : s5i_distbits.
Lemma is_wnext__iset_distbits : forall x v, IS.is_wnext (IS.iset_distbits x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_distbits : s5i_distbits.
Lemma is_window__iset_distbits : forall x v, IS.is_window (IS.iset_distbits x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_distbits : s5i_distbits.
Lemma is_window_blk__iset_distbits : forall x v, IS.is_window_blk (IS.iset_distbits x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_distbits : s5i_distbits.
Lemma is_hold__iset_distbits : forall x v, IS.is_hold (IS.iset_distbits x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_distbits : s5i_distbits.
Lemma is_bits__iset_distbits : forall x v, IS.is_bits (IS.iset_distbits x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_distbits : s5i_distbits.
Lemma is_length__iset_distbits : forall x v, IS.is_length (IS.iset_distbits x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_distbits : s5i_distbits.
Lemma is_offset__iset_distbits : forall x v, IS.is_offset (IS.iset_distbits x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_distbits : s5i_distbits.
Lemma is_extra__iset_distbits : forall x v, IS.is_extra (IS.iset_distbits x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_distbits : s5i_distbits.
Lemma is_lencode__iset_distbits : forall x v, IS.is_lencode (IS.iset_distbits x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_distbits : s5i_distbits.
Lemma is_distcode__iset_distbits : forall x v, IS.is_distcode (IS.iset_distbits x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_distbits : s5i_distbits.
Lemma is_lenbits__iset_distbits : forall x v, IS.is_lenbits (IS.iset_distbits x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_distbits : s5i_distbits.
Lemma is_distbits__iset_distbits : forall x v, IS.is_distbits (IS.iset_distbits x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_distbits : s5i_distbits.
Lemma is_ncode__iset_distbits : forall x v, IS.is_ncode (IS.iset_distbits x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_distbits : s5i_distbits.
Lemma is_nlen__iset_distbits : forall x v, IS.is_nlen (IS.iset_distbits x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_distbits : s5i_distbits.
Lemma is_ndist__iset_distbits : forall x v, IS.is_ndist (IS.iset_distbits x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_distbits : s5i_distbits.
Lemma is_have__iset_distbits : forall x v, IS.is_have (IS.iset_distbits x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_distbits : s5i_distbits.
Lemma is_next__iset_distbits : forall x v, IS.is_next (IS.iset_distbits x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_distbits : s5i_distbits.
Lemma is_lens__iset_distbits : forall x v, IS.is_lens (IS.iset_distbits x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_distbits : s5i_distbits.
Lemma is_work__iset_distbits : forall x v, IS.is_work (IS.iset_distbits x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_distbits : s5i_distbits.
Lemma is_codes__iset_distbits : forall x v, IS.is_codes (IS.iset_distbits x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_distbits : s5i_distbits.
Lemma is_sane__iset_distbits : forall x v, IS.is_sane (IS.iset_distbits x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_distbits : s5i_distbits.
Lemma is_back__iset_distbits : forall x v, IS.is_back (IS.iset_distbits x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_distbits : s5i_distbits.
Lemma is_was__iset_distbits : forall x v, IS.is_was (IS.iset_distbits x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_distbits : s5i_distbits.
Lemma is_self_blk__iset_distbits : forall x v, IS.is_self_blk (IS.iset_distbits x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_distbits : s5i_distbits.
Lemma is_mode__iset_ncode : forall x v, IS.is_mode (IS.iset_ncode x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_ncode : s5i_ncode.
Lemma is_last__iset_ncode : forall x v, IS.is_last (IS.iset_ncode x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_ncode : s5i_ncode.
Lemma is_wrap__iset_ncode : forall x v, IS.is_wrap (IS.iset_ncode x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_ncode : s5i_ncode.
Lemma is_havedict__iset_ncode : forall x v, IS.is_havedict (IS.iset_ncode x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_ncode : s5i_ncode.
Lemma is_flags__iset_ncode : forall x v, IS.is_flags (IS.iset_ncode x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_ncode : s5i_ncode.
Lemma is_dmax__iset_ncode : forall x v, IS.is_dmax (IS.iset_ncode x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_ncode : s5i_ncode.
Lemma is_check__iset_ncode : forall x v, IS.is_check (IS.iset_ncode x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_ncode : s5i_ncode.
Lemma is_total__iset_ncode : forall x v, IS.is_total (IS.iset_ncode x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_ncode : s5i_ncode.
Lemma is_head__iset_ncode : forall x v, IS.is_head (IS.iset_ncode x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_ncode : s5i_ncode.
Lemma is_wbits__iset_ncode : forall x v, IS.is_wbits (IS.iset_ncode x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_ncode : s5i_ncode.
Lemma is_wsize__iset_ncode : forall x v, IS.is_wsize (IS.iset_ncode x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_ncode : s5i_ncode.
Lemma is_whave__iset_ncode : forall x v, IS.is_whave (IS.iset_ncode x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_ncode : s5i_ncode.
Lemma is_wnext__iset_ncode : forall x v, IS.is_wnext (IS.iset_ncode x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_ncode : s5i_ncode.
Lemma is_window__iset_ncode : forall x v, IS.is_window (IS.iset_ncode x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_ncode : s5i_ncode.
Lemma is_window_blk__iset_ncode : forall x v, IS.is_window_blk (IS.iset_ncode x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_ncode : s5i_ncode.
Lemma is_hold__iset_ncode : forall x v, IS.is_hold (IS.iset_ncode x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_ncode : s5i_ncode.
Lemma is_bits__iset_ncode : forall x v, IS.is_bits (IS.iset_ncode x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_ncode : s5i_ncode.
Lemma is_length__iset_ncode : forall x v, IS.is_length (IS.iset_ncode x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_ncode : s5i_ncode.
Lemma is_offset__iset_ncode : forall x v, IS.is_offset (IS.iset_ncode x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_ncode : s5i_ncode.
Lemma is_extra__iset_ncode : forall x v, IS.is_extra (IS.iset_ncode x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_ncode : s5i_ncode.
Lemma is_lencode__iset_ncode : forall x v, IS.is_lencode (IS.iset_ncode x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_ncode : s5i_ncode.
Lemma is_distcode__iset_ncode : forall x v, IS.is_distcode (IS.iset_ncode x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_ncode : s5i_ncode.
Lemma is_lenbits__iset_ncode : forall x v, IS.is_lenbits (IS.iset_ncode x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_ncode : s5i_ncode.
Lemma is_distbits__iset_ncode : forall x v, IS.is_distbits (IS.iset_ncode x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_ncode : s5i_ncode.
Lemma is_ncode__iset_ncode : forall x v, IS.is_ncode (IS.iset_ncode x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_ncode : s5i_ncode.
Lemma is_nlen__iset_ncode : forall x v, IS.is_nlen (IS.iset_ncode x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_ncode : s5i_ncode.
Lemma is_ndist__iset_ncode : forall x v, IS.is_ndist (IS.iset_ncode x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_ncode : s5i_ncode.
Lemma is_have__iset_ncode : forall x v, IS.is_have (IS.iset_ncode x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_ncode : s5i_ncode.
Lemma is_next__iset_ncode : forall x v, IS.is_next (IS.iset_ncode x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_ncode : s5i_ncode.
Lemma is_lens__iset_ncode : forall x v, IS.is_lens (IS.iset_ncode x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_ncode : s5i_ncode.
Lemma is_work__iset_ncode : forall x v, IS.is_work (IS.iset_ncode x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_ncode : s5i_ncode.
Lemma is_codes__iset_ncode : forall x v, IS.is_codes (IS.iset_ncode x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_ncode : s5i_ncode.
Lemma is_sane__iset_ncode : forall x v, IS.is_sane (IS.iset_ncode x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_ncode : s5i_ncode.
Lemma is_back__iset_ncode : forall x v, IS.is_back (IS.iset_ncode x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_ncode : s5i_ncode.
Lemma is_was__iset_ncode : forall x v, IS.is_was (IS.iset_ncode x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_ncode : s5i_ncode.
Lemma is_self_blk__iset_ncode : forall x v, IS.is_self_blk (IS.iset_ncode x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_ncode : s5i_ncode.
Lemma is_mode__iset_nlen : forall x v, IS.is_mode (IS.iset_nlen x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_nlen : s5i_nlen.
Lemma is_last__iset_nlen : forall x v, IS.is_last (IS.iset_nlen x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_nlen : s5i_nlen.
Lemma is_wrap__iset_nlen : forall x v, IS.is_wrap (IS.iset_nlen x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_nlen : s5i_nlen.
Lemma is_havedict__iset_nlen : forall x v, IS.is_havedict (IS.iset_nlen x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_nlen : s5i_nlen.
Lemma is_flags__iset_nlen : forall x v, IS.is_flags (IS.iset_nlen x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_nlen : s5i_nlen.
Lemma is_dmax__iset_nlen : forall x v, IS.is_dmax (IS.iset_nlen x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_nlen : s5i_nlen.
Lemma is_check__iset_nlen : forall x v, IS.is_check (IS.iset_nlen x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_nlen : s5i_nlen.
Lemma is_total__iset_nlen : forall x v, IS.is_total (IS.iset_nlen x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_nlen : s5i_nlen.
Lemma is_head__iset_nlen : forall x v, IS.is_head (IS.iset_nlen x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_nlen : s5i_nlen.
Lemma is_wbits__iset_nlen : forall x v, IS.is_wbits (IS.iset_nlen x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_nlen : s5i_nlen.
Lemma is_wsize__iset_nlen : forall x v, IS.is_wsize (IS.iset_nlen x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_nlen : s5i_nlen.
Lemma is_whave__iset_nlen : forall x v, IS.is_whave (IS.iset_nlen x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_nlen : s5i_nlen.
Lemma is_wnext__iset_nlen : forall x v, IS.is_wnext (IS.iset_nlen x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_nlen : s5i_nlen.
Lemma is_window__iset_nlen : forall x v, IS.is_window (IS.iset_nlen x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_nlen : s5i_nlen.
Lemma is_window_blk__iset_nlen : forall x v, IS.is_window_blk (IS.iset_nlen x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_nlen : s5i_nlen.
Lemma is_hold__iset_nlen : forall x v, IS.is_hold (IS.iset_nlen x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_nlen : s5i_nlen.
Lemma is_bits__iset_nlen : forall x v, IS.is_bits (IS.iset_nlen x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_nlen : s5i_nlen.
Lemma is_length__iset_nlen : forall x v, IS.is_length (IS.iset_nlen x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_nlen : s5i_nlen.
Lemma is_offset__iset_nlen : forall x v, IS.is_offset (IS.iset_nlen x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_nlen : s5i_nlen.
Lemma is_extra__iset_nlen : forall x v, IS.is_extra (IS.iset_nlen x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_nlen : s5i_nlen.
Lemma is_lencode__iset_nlen : forall x v, IS.is_lencode (IS.iset_nlen x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_nlen : s5i_nlen.
Lemma is_distcode__iset_nlen : forall x v, IS.is_distcode (IS.iset_nlen x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_nlen : s5i_nlen.
Lemma is_lenbits__iset_nlen : forall x v, IS.is_lenbits (IS.iset_nlen x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_nlen : s5i_nlen.
Lemma is_distbits__iset_nlen : forall x v, IS.is_distbits (IS.iset_nlen x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_nlen : s5i_nlen.
Lemma is_ncode__iset_nlen : forall x v, IS.is_ncode (IS.iset_nlen x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_nlen : s5i_nlen.
Lemma is_nlen__iset_nlen : forall x v, IS.is_nlen (IS.iset_nlen x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_nlen : s5i_nlen.
Lemma is_ndist__iset_nlen : forall x v, IS.is_ndist (IS.iset_nlen x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_nlen : s5i_nlen.
Lemma is_have__iset_nlen : forall x v, IS.is_have (IS.iset_nlen x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_nlen : s5i_nlen.
Lemma is_next__iset_nlen : forall x v, IS.is_next (IS.iset_nlen x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_nlen : s5i_nlen.
Lemma is_lens__iset_nlen : forall x v, IS.is_lens (IS.iset_nlen x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_nlen : s5i_nlen.
Lemma is_work__iset_nlen : forall x v, IS.is_work (IS.iset_nlen x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_nlen : s5i_nlen.
Lemma is_codes__iset_nlen : forall x v, IS.is_codes (IS.iset_nlen x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_nlen : s5i_nlen.
Lemma is_sane__iset_nlen : forall x v, IS.is_sane (IS.iset_nlen x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_nlen : s5i_nlen.
Lemma is_back__iset_nlen : forall x v, IS.is_back (IS.iset_nlen x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_nlen : s5i_nlen.
Lemma is_was__iset_nlen : forall x v, IS.is_was (IS.iset_nlen x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_nlen : s5i_nlen.
Lemma is_self_blk__iset_nlen : forall x v, IS.is_self_blk (IS.iset_nlen x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_nlen : s5i_nlen.
Lemma is_mode__iset_ndist : forall x v, IS.is_mode (IS.iset_ndist x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_ndist : s5i_ndist.
Lemma is_last__iset_ndist : forall x v, IS.is_last (IS.iset_ndist x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_ndist : s5i_ndist.
Lemma is_wrap__iset_ndist : forall x v, IS.is_wrap (IS.iset_ndist x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_ndist : s5i_ndist.
Lemma is_havedict__iset_ndist : forall x v, IS.is_havedict (IS.iset_ndist x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_ndist : s5i_ndist.
Lemma is_flags__iset_ndist : forall x v, IS.is_flags (IS.iset_ndist x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_ndist : s5i_ndist.
Lemma is_dmax__iset_ndist : forall x v, IS.is_dmax (IS.iset_ndist x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_ndist : s5i_ndist.
Lemma is_check__iset_ndist : forall x v, IS.is_check (IS.iset_ndist x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_ndist : s5i_ndist.
Lemma is_total__iset_ndist : forall x v, IS.is_total (IS.iset_ndist x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_ndist : s5i_ndist.
Lemma is_head__iset_ndist : forall x v, IS.is_head (IS.iset_ndist x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_ndist : s5i_ndist.
Lemma is_wbits__iset_ndist : forall x v, IS.is_wbits (IS.iset_ndist x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_ndist : s5i_ndist.
Lemma is_wsize__iset_ndist : forall x v, IS.is_wsize (IS.iset_ndist x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_ndist : s5i_ndist.
Lemma is_whave__iset_ndist : forall x v, IS.is_whave (IS.iset_ndist x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_ndist : s5i_ndist.
Lemma is_wnext__iset_ndist : forall x v, IS.is_wnext (IS.iset_ndist x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_ndist : s5i_ndist.
Lemma is_window__iset_ndist : forall x v, IS.is_window (IS.iset_ndist x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_ndist : s5i_ndist.
Lemma is_window_blk__iset_ndist : forall x v, IS.is_window_blk (IS.iset_ndist x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_ndist : s5i_ndist.
Lemma is_hold__iset_ndist : forall x v, IS.is_hold (IS.iset_ndist x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_ndist : s5i_ndist.
Lemma is_bits__iset_ndist : forall x v, IS.is_bits (IS.iset_ndist x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_ndist : s5i_ndist.
Lemma is_length__iset_ndist : forall x v, IS.is_length (IS.iset_ndist x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_ndist : s5i_ndist.
Lemma is_offset__iset_ndist : forall x v, IS.is_offset (IS.iset_ndist x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_ndist : s5i_ndist.
Lemma is_extra__iset_ndist : forall x v, IS.is_extra (IS.iset_ndist x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_ndist : s5i_ndist.
Lemma is_lencode__iset_ndist : forall x v, IS.is_lencode (IS.iset_ndist x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_ndist : s5i_ndist.
Lemma is_distcode__iset_ndist : forall x v, IS.is_distcode (IS.iset_ndist x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_ndist : s5i_ndist.
Lemma is_lenbits__iset_ndist : forall x v, IS.is_lenbits (IS.iset_ndist x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_ndist : s5i_ndist.
Lemma is_distbits__iset_ndist : forall x v, IS.is_distbits (IS.iset_ndist x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_ndist : s5i_ndist.
Lemma is_ncode__iset_ndist : forall x v, IS.is_ncode (IS.iset_ndist x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_ndist : s5i_ndist.
Lemma is_nlen__iset_ndist : forall x v, IS.is_nlen (IS.iset_ndist x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_ndist : s5i_ndist.
Lemma is_ndist__iset_ndist : forall x v, IS.is_ndist (IS.iset_ndist x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_ndist : s5i_ndist.
Lemma is_have__iset_ndist : forall x v, IS.is_have (IS.iset_ndist x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_ndist : s5i_ndist.
Lemma is_next__iset_ndist : forall x v, IS.is_next (IS.iset_ndist x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_ndist : s5i_ndist.
Lemma is_lens__iset_ndist : forall x v, IS.is_lens (IS.iset_ndist x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_ndist : s5i_ndist.
Lemma is_work__iset_ndist : forall x v, IS.is_work (IS.iset_ndist x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_ndist : s5i_ndist.
Lemma is_codes__iset_ndist : forall x v, IS.is_codes (IS.iset_ndist x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_ndist : s5i_ndist.
Lemma is_sane__iset_ndist : forall x v, IS.is_sane (IS.iset_ndist x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_ndist : s5i_ndist.
Lemma is_back__iset_ndist : forall x v, IS.is_back (IS.iset_ndist x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_ndist : s5i_ndist.
Lemma is_was__iset_ndist : forall x v, IS.is_was (IS.iset_ndist x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_ndist : s5i_ndist.
Lemma is_self_blk__iset_ndist : forall x v, IS.is_self_blk (IS.iset_ndist x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_ndist : s5i_ndist.
Lemma is_mode__iset_have : forall x v, IS.is_mode (IS.iset_have x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_have : s5i_have.
Lemma is_last__iset_have : forall x v, IS.is_last (IS.iset_have x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_have : s5i_have.
Lemma is_wrap__iset_have : forall x v, IS.is_wrap (IS.iset_have x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_have : s5i_have.
Lemma is_havedict__iset_have : forall x v, IS.is_havedict (IS.iset_have x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_have : s5i_have.
Lemma is_flags__iset_have : forall x v, IS.is_flags (IS.iset_have x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_have : s5i_have.
Lemma is_dmax__iset_have : forall x v, IS.is_dmax (IS.iset_have x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_have : s5i_have.
Lemma is_check__iset_have : forall x v, IS.is_check (IS.iset_have x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_have : s5i_have.
Lemma is_total__iset_have : forall x v, IS.is_total (IS.iset_have x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_have : s5i_have.
Lemma is_head__iset_have : forall x v, IS.is_head (IS.iset_have x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_have : s5i_have.
Lemma is_wbits__iset_have : forall x v, IS.is_wbits (IS.iset_have x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_have : s5i_have.
Lemma is_wsize__iset_have : forall x v, IS.is_wsize (IS.iset_have x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_have : s5i_have.
Lemma is_whave__iset_have : forall x v, IS.is_whave (IS.iset_have x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_have : s5i_have.
Lemma is_wnext__iset_have : forall x v, IS.is_wnext (IS.iset_have x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_have : s5i_have.
Lemma is_window__iset_have : forall x v, IS.is_window (IS.iset_have x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_have : s5i_have.
Lemma is_window_blk__iset_have : forall x v, IS.is_window_blk (IS.iset_have x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_have : s5i_have.
Lemma is_hold__iset_have : forall x v, IS.is_hold (IS.iset_have x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_have : s5i_have.
Lemma is_bits__iset_have : forall x v, IS.is_bits (IS.iset_have x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_have : s5i_have.
Lemma is_length__iset_have : forall x v, IS.is_length (IS.iset_have x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_have : s5i_have.
Lemma is_offset__iset_have : forall x v, IS.is_offset (IS.iset_have x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_have : s5i_have.
Lemma is_extra__iset_have : forall x v, IS.is_extra (IS.iset_have x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_have : s5i_have.
Lemma is_lencode__iset_have : forall x v, IS.is_lencode (IS.iset_have x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_have : s5i_have.
Lemma is_distcode__iset_have : forall x v, IS.is_distcode (IS.iset_have x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_have : s5i_have.
Lemma is_lenbits__iset_have : forall x v, IS.is_lenbits (IS.iset_have x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_have : s5i_have.
Lemma is_distbits__iset_have : forall x v, IS.is_distbits (IS.iset_have x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_have : s5i_have.
Lemma is_ncode__iset_have : forall x v, IS.is_ncode (IS.iset_have x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_have : s5i_have.
Lemma is_nlen__iset_have : forall x v, IS.is_nlen (IS.iset_have x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_have : s5i_have.
Lemma is_ndist__iset_have : forall x v, IS.is_ndist (IS.iset_have x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_have : s5i_have.
Lemma is_have__iset_have : forall x v, IS.is_have (IS.iset_have x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_have : s5i_have.
Lemma is_next__iset_have : forall x v, IS.is_next (IS.iset_have x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_have : s5i_have.
Lemma is_lens__iset_have : forall x v, IS.is_lens (IS.iset_have x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_have : s5i_have.
Lemma is_work__iset_have : forall x v, IS.is_work (IS.iset_have x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_have : s5i_have.
Lemma is_codes__iset_have : forall x v, IS.is_codes (IS.iset_have x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_have : s5i_have.
Lemma is_sane__iset_have : forall x v, IS.is_sane (IS.iset_have x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_have : s5i_have.
Lemma is_back__iset_have : forall x v, IS.is_back (IS.iset_have x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_have : s5i_have.
Lemma is_was__iset_have : forall x v, IS.is_was (IS.iset_have x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_have : s5i_have.
Lemma is_self_blk__iset_have : forall x v, IS.is_self_blk (IS.iset_have x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_have : s5i_have.
Lemma is_mode__iset_next : forall x v, IS.is_mode (IS.iset_next x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_next : s5i_next.
Lemma is_last__iset_next : forall x v, IS.is_last (IS.iset_next x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_next : s5i_next.
Lemma is_wrap__iset_next : forall x v, IS.is_wrap (IS.iset_next x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_next : s5i_next.
Lemma is_havedict__iset_next : forall x v, IS.is_havedict (IS.iset_next x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_next : s5i_next.
Lemma is_flags__iset_next : forall x v, IS.is_flags (IS.iset_next x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_next : s5i_next.
Lemma is_dmax__iset_next : forall x v, IS.is_dmax (IS.iset_next x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_next : s5i_next.
Lemma is_check__iset_next : forall x v, IS.is_check (IS.iset_next x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_next : s5i_next.
Lemma is_total__iset_next : forall x v, IS.is_total (IS.iset_next x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_next : s5i_next.
Lemma is_head__iset_next : forall x v, IS.is_head (IS.iset_next x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_next : s5i_next.
Lemma is_wbits__iset_next : forall x v, IS.is_wbits (IS.iset_next x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_next : s5i_next.
Lemma is_wsize__iset_next : forall x v, IS.is_wsize (IS.iset_next x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_next : s5i_next.
Lemma is_whave__iset_next : forall x v, IS.is_whave (IS.iset_next x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_next : s5i_next.
Lemma is_wnext__iset_next : forall x v, IS.is_wnext (IS.iset_next x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_next : s5i_next.
Lemma is_window__iset_next : forall x v, IS.is_window (IS.iset_next x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_next : s5i_next.
Lemma is_window_blk__iset_next : forall x v, IS.is_window_blk (IS.iset_next x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_next : s5i_next.
Lemma is_hold__iset_next : forall x v, IS.is_hold (IS.iset_next x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_next : s5i_next.
Lemma is_bits__iset_next : forall x v, IS.is_bits (IS.iset_next x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_next : s5i_next.
Lemma is_length__iset_next : forall x v, IS.is_length (IS.iset_next x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_next : s5i_next.
Lemma is_offset__iset_next : forall x v, IS.is_offset (IS.iset_next x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_next : s5i_next.
Lemma is_extra__iset_next : forall x v, IS.is_extra (IS.iset_next x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_next : s5i_next.
Lemma is_lencode__iset_next : forall x v, IS.is_lencode (IS.iset_next x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_next : s5i_next.
Lemma is_distcode__iset_next : forall x v, IS.is_distcode (IS.iset_next x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_next : s5i_next.
Lemma is_lenbits__iset_next : forall x v, IS.is_lenbits (IS.iset_next x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_next : s5i_next.
Lemma is_distbits__iset_next : forall x v, IS.is_distbits (IS.iset_next x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_next : s5i_next.
Lemma is_ncode__iset_next : forall x v, IS.is_ncode (IS.iset_next x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_next : s5i_next.
Lemma is_nlen__iset_next : forall x v, IS.is_nlen (IS.iset_next x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_next : s5i_next.
Lemma is_ndist__iset_next : forall x v, IS.is_ndist (IS.iset_next x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_next : s5i_next.
Lemma is_have__iset_next : forall x v, IS.is_have (IS.iset_next x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_next : s5i_next.
Lemma is_next__iset_next : forall x v, IS.is_next (IS.iset_next x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_next : s5i_next.
Lemma is_lens__iset_next : forall x v, IS.is_lens (IS.iset_next x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_next : s5i_next.
Lemma is_work__iset_next : forall x v, IS.is_work (IS.iset_next x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_next : s5i_next.
Lemma is_codes__iset_next : forall x v, IS.is_codes (IS.iset_next x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_next : s5i_next.
Lemma is_sane__iset_next : forall x v, IS.is_sane (IS.iset_next x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_next : s5i_next.
Lemma is_back__iset_next : forall x v, IS.is_back (IS.iset_next x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_next : s5i_next.
Lemma is_was__iset_next : forall x v, IS.is_was (IS.iset_next x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_next : s5i_next.
Lemma is_self_blk__iset_next : forall x v, IS.is_self_blk (IS.iset_next x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_next : s5i_next.
Lemma is_mode__iset_lens : forall x v, IS.is_mode (IS.iset_lens x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_lens : s5i_lens.
Lemma is_last__iset_lens : forall x v, IS.is_last (IS.iset_lens x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_lens : s5i_lens.
Lemma is_wrap__iset_lens : forall x v, IS.is_wrap (IS.iset_lens x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_lens : s5i_lens.
Lemma is_havedict__iset_lens : forall x v, IS.is_havedict (IS.iset_lens x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_lens : s5i_lens.
Lemma is_flags__iset_lens : forall x v, IS.is_flags (IS.iset_lens x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_lens : s5i_lens.
Lemma is_dmax__iset_lens : forall x v, IS.is_dmax (IS.iset_lens x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_lens : s5i_lens.
Lemma is_check__iset_lens : forall x v, IS.is_check (IS.iset_lens x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_lens : s5i_lens.
Lemma is_total__iset_lens : forall x v, IS.is_total (IS.iset_lens x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_lens : s5i_lens.
Lemma is_head__iset_lens : forall x v, IS.is_head (IS.iset_lens x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_lens : s5i_lens.
Lemma is_wbits__iset_lens : forall x v, IS.is_wbits (IS.iset_lens x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_lens : s5i_lens.
Lemma is_wsize__iset_lens : forall x v, IS.is_wsize (IS.iset_lens x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_lens : s5i_lens.
Lemma is_whave__iset_lens : forall x v, IS.is_whave (IS.iset_lens x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_lens : s5i_lens.
Lemma is_wnext__iset_lens : forall x v, IS.is_wnext (IS.iset_lens x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_lens : s5i_lens.
Lemma is_window__iset_lens : forall x v, IS.is_window (IS.iset_lens x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_lens : s5i_lens.
Lemma is_window_blk__iset_lens : forall x v, IS.is_window_blk (IS.iset_lens x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_lens : s5i_lens.
Lemma is_hold__iset_lens : forall x v, IS.is_hold (IS.iset_lens x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_lens : s5i_lens.
Lemma is_bits__iset_lens : forall x v, IS.is_bits (IS.iset_lens x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_lens : s5i_lens.
Lemma is_length__iset_lens : forall x v, IS.is_length (IS.iset_lens x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_lens : s5i_lens.
Lemma is_offset__iset_lens : forall x v, IS.is_offset (IS.iset_lens x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_lens : s5i_lens.
Lemma is_extra__iset_lens : forall x v, IS.is_extra (IS.iset_lens x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_lens : s5i_lens.
Lemma is_lencode__iset_lens : forall x v, IS.is_lencode (IS.iset_lens x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_lens : s5i_lens.
Lemma is_distcode__iset_lens : forall x v, IS.is_distcode (IS.iset_lens x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_lens : s5i_lens.
Lemma is_lenbits__iset_lens : forall x v, IS.is_lenbits (IS.iset_lens x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_lens : s5i_lens.
Lemma is_distbits__iset_lens : forall x v, IS.is_distbits (IS.iset_lens x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_lens : s5i_lens.
Lemma is_ncode__iset_lens : forall x v, IS.is_ncode (IS.iset_lens x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_lens : s5i_lens.
Lemma is_nlen__iset_lens : forall x v, IS.is_nlen (IS.iset_lens x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_lens : s5i_lens.
Lemma is_ndist__iset_lens : forall x v, IS.is_ndist (IS.iset_lens x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_lens : s5i_lens.
Lemma is_have__iset_lens : forall x v, IS.is_have (IS.iset_lens x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_lens : s5i_lens.
Lemma is_next__iset_lens : forall x v, IS.is_next (IS.iset_lens x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_lens : s5i_lens.
Lemma is_lens__iset_lens : forall x v, IS.is_lens (IS.iset_lens x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_lens : s5i_lens.
Lemma is_work__iset_lens : forall x v, IS.is_work (IS.iset_lens x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_lens : s5i_lens.
Lemma is_codes__iset_lens : forall x v, IS.is_codes (IS.iset_lens x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_lens : s5i_lens.
Lemma is_sane__iset_lens : forall x v, IS.is_sane (IS.iset_lens x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_lens : s5i_lens.
Lemma is_back__iset_lens : forall x v, IS.is_back (IS.iset_lens x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_lens : s5i_lens.
Lemma is_was__iset_lens : forall x v, IS.is_was (IS.iset_lens x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_lens : s5i_lens.
Lemma is_self_blk__iset_lens : forall x v, IS.is_self_blk (IS.iset_lens x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_lens : s5i_lens.
Lemma is_mode__iset_work : forall x v, IS.is_mode (IS.iset_work x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_work : s5i_work.
Lemma is_last__iset_work : forall x v, IS.is_last (IS.iset_work x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_work : s5i_work.
Lemma is_wrap__iset_work : forall x v, IS.is_wrap (IS.iset_work x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_work : s5i_work.
Lemma is_havedict__iset_work : forall x v, IS.is_havedict (IS.iset_work x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_work : s5i_work.
Lemma is_flags__iset_work : forall x v, IS.is_flags (IS.iset_work x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_work : s5i_work.
Lemma is_dmax__iset_work : forall x v, IS.is_dmax (IS.iset_work x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_work : s5i_work.
Lemma is_check__iset_work : forall x v, IS.is_check (IS.iset_work x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_work : s5i_work.
Lemma is_total__iset_work : forall x v, IS.is_total (IS.iset_work x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_work : s5i_work.
Lemma is_head__iset_work : forall x v, IS.is_head (IS.iset_work x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_work : s5i_work.
Lemma is_wbits__iset_work : forall x v, IS.is_wbits (IS.iset_work x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_work : s5i_work.
Lemma is_wsize__iset_work : forall x v, IS.is_wsize (IS.iset_work x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_work : s5i_work.
Lemma is_whave__iset_work : forall x v, IS.is_whave (IS.iset_work x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_work : s5i_work.
Lemma is_wnext__iset_work : forall x v, IS.is_wnext (IS.iset_work x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_work : s5i_work.
Lemma is_window__iset_work : forall x v, IS.is_window (IS.iset_work x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_work : s5i_work.
Lemma is_window_blk__iset_work : forall x v, IS.is_window_blk (IS.iset_work x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_work : s5i_work.
Lemma is_hold__iset_work : forall x v, IS.is_hold (IS.iset_work x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_work : s5i_work.
Lemma is_bits__iset_work : forall x v, IS.is_bits (IS.iset_work x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_work : s5i_work.
Lemma is_length__iset_work : forall x v, IS.is_length (IS.iset_work x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_work : s5i_work.
Lemma is_offset__iset_work : forall x v, IS.is_offset (IS.iset_work x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_work : s5i_work.
Lemma is_extra__iset_work : forall x v, IS.is_extra (IS.iset_work x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_work : s5i_work.
Lemma is_lencode__iset_work : forall x v, IS.is_lencode (IS.iset_work x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_work : s5i_work.
Lemma is_distcode__iset_work : forall x v, IS.is_distcode (IS.iset_work x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_work : s5i_work.
Lemma is_lenbits__iset_work : forall x v, IS.is_lenbits (IS.iset_work x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_work : s5i_work.
Lemma is_distbits__iset_work : forall x v, IS.is_distbits (IS.iset_work x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_work : s5i_work.
Lemma is_ncode__iset_work : forall x v, IS.is_ncode (IS.iset_work x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_work : s5i_work.
Lemma is_nlen__iset_work : forall x v, IS.is_nlen (IS.iset_work x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_work : s5i_work.
Lemma is_ndist__iset_work : forall x v, IS.is_ndist (IS.iset_work x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_work : s5i_work.
Lemma is_have__iset_work : forall x v, IS.is_have (IS.iset_work x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_work : s5i_work.
Lemma is_next__iset_work : forall x v, IS.is_next (IS.iset_work x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_work : s5i_work.
Lemma is_lens__iset_work : forall x v, IS.is_lens (IS.iset_work x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_work : s5i_work.
Lemma is_work__iset_work : forall x v, IS.is_work (IS.iset_work x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_work : s5i_work.
Lemma is_codes__iset_work : forall x v, IS.is_codes (IS.iset_work x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_work : s5i_work.
Lemma is_sane__iset_work : forall x v, IS.is_sane (IS.iset_work x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_work : s5i_work.
Lemma is_back__iset_work : forall x v, IS.is_back (IS.iset_work x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_work : s5i_work.
Lemma is_was__iset_work : forall x v, IS.is_was (IS.iset_work x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_work : s5i_work.
Lemma is_self_blk__iset_work : forall x v, IS.is_self_blk (IS.iset_work x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_work : s5i_work.
Lemma is_mode__iset_codes : forall x v, IS.is_mode (IS.iset_codes x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_codes : s5i_codes.
Lemma is_last__iset_codes : forall x v, IS.is_last (IS.iset_codes x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_codes : s5i_codes.
Lemma is_wrap__iset_codes : forall x v, IS.is_wrap (IS.iset_codes x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_codes : s5i_codes.
Lemma is_havedict__iset_codes : forall x v, IS.is_havedict (IS.iset_codes x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_codes : s5i_codes.
Lemma is_flags__iset_codes : forall x v, IS.is_flags (IS.iset_codes x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_codes : s5i_codes.
Lemma is_dmax__iset_codes : forall x v, IS.is_dmax (IS.iset_codes x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_codes : s5i_codes.
Lemma is_check__iset_codes : forall x v, IS.is_check (IS.iset_codes x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_codes : s5i_codes.
Lemma is_total__iset_codes : forall x v, IS.is_total (IS.iset_codes x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_codes : s5i_codes.
Lemma is_head__iset_codes : forall x v, IS.is_head (IS.iset_codes x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_codes : s5i_codes.
Lemma is_wbits__iset_codes : forall x v, IS.is_wbits (IS.iset_codes x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_codes : s5i_codes.
Lemma is_wsize__iset_codes : forall x v, IS.is_wsize (IS.iset_codes x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_codes : s5i_codes.
Lemma is_whave__iset_codes : forall x v, IS.is_whave (IS.iset_codes x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_codes : s5i_codes.
Lemma is_wnext__iset_codes : forall x v, IS.is_wnext (IS.iset_codes x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_codes : s5i_codes.
Lemma is_window__iset_codes : forall x v, IS.is_window (IS.iset_codes x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_codes : s5i_codes.
Lemma is_window_blk__iset_codes : forall x v, IS.is_window_blk (IS.iset_codes x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_codes : s5i_codes.
Lemma is_hold__iset_codes : forall x v, IS.is_hold (IS.iset_codes x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_codes : s5i_codes.
Lemma is_bits__iset_codes : forall x v, IS.is_bits (IS.iset_codes x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_codes : s5i_codes.
Lemma is_length__iset_codes : forall x v, IS.is_length (IS.iset_codes x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_codes : s5i_codes.
Lemma is_offset__iset_codes : forall x v, IS.is_offset (IS.iset_codes x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_codes : s5i_codes.
Lemma is_extra__iset_codes : forall x v, IS.is_extra (IS.iset_codes x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_codes : s5i_codes.
Lemma is_lencode__iset_codes : forall x v, IS.is_lencode (IS.iset_codes x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_codes : s5i_codes.
Lemma is_distcode__iset_codes : forall x v, IS.is_distcode (IS.iset_codes x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_codes : s5i_codes.
Lemma is_lenbits__iset_codes : forall x v, IS.is_lenbits (IS.iset_codes x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_codes : s5i_codes.
Lemma is_distbits__iset_codes : forall x v, IS.is_distbits (IS.iset_codes x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_codes : s5i_codes.
Lemma is_ncode__iset_codes : forall x v, IS.is_ncode (IS.iset_codes x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_codes : s5i_codes.
Lemma is_nlen__iset_codes : forall x v, IS.is_nlen (IS.iset_codes x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_codes : s5i_codes.
Lemma is_ndist__iset_codes : forall x v, IS.is_ndist (IS.iset_codes x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_codes : s5i_codes.
Lemma is_have__iset_codes : forall x v, IS.is_have (IS.iset_codes x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_codes : s5i_codes.
Lemma is_next__iset_codes : forall x v, IS.is_next (IS.iset_codes x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_codes : s5i_codes.
Lemma is_lens__iset_codes : forall x v, IS.is_lens (IS.iset_codes x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_codes : s5i_codes.
Lemma is_work__iset_codes : forall x v, IS.is_work (IS.iset_codes x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_codes : s5i_codes.
Lemma is_codes__iset_codes : forall x v, IS.is_codes (IS.iset_codes x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_codes : s5i_codes.
Lemma is_sane__iset_codes : forall x v, IS.is_sane (IS.iset_codes x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_codes : s5i_codes.
Lemma is_back__iset_codes : forall x v, IS.is_back (IS.iset_codes x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_codes : s5i_codes.
Lemma is_was__iset_codes : forall x v, IS.is_was (IS.iset_codes x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_codes : s5i_codes.
Lemma is_self_blk__iset_codes : forall x v, IS.is_self_blk (IS.iset_codes x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_codes : s5i_codes.
Lemma is_mode__iset_sane : forall x v, IS.is_mode (IS.iset_sane x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_sane : s5i_sane.
Lemma is_last__iset_sane : forall x v, IS.is_last (IS.iset_sane x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_sane : s5i_sane.
Lemma is_wrap__iset_sane : forall x v, IS.is_wrap (IS.iset_sane x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_sane : s5i_sane.
Lemma is_havedict__iset_sane : forall x v, IS.is_havedict (IS.iset_sane x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_sane : s5i_sane.
Lemma is_flags__iset_sane : forall x v, IS.is_flags (IS.iset_sane x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_sane : s5i_sane.
Lemma is_dmax__iset_sane : forall x v, IS.is_dmax (IS.iset_sane x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_sane : s5i_sane.
Lemma is_check__iset_sane : forall x v, IS.is_check (IS.iset_sane x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_sane : s5i_sane.
Lemma is_total__iset_sane : forall x v, IS.is_total (IS.iset_sane x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_sane : s5i_sane.
Lemma is_head__iset_sane : forall x v, IS.is_head (IS.iset_sane x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_sane : s5i_sane.
Lemma is_wbits__iset_sane : forall x v, IS.is_wbits (IS.iset_sane x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_sane : s5i_sane.
Lemma is_wsize__iset_sane : forall x v, IS.is_wsize (IS.iset_sane x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_sane : s5i_sane.
Lemma is_whave__iset_sane : forall x v, IS.is_whave (IS.iset_sane x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_sane : s5i_sane.
Lemma is_wnext__iset_sane : forall x v, IS.is_wnext (IS.iset_sane x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_sane : s5i_sane.
Lemma is_window__iset_sane : forall x v, IS.is_window (IS.iset_sane x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_sane : s5i_sane.
Lemma is_window_blk__iset_sane : forall x v, IS.is_window_blk (IS.iset_sane x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_sane : s5i_sane.
Lemma is_hold__iset_sane : forall x v, IS.is_hold (IS.iset_sane x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_sane : s5i_sane.
Lemma is_bits__iset_sane : forall x v, IS.is_bits (IS.iset_sane x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_sane : s5i_sane.
Lemma is_length__iset_sane : forall x v, IS.is_length (IS.iset_sane x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_sane : s5i_sane.
Lemma is_offset__iset_sane : forall x v, IS.is_offset (IS.iset_sane x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_sane : s5i_sane.
Lemma is_extra__iset_sane : forall x v, IS.is_extra (IS.iset_sane x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_sane : s5i_sane.
Lemma is_lencode__iset_sane : forall x v, IS.is_lencode (IS.iset_sane x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_sane : s5i_sane.
Lemma is_distcode__iset_sane : forall x v, IS.is_distcode (IS.iset_sane x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_sane : s5i_sane.
Lemma is_lenbits__iset_sane : forall x v, IS.is_lenbits (IS.iset_sane x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_sane : s5i_sane.
Lemma is_distbits__iset_sane : forall x v, IS.is_distbits (IS.iset_sane x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_sane : s5i_sane.
Lemma is_ncode__iset_sane : forall x v, IS.is_ncode (IS.iset_sane x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_sane : s5i_sane.
Lemma is_nlen__iset_sane : forall x v, IS.is_nlen (IS.iset_sane x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_sane : s5i_sane.
Lemma is_ndist__iset_sane : forall x v, IS.is_ndist (IS.iset_sane x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_sane : s5i_sane.
Lemma is_have__iset_sane : forall x v, IS.is_have (IS.iset_sane x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_sane : s5i_sane.
Lemma is_next__iset_sane : forall x v, IS.is_next (IS.iset_sane x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_sane : s5i_sane.
Lemma is_lens__iset_sane : forall x v, IS.is_lens (IS.iset_sane x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_sane : s5i_sane.
Lemma is_work__iset_sane : forall x v, IS.is_work (IS.iset_sane x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_sane : s5i_sane.
Lemma is_codes__iset_sane : forall x v, IS.is_codes (IS.iset_sane x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_sane : s5i_sane.
Lemma is_sane__iset_sane : forall x v, IS.is_sane (IS.iset_sane x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_sane : s5i_sane.
Lemma is_back__iset_sane : forall x v, IS.is_back (IS.iset_sane x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_sane : s5i_sane.
Lemma is_was__iset_sane : forall x v, IS.is_was (IS.iset_sane x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_sane : s5i_sane.
Lemma is_self_blk__iset_sane : forall x v, IS.is_self_blk (IS.iset_sane x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_sane : s5i_sane.
Lemma is_mode__iset_back : forall x v, IS.is_mode (IS.iset_back x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_back : s5i_back.
Lemma is_last__iset_back : forall x v, IS.is_last (IS.iset_back x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_back : s5i_back.
Lemma is_wrap__iset_back : forall x v, IS.is_wrap (IS.iset_back x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_back : s5i_back.
Lemma is_havedict__iset_back : forall x v, IS.is_havedict (IS.iset_back x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_back : s5i_back.
Lemma is_flags__iset_back : forall x v, IS.is_flags (IS.iset_back x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_back : s5i_back.
Lemma is_dmax__iset_back : forall x v, IS.is_dmax (IS.iset_back x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_back : s5i_back.
Lemma is_check__iset_back : forall x v, IS.is_check (IS.iset_back x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_back : s5i_back.
Lemma is_total__iset_back : forall x v, IS.is_total (IS.iset_back x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_back : s5i_back.
Lemma is_head__iset_back : forall x v, IS.is_head (IS.iset_back x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_back : s5i_back.
Lemma is_wbits__iset_back : forall x v, IS.is_wbits (IS.iset_back x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_back : s5i_back.
Lemma is_wsize__iset_back : forall x v, IS.is_wsize (IS.iset_back x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_back : s5i_back.
Lemma is_whave__iset_back : forall x v, IS.is_whave (IS.iset_back x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_back : s5i_back.
Lemma is_wnext__iset_back : forall x v, IS.is_wnext (IS.iset_back x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_back : s5i_back.
Lemma is_window__iset_back : forall x v, IS.is_window (IS.iset_back x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_back : s5i_back.
Lemma is_window_blk__iset_back : forall x v, IS.is_window_blk (IS.iset_back x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_back : s5i_back.
Lemma is_hold__iset_back : forall x v, IS.is_hold (IS.iset_back x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_back : s5i_back.
Lemma is_bits__iset_back : forall x v, IS.is_bits (IS.iset_back x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_back : s5i_back.
Lemma is_length__iset_back : forall x v, IS.is_length (IS.iset_back x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_back : s5i_back.
Lemma is_offset__iset_back : forall x v, IS.is_offset (IS.iset_back x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_back : s5i_back.
Lemma is_extra__iset_back : forall x v, IS.is_extra (IS.iset_back x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_back : s5i_back.
Lemma is_lencode__iset_back : forall x v, IS.is_lencode (IS.iset_back x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_back : s5i_back.
Lemma is_distcode__iset_back : forall x v, IS.is_distcode (IS.iset_back x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_back : s5i_back.
Lemma is_lenbits__iset_back : forall x v, IS.is_lenbits (IS.iset_back x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_back : s5i_back.
Lemma is_distbits__iset_back : forall x v, IS.is_distbits (IS.iset_back x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_back : s5i_back.
Lemma is_ncode__iset_back : forall x v, IS.is_ncode (IS.iset_back x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_back : s5i_back.
Lemma is_nlen__iset_back : forall x v, IS.is_nlen (IS.iset_back x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_back : s5i_back.
Lemma is_ndist__iset_back : forall x v, IS.is_ndist (IS.iset_back x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_back : s5i_back.
Lemma is_have__iset_back : forall x v, IS.is_have (IS.iset_back x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_back : s5i_back.
Lemma is_next__iset_back : forall x v, IS.is_next (IS.iset_back x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_back : s5i_back.
Lemma is_lens__iset_back : forall x v, IS.is_lens (IS.iset_back x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_back : s5i_back.
Lemma is_work__iset_back : forall x v, IS.is_work (IS.iset_back x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_back : s5i_back.
Lemma is_codes__iset_back : forall x v, IS.is_codes (IS.iset_back x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_back : s5i_back.
Lemma is_sane__iset_back : forall x v, IS.is_sane (IS.iset_back x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_back : s5i_back.
Lemma is_back__iset_back : forall x v, IS.is_back (IS.iset_back x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_back : s5i_back.
Lemma is_was__iset_back : forall x v, IS.is_was (IS.iset_back x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_back : s5i_back.
Lemma is_self_blk__iset_back : forall x v, IS.is_self_blk (IS.iset_back x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_back : s5i_back.
Lemma is_mode__iset_was : forall x v, IS.is_mode (IS.iset_was x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_was : s5i_was.
Lemma is_last__iset_was : forall x v, IS.is_last (IS.iset_was x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_was : s5i_was.
Lemma is_wrap__iset_was : forall x v, IS.is_wrap (IS.iset_was x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_was : s5i_was.
Lemma is_havedict__iset_was : forall x v, IS.is_havedict (IS.iset_was x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_was : s5i_was.
Lemma is_flags__iset_was : forall x v, IS.is_flags (IS.iset_was x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_was : s5i_was.
Lemma is_dmax__iset_was : forall x v, IS.is_dmax (IS.iset_was x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_was : s5i_was.
Lemma is_check__iset_was : forall x v, IS.is_check (IS.iset_was x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_was : s5i_was.
Lemma is_total__iset_was : forall x v, IS.is_total (IS.iset_was x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_was : s5i_was.
Lemma is_head__iset_was : forall x v, IS.is_head (IS.iset_was x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_was : s5i_was.
Lemma is_wbits__iset_was : forall x v, IS.is_wbits (IS.iset_was x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_was : s5i_was.
Lemma is_wsize__iset_was : forall x v, IS.is_wsize (IS.iset_was x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_was : s5i_was.
Lemma is_whave__iset_was : forall x v, IS.is_whave (IS.iset_was x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_was : s5i_was.
Lemma is_wnext__iset_was : forall x v, IS.is_wnext (IS.iset_was x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_was : s5i_was.
Lemma is_window__iset_was : forall x v, IS.is_window (IS.iset_was x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_was : s5i_was.
Lemma is_window_blk__iset_was : forall x v, IS.is_window_blk (IS.iset_was x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_was : s5i_was.
Lemma is_hold__iset_was : forall x v, IS.is_hold (IS.iset_was x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_was : s5i_was.
Lemma is_bits__iset_was : forall x v, IS.is_bits (IS.iset_was x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_was : s5i_was.
Lemma is_length__iset_was : forall x v, IS.is_length (IS.iset_was x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_was : s5i_was.
Lemma is_offset__iset_was : forall x v, IS.is_offset (IS.iset_was x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_was : s5i_was.
Lemma is_extra__iset_was : forall x v, IS.is_extra (IS.iset_was x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_was : s5i_was.
Lemma is_lencode__iset_was : forall x v, IS.is_lencode (IS.iset_was x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_was : s5i_was.
Lemma is_distcode__iset_was : forall x v, IS.is_distcode (IS.iset_was x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_was : s5i_was.
Lemma is_lenbits__iset_was : forall x v, IS.is_lenbits (IS.iset_was x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_was : s5i_was.
Lemma is_distbits__iset_was : forall x v, IS.is_distbits (IS.iset_was x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_was : s5i_was.
Lemma is_ncode__iset_was : forall x v, IS.is_ncode (IS.iset_was x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_was : s5i_was.
Lemma is_nlen__iset_was : forall x v, IS.is_nlen (IS.iset_was x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_was : s5i_was.
Lemma is_ndist__iset_was : forall x v, IS.is_ndist (IS.iset_was x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_was : s5i_was.
Lemma is_have__iset_was : forall x v, IS.is_have (IS.iset_was x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_was : s5i_was.
Lemma is_next__iset_was : forall x v, IS.is_next (IS.iset_was x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_was : s5i_was.
Lemma is_lens__iset_was : forall x v, IS.is_lens (IS.iset_was x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_was : s5i_was.
Lemma is_work__iset_was : forall x v, IS.is_work (IS.iset_was x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_was : s5i_was.
Lemma is_codes__iset_was : forall x v, IS.is_codes (IS.iset_was x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_was : s5i_was.
Lemma is_sane__iset_was : forall x v, IS.is_sane (IS.iset_was x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_was : s5i_was.
Lemma is_back__iset_was : forall x v, IS.is_back (IS.iset_was x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_was : s5i_was.
Lemma is_was__iset_was : forall x v, IS.is_was (IS.iset_was x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_was : s5i_was.
Lemma is_self_blk__iset_was : forall x v, IS.is_self_blk (IS.iset_was x v) = IS.is_self_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_was : s5i_was.
Lemma is_mode__iset_self_blk : forall x v, IS.is_mode (IS.iset_self_blk x v) = IS.is_mode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_mode__iset_self_blk : s5i_self_blk.
Lemma is_last__iset_self_blk : forall x v, IS.is_last (IS.iset_self_blk x v) = IS.is_last x. Proof. reflexivity. Qed.
Global Hint Rewrite is_last__iset_self_blk : s5i_self_blk.
Lemma is_wrap__iset_self_blk : forall x v, IS.is_wrap (IS.iset_self_blk x v) = IS.is_wrap x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wrap__iset_self_blk : s5i_self_blk.
Lemma is_havedict__iset_self_blk : forall x v, IS.is_havedict (IS.iset_self_blk x v) = IS.is_havedict x. Proof. reflexivity. Qed.
Global Hint Rewrite is_havedict__iset_self_blk : s5i_self_blk.
Lemma is_flags__iset_self_blk : forall x v, IS.is_flags (IS.iset_self_blk x v) = IS.is_flags x. Proof. reflexivity. Qed.
Global Hint Rewrite is_flags__iset_self_blk : s5i_self_blk.
Lemma is_dmax__iset_self_blk : forall x v, IS.is_dmax (IS.iset_self_blk x v) = IS.is_dmax x. Proof. reflexivity. Qed.
Global Hint Rewrite is_dmax__iset_self_blk : s5i_self_blk.
Lemma is_check__iset_self_blk : forall x v, IS.is_check (IS.iset_self_blk x v) = IS.is_check x. Proof. reflexivity. Qed.
Global Hint Rewrite is_check__iset_self_blk : s5i_self_blk.
Lemma is_total__iset_self_blk : forall x v, IS.is_total (IS.iset_self_blk x v) = IS.is_total x. Proof. reflexivity. Qed.
Global Hint Rewrite is_total__iset_self_blk : s5i_self_blk.
Lemma is_head__iset_self_blk : forall x v, IS.is_head (IS.iset_self_blk x v) = IS.is_head x. Proof. reflexivity. Qed.
Global Hint Rewrite is_head__iset_self_blk : s5i_self_blk.
Lemma is_wbits__iset_self_blk : forall x v, IS.is_wbits (IS.iset_self_blk x v) = IS.is_wbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wbits__iset_self_blk : s5i_self_blk.
Lemma is_wsize__iset_self_blk : forall x v, IS.is_wsize (IS.iset_self_blk x v) = IS.is_wsize x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wsize__iset_self_blk : s5i_self_blk.
Lemma is_whave__iset_self_blk : forall x v, IS.is_whave (IS.iset_self_blk x v) = IS.is_whave x. Proof. reflexivity. Qed.
Global Hint Rewrite is_whave__iset_self_blk : s5i_self_blk.
Lemma is_wnext__iset_self_blk : forall x v, IS.is_wnext (IS.iset_self_blk x v) = IS.is_wnext x. Proof. reflexivity. Qed.
Global Hint Rewrite is_wnext__iset_self_blk : s5i_self_blk.
Lemma is_window__iset_self_blk : forall x v, IS.is_window (IS.iset_self_blk x v) = IS.is_window x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window__iset_self_blk : s5i_self_blk.
Lemma is_window_blk__iset_self_blk : forall x v, IS.is_window_blk (IS.iset_self_blk x v) = IS.is_window_blk x. Proof. reflexivity. Qed.
Global Hint Rewrite is_window_blk__iset_self_blk : s5i_self_blk.
Lemma is_hold__iset_self_blk : forall x v, IS.is_hold (IS.iset_self_blk x v) = IS.is_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite is_hold__iset_self_blk : s5i_self_blk.
Lemma is_bits__iset_self_blk : forall x v, IS.is_bits (IS.iset_self_blk x v) = IS.is_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_bits__iset_self_blk : s5i_self_blk.
Lemma is_length__iset_self_blk : forall x v, IS.is_length (IS.iset_self_blk x v) = IS.is_length x. Proof. reflexivity. Qed.
Global Hint Rewrite is_length__iset_self_blk : s5i_self_blk.
Lemma is_offset__iset_self_blk : forall x v, IS.is_offset (IS.iset_self_blk x v) = IS.is_offset x. Proof. reflexivity. Qed.
Global Hint Rewrite is_offset__iset_self_blk : s5i_self_blk.
Lemma is_extra__iset_self_blk : forall x v, IS.is_extra (IS.iset_self_blk x v) = IS.is_extra x. Proof. reflexivity. Qed.
Global Hint Rewrite is_extra__iset_self_blk : s5i_self_blk.
Lemma is_lencode__iset_self_blk : forall x v, IS.is_lencode (IS.iset_self_blk x v) = IS.is_lencode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lencode__iset_self_blk : s5i_self_blk.
Lemma is_distcode__iset_self_blk : forall x v, IS.is_distcode (IS.iset_self_blk x v) = IS.is_distcode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distcode__iset_self_blk : s5i_self_blk.
Lemma is_lenbits__iset_self_blk : forall x v, IS.is_lenbits (IS.iset_self_blk x v) = IS.is_lenbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lenbits__iset_self_blk : s5i_self_blk.
Lemma is_distbits__iset_self_blk : forall x v, IS.is_distbits (IS.iset_self_blk x v) = IS.is_distbits x. Proof. reflexivity. Qed.
Global Hint Rewrite is_distbits__iset_self_blk : s5i_self_blk.
Lemma is_ncode__iset_self_blk : forall x v, IS.is_ncode (IS.iset_self_blk x v) = IS.is_ncode x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ncode__iset_self_blk : s5i_self_blk.
Lemma is_nlen__iset_self_blk : forall x v, IS.is_nlen (IS.iset_self_blk x v) = IS.is_nlen x. Proof. reflexivity. Qed.
Global Hint Rewrite is_nlen__iset_self_blk : s5i_self_blk.
Lemma is_ndist__iset_self_blk : forall x v, IS.is_ndist (IS.iset_self_blk x v) = IS.is_ndist x. Proof. reflexivity. Qed.
Global Hint Rewrite is_ndist__iset_self_blk : s5i_self_blk.
Lemma is_have__iset_self_blk : forall x v, IS.is_have (IS.iset_self_blk x v) = IS.is_have x. Proof. reflexivity. Qed.
Global Hint Rewrite is_have__iset_self_blk : s5i_self_blk.
Lemma is_next__iset_self_blk : forall x v, IS.is_next (IS.iset_self_blk x v) = IS.is_next x. Proof. reflexivity. Qed.
Global Hint Rewrite is_next__iset_self_blk : s5i_self_blk.
Lemma is_lens__iset_self_blk : forall x v, IS.is_lens (IS.iset_self_blk x v) = IS.is_lens x. Proof. reflexivity. Qed.
Global Hint Rewrite is_lens__iset_self_blk : s5i_self_blk.
Lemma is_work__iset_self_blk : forall x v, IS.is_work (IS.iset_self_blk x v) = IS.is_work x. Proof. reflexivity. Qed.
Global Hint Rewrite is_work__iset_self_blk : s5i_self_blk.
Lemma is_codes__iset_self_blk : forall x v, IS.is_codes (IS.iset_self_blk x v) = IS.is_codes x. Proof. reflexivity. Qed.
Global Hint Rewrite is_codes__iset_self_blk : s5i_self_blk.
Lemma is_sane__iset_self_blk : forall x v, IS.is_sane (IS.iset_self_blk x v) = IS.is_sane x. Proof. reflexivity. Qed.
Global Hint Rewrite is_sane__iset_self_blk : s5i_self_blk.
Lemma is_back__iset_self_blk : forall x v, IS.is_back (IS.iset_self_blk x v) = IS.is_back x. Proof. reflexivity. Qed.
Global Hint Rewrite is_back__iset_self_blk : s5i_self_blk.
Lemma is_was__iset_self_blk : forall x v, IS.is_was (IS.iset_self_blk x v) = IS.is_was x. Proof. reflexivity. Qed.
Global Hint Rewrite is_was__iset_self_blk : s5i_self_blk.
Lemma is_self_blk__iset_self_blk : forall x v, IS.is_self_blk (IS.iset_self_blk x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite is_self_blk__iset_self_blk : s5i_self_blk.
Lemma ic_input__icset_input : forall x v, IS.ic_input (IS.icset_input x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_input : s5ic_input.
Lemma ic_next_in__icset_input : forall x v, IS.ic_next_in (IS.icset_input x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_input : s5ic_input.
Lemma ic_avail_in__icset_input : forall x v, IS.ic_avail_in (IS.icset_input x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_input : s5ic_input.
Lemma ic_outbuf__icset_input : forall x v, IS.ic_outbuf (IS.icset_input x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_input : s5ic_input.
Lemma ic_next_out__icset_input : forall x v, IS.ic_next_out (IS.icset_input x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_input : s5ic_input.
Lemma ic_avail_out__icset_input : forall x v, IS.ic_avail_out (IS.icset_input x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_input : s5ic_input.
Lemma ic_total_in__icset_input : forall x v, IS.ic_total_in (IS.icset_input x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_input : s5ic_input.
Lemma ic_total_out__icset_input : forall x v, IS.ic_total_out (IS.icset_input x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_input : s5ic_input.
Lemma ic_adler__icset_input : forall x v, IS.ic_adler (IS.icset_input x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_input : s5ic_input.
Lemma ic_data_type__icset_input : forall x v, IS.ic_data_type (IS.icset_input x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_input : s5ic_input.
Lemma ic_msg__icset_input : forall x v, IS.ic_msg (IS.icset_input x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_input : s5ic_input.
Lemma ic_input__icset_next_in : forall x v, IS.ic_input (IS.icset_next_in x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_next_in : s5ic_next_in.
Lemma ic_next_in__icset_next_in : forall x v, IS.ic_next_in (IS.icset_next_in x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_next_in : s5ic_next_in.
Lemma ic_avail_in__icset_next_in : forall x v, IS.ic_avail_in (IS.icset_next_in x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_next_in : s5ic_next_in.
Lemma ic_outbuf__icset_next_in : forall x v, IS.ic_outbuf (IS.icset_next_in x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_next_in : s5ic_next_in.
Lemma ic_next_out__icset_next_in : forall x v, IS.ic_next_out (IS.icset_next_in x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_next_in : s5ic_next_in.
Lemma ic_avail_out__icset_next_in : forall x v, IS.ic_avail_out (IS.icset_next_in x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_next_in : s5ic_next_in.
Lemma ic_total_in__icset_next_in : forall x v, IS.ic_total_in (IS.icset_next_in x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_next_in : s5ic_next_in.
Lemma ic_total_out__icset_next_in : forall x v, IS.ic_total_out (IS.icset_next_in x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_next_in : s5ic_next_in.
Lemma ic_adler__icset_next_in : forall x v, IS.ic_adler (IS.icset_next_in x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_next_in : s5ic_next_in.
Lemma ic_data_type__icset_next_in : forall x v, IS.ic_data_type (IS.icset_next_in x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_next_in : s5ic_next_in.
Lemma ic_msg__icset_next_in : forall x v, IS.ic_msg (IS.icset_next_in x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_next_in : s5ic_next_in.
Lemma ic_input__icset_avail_in : forall x v, IS.ic_input (IS.icset_avail_in x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_avail_in : s5ic_avail_in.
Lemma ic_next_in__icset_avail_in : forall x v, IS.ic_next_in (IS.icset_avail_in x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_avail_in : s5ic_avail_in.
Lemma ic_avail_in__icset_avail_in : forall x v, IS.ic_avail_in (IS.icset_avail_in x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_avail_in : s5ic_avail_in.
Lemma ic_outbuf__icset_avail_in : forall x v, IS.ic_outbuf (IS.icset_avail_in x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_avail_in : s5ic_avail_in.
Lemma ic_next_out__icset_avail_in : forall x v, IS.ic_next_out (IS.icset_avail_in x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_avail_in : s5ic_avail_in.
Lemma ic_avail_out__icset_avail_in : forall x v, IS.ic_avail_out (IS.icset_avail_in x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_avail_in : s5ic_avail_in.
Lemma ic_total_in__icset_avail_in : forall x v, IS.ic_total_in (IS.icset_avail_in x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_avail_in : s5ic_avail_in.
Lemma ic_total_out__icset_avail_in : forall x v, IS.ic_total_out (IS.icset_avail_in x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_avail_in : s5ic_avail_in.
Lemma ic_adler__icset_avail_in : forall x v, IS.ic_adler (IS.icset_avail_in x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_avail_in : s5ic_avail_in.
Lemma ic_data_type__icset_avail_in : forall x v, IS.ic_data_type (IS.icset_avail_in x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_avail_in : s5ic_avail_in.
Lemma ic_msg__icset_avail_in : forall x v, IS.ic_msg (IS.icset_avail_in x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_avail_in : s5ic_avail_in.
Lemma ic_input__icset_outbuf : forall x v, IS.ic_input (IS.icset_outbuf x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_outbuf : s5ic_outbuf.
Lemma ic_next_in__icset_outbuf : forall x v, IS.ic_next_in (IS.icset_outbuf x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_outbuf : s5ic_outbuf.
Lemma ic_avail_in__icset_outbuf : forall x v, IS.ic_avail_in (IS.icset_outbuf x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_outbuf : s5ic_outbuf.
Lemma ic_outbuf__icset_outbuf : forall x v, IS.ic_outbuf (IS.icset_outbuf x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_outbuf : s5ic_outbuf.
Lemma ic_next_out__icset_outbuf : forall x v, IS.ic_next_out (IS.icset_outbuf x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_outbuf : s5ic_outbuf.
Lemma ic_avail_out__icset_outbuf : forall x v, IS.ic_avail_out (IS.icset_outbuf x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_outbuf : s5ic_outbuf.
Lemma ic_total_in__icset_outbuf : forall x v, IS.ic_total_in (IS.icset_outbuf x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_outbuf : s5ic_outbuf.
Lemma ic_total_out__icset_outbuf : forall x v, IS.ic_total_out (IS.icset_outbuf x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_outbuf : s5ic_outbuf.
Lemma ic_adler__icset_outbuf : forall x v, IS.ic_adler (IS.icset_outbuf x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_outbuf : s5ic_outbuf.
Lemma ic_data_type__icset_outbuf : forall x v, IS.ic_data_type (IS.icset_outbuf x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_outbuf : s5ic_outbuf.
Lemma ic_msg__icset_outbuf : forall x v, IS.ic_msg (IS.icset_outbuf x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_outbuf : s5ic_outbuf.
Lemma ic_input__icset_next_out : forall x v, IS.ic_input (IS.icset_next_out x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_next_out : s5ic_next_out.
Lemma ic_next_in__icset_next_out : forall x v, IS.ic_next_in (IS.icset_next_out x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_next_out : s5ic_next_out.
Lemma ic_avail_in__icset_next_out : forall x v, IS.ic_avail_in (IS.icset_next_out x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_next_out : s5ic_next_out.
Lemma ic_outbuf__icset_next_out : forall x v, IS.ic_outbuf (IS.icset_next_out x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_next_out : s5ic_next_out.
Lemma ic_next_out__icset_next_out : forall x v, IS.ic_next_out (IS.icset_next_out x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_next_out : s5ic_next_out.
Lemma ic_avail_out__icset_next_out : forall x v, IS.ic_avail_out (IS.icset_next_out x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_next_out : s5ic_next_out.
Lemma ic_total_in__icset_next_out : forall x v, IS.ic_total_in (IS.icset_next_out x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_next_out : s5ic_next_out.
Lemma ic_total_out__icset_next_out : forall x v, IS.ic_total_out (IS.icset_next_out x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_next_out : s5ic_next_out.
Lemma ic_adler__icset_next_out : forall x v, IS.ic_adler (IS.icset_next_out x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_next_out : s5ic_next_out.
Lemma ic_data_type__icset_next_out : forall x v, IS.ic_data_type (IS.icset_next_out x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_next_out : s5ic_next_out.
Lemma ic_msg__icset_next_out : forall x v, IS.ic_msg (IS.icset_next_out x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_next_out : s5ic_next_out.
Lemma ic_input__icset_avail_out : forall x v, IS.ic_input (IS.icset_avail_out x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_avail_out : s5ic_avail_out.
Lemma ic_next_in__icset_avail_out : forall x v, IS.ic_next_in (IS.icset_avail_out x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_avail_out : s5ic_avail_out.
Lemma ic_avail_in__icset_avail_out : forall x v, IS.ic_avail_in (IS.icset_avail_out x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_avail_out : s5ic_avail_out.
Lemma ic_outbuf__icset_avail_out : forall x v, IS.ic_outbuf (IS.icset_avail_out x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_avail_out : s5ic_avail_out.
Lemma ic_next_out__icset_avail_out : forall x v, IS.ic_next_out (IS.icset_avail_out x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_avail_out : s5ic_avail_out.
Lemma ic_avail_out__icset_avail_out : forall x v, IS.ic_avail_out (IS.icset_avail_out x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_avail_out : s5ic_avail_out.
Lemma ic_total_in__icset_avail_out : forall x v, IS.ic_total_in (IS.icset_avail_out x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_avail_out : s5ic_avail_out.
Lemma ic_total_out__icset_avail_out : forall x v, IS.ic_total_out (IS.icset_avail_out x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_avail_out : s5ic_avail_out.
Lemma ic_adler__icset_avail_out : forall x v, IS.ic_adler (IS.icset_avail_out x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_avail_out : s5ic_avail_out.
Lemma ic_data_type__icset_avail_out : forall x v, IS.ic_data_type (IS.icset_avail_out x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_avail_out : s5ic_avail_out.
Lemma ic_msg__icset_avail_out : forall x v, IS.ic_msg (IS.icset_avail_out x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_avail_out : s5ic_avail_out.
Lemma ic_input__icset_total_in : forall x v, IS.ic_input (IS.icset_total_in x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_total_in : s5ic_total_in.
Lemma ic_next_in__icset_total_in : forall x v, IS.ic_next_in (IS.icset_total_in x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_total_in : s5ic_total_in.
Lemma ic_avail_in__icset_total_in : forall x v, IS.ic_avail_in (IS.icset_total_in x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_total_in : s5ic_total_in.
Lemma ic_outbuf__icset_total_in : forall x v, IS.ic_outbuf (IS.icset_total_in x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_total_in : s5ic_total_in.
Lemma ic_next_out__icset_total_in : forall x v, IS.ic_next_out (IS.icset_total_in x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_total_in : s5ic_total_in.
Lemma ic_avail_out__icset_total_in : forall x v, IS.ic_avail_out (IS.icset_total_in x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_total_in : s5ic_total_in.
Lemma ic_total_in__icset_total_in : forall x v, IS.ic_total_in (IS.icset_total_in x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_total_in : s5ic_total_in.
Lemma ic_total_out__icset_total_in : forall x v, IS.ic_total_out (IS.icset_total_in x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_total_in : s5ic_total_in.
Lemma ic_adler__icset_total_in : forall x v, IS.ic_adler (IS.icset_total_in x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_total_in : s5ic_total_in.
Lemma ic_data_type__icset_total_in : forall x v, IS.ic_data_type (IS.icset_total_in x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_total_in : s5ic_total_in.
Lemma ic_msg__icset_total_in : forall x v, IS.ic_msg (IS.icset_total_in x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_total_in : s5ic_total_in.
Lemma ic_input__icset_total_out : forall x v, IS.ic_input (IS.icset_total_out x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_total_out : s5ic_total_out.
Lemma ic_next_in__icset_total_out : forall x v, IS.ic_next_in (IS.icset_total_out x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_total_out : s5ic_total_out.
Lemma ic_avail_in__icset_total_out : forall x v, IS.ic_avail_in (IS.icset_total_out x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_total_out : s5ic_total_out.
Lemma ic_outbuf__icset_total_out : forall x v, IS.ic_outbuf (IS.icset_total_out x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_total_out : s5ic_total_out.
Lemma ic_next_out__icset_total_out : forall x v, IS.ic_next_out (IS.icset_total_out x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_total_out : s5ic_total_out.
Lemma ic_avail_out__icset_total_out : forall x v, IS.ic_avail_out (IS.icset_total_out x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_total_out : s5ic_total_out.
Lemma ic_total_in__icset_total_out : forall x v, IS.ic_total_in (IS.icset_total_out x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_total_out : s5ic_total_out.
Lemma ic_total_out__icset_total_out : forall x v, IS.ic_total_out (IS.icset_total_out x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_total_out : s5ic_total_out.
Lemma ic_adler__icset_total_out : forall x v, IS.ic_adler (IS.icset_total_out x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_total_out : s5ic_total_out.
Lemma ic_data_type__icset_total_out : forall x v, IS.ic_data_type (IS.icset_total_out x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_total_out : s5ic_total_out.
Lemma ic_msg__icset_total_out : forall x v, IS.ic_msg (IS.icset_total_out x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_total_out : s5ic_total_out.
Lemma ic_input__icset_adler : forall x v, IS.ic_input (IS.icset_adler x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_adler : s5ic_adler.
Lemma ic_next_in__icset_adler : forall x v, IS.ic_next_in (IS.icset_adler x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_adler : s5ic_adler.
Lemma ic_avail_in__icset_adler : forall x v, IS.ic_avail_in (IS.icset_adler x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_adler : s5ic_adler.
Lemma ic_outbuf__icset_adler : forall x v, IS.ic_outbuf (IS.icset_adler x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_adler : s5ic_adler.
Lemma ic_next_out__icset_adler : forall x v, IS.ic_next_out (IS.icset_adler x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_adler : s5ic_adler.
Lemma ic_avail_out__icset_adler : forall x v, IS.ic_avail_out (IS.icset_adler x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_adler : s5ic_adler.
Lemma ic_total_in__icset_adler : forall x v, IS.ic_total_in (IS.icset_adler x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_adler : s5ic_adler.
Lemma ic_total_out__icset_adler : forall x v, IS.ic_total_out (IS.icset_adler x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_adler : s5ic_adler.
Lemma ic_adler__icset_adler : forall x v, IS.ic_adler (IS.icset_adler x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_adler : s5ic_adler.
Lemma ic_data_type__icset_adler : forall x v, IS.ic_data_type (IS.icset_adler x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_adler : s5ic_adler.
Lemma ic_msg__icset_adler : forall x v, IS.ic_msg (IS.icset_adler x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_adler : s5ic_adler.
Lemma ic_input__icset_data_type : forall x v, IS.ic_input (IS.icset_data_type x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_data_type : s5ic_data_type.
Lemma ic_next_in__icset_data_type : forall x v, IS.ic_next_in (IS.icset_data_type x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_data_type : s5ic_data_type.
Lemma ic_avail_in__icset_data_type : forall x v, IS.ic_avail_in (IS.icset_data_type x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_data_type : s5ic_data_type.
Lemma ic_outbuf__icset_data_type : forall x v, IS.ic_outbuf (IS.icset_data_type x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_data_type : s5ic_data_type.
Lemma ic_next_out__icset_data_type : forall x v, IS.ic_next_out (IS.icset_data_type x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_data_type : s5ic_data_type.
Lemma ic_avail_out__icset_data_type : forall x v, IS.ic_avail_out (IS.icset_data_type x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_data_type : s5ic_data_type.
Lemma ic_total_in__icset_data_type : forall x v, IS.ic_total_in (IS.icset_data_type x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_data_type : s5ic_data_type.
Lemma ic_total_out__icset_data_type : forall x v, IS.ic_total_out (IS.icset_data_type x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_data_type : s5ic_data_type.
Lemma ic_adler__icset_data_type : forall x v, IS.ic_adler (IS.icset_data_type x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_data_type : s5ic_data_type.
Lemma ic_data_type__icset_data_type : forall x v, IS.ic_data_type (IS.icset_data_type x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_data_type : s5ic_data_type.
Lemma ic_msg__icset_data_type : forall x v, IS.ic_msg (IS.icset_data_type x v) = IS.ic_msg x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_data_type : s5ic_data_type.
Lemma ic_input__icset_msg : forall x v, IS.ic_input (IS.icset_msg x v) = IS.ic_input x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_input__icset_msg : s5ic_msg.
Lemma ic_next_in__icset_msg : forall x v, IS.ic_next_in (IS.icset_msg x v) = IS.ic_next_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_in__icset_msg : s5ic_msg.
Lemma ic_avail_in__icset_msg : forall x v, IS.ic_avail_in (IS.icset_msg x v) = IS.ic_avail_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_in__icset_msg : s5ic_msg.
Lemma ic_outbuf__icset_msg : forall x v, IS.ic_outbuf (IS.icset_msg x v) = IS.ic_outbuf x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_outbuf__icset_msg : s5ic_msg.
Lemma ic_next_out__icset_msg : forall x v, IS.ic_next_out (IS.icset_msg x v) = IS.ic_next_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_next_out__icset_msg : s5ic_msg.
Lemma ic_avail_out__icset_msg : forall x v, IS.ic_avail_out (IS.icset_msg x v) = IS.ic_avail_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_avail_out__icset_msg : s5ic_msg.
Lemma ic_total_in__icset_msg : forall x v, IS.ic_total_in (IS.icset_msg x v) = IS.ic_total_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_in__icset_msg : s5ic_msg.
Lemma ic_total_out__icset_msg : forall x v, IS.ic_total_out (IS.icset_msg x v) = IS.ic_total_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_total_out__icset_msg : s5ic_msg.
Lemma ic_adler__icset_msg : forall x v, IS.ic_adler (IS.icset_msg x v) = IS.ic_adler x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_adler__icset_msg : s5ic_msg.
Lemma ic_data_type__icset_msg : forall x v, IS.ic_data_type (IS.icset_msg x v) = IS.ic_data_type x. Proof. reflexivity. Qed.
Global Hint Rewrite ic_data_type__icset_msg : s5ic_msg.
Lemma ic_msg__icset_msg : forall x v, IS.ic_msg (IS.icset_msg x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ic_msg__icset_msg : s5ic_msg.
Lemma ir_next__irset_next : forall x v, IS.ir_next (IS.irset_next x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_next : s5ir_next.
Lemma ir_have__irset_next : forall x v, IS.ir_have (IS.irset_next x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_next : s5ir_next.
Lemma ir_put__irset_next : forall x v, IS.ir_put (IS.irset_next x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_next : s5ir_next.
Lemma ir_left__irset_next : forall x v, IS.ir_left (IS.irset_next x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_next : s5ir_next.
Lemma ir_hold__irset_next : forall x v, IS.ir_hold (IS.irset_next x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_next : s5ir_next.
Lemma ir_bits__irset_next : forall x v, IS.ir_bits (IS.irset_next x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_next : s5ir_next.
Lemma ir_in__irset_next : forall x v, IS.ir_in (IS.irset_next x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_next : s5ir_next.
Lemma ir_out__irset_next : forall x v, IS.ir_out (IS.irset_next x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_next : s5ir_next.
Lemma ir_ret__irset_next : forall x v, IS.ir_ret (IS.irset_next x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_next : s5ir_next.
Lemma ir_next__irset_have : forall x v, IS.ir_next (IS.irset_have x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_have : s5ir_have.
Lemma ir_have__irset_have : forall x v, IS.ir_have (IS.irset_have x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_have : s5ir_have.
Lemma ir_put__irset_have : forall x v, IS.ir_put (IS.irset_have x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_have : s5ir_have.
Lemma ir_left__irset_have : forall x v, IS.ir_left (IS.irset_have x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_have : s5ir_have.
Lemma ir_hold__irset_have : forall x v, IS.ir_hold (IS.irset_have x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_have : s5ir_have.
Lemma ir_bits__irset_have : forall x v, IS.ir_bits (IS.irset_have x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_have : s5ir_have.
Lemma ir_in__irset_have : forall x v, IS.ir_in (IS.irset_have x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_have : s5ir_have.
Lemma ir_out__irset_have : forall x v, IS.ir_out (IS.irset_have x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_have : s5ir_have.
Lemma ir_ret__irset_have : forall x v, IS.ir_ret (IS.irset_have x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_have : s5ir_have.
Lemma ir_next__irset_put : forall x v, IS.ir_next (IS.irset_put x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_put : s5ir_put.
Lemma ir_have__irset_put : forall x v, IS.ir_have (IS.irset_put x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_put : s5ir_put.
Lemma ir_put__irset_put : forall x v, IS.ir_put (IS.irset_put x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_put : s5ir_put.
Lemma ir_left__irset_put : forall x v, IS.ir_left (IS.irset_put x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_put : s5ir_put.
Lemma ir_hold__irset_put : forall x v, IS.ir_hold (IS.irset_put x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_put : s5ir_put.
Lemma ir_bits__irset_put : forall x v, IS.ir_bits (IS.irset_put x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_put : s5ir_put.
Lemma ir_in__irset_put : forall x v, IS.ir_in (IS.irset_put x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_put : s5ir_put.
Lemma ir_out__irset_put : forall x v, IS.ir_out (IS.irset_put x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_put : s5ir_put.
Lemma ir_ret__irset_put : forall x v, IS.ir_ret (IS.irset_put x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_put : s5ir_put.
Lemma ir_next__irset_left : forall x v, IS.ir_next (IS.irset_left x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_left : s5ir_left.
Lemma ir_have__irset_left : forall x v, IS.ir_have (IS.irset_left x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_left : s5ir_left.
Lemma ir_put__irset_left : forall x v, IS.ir_put (IS.irset_left x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_left : s5ir_left.
Lemma ir_left__irset_left : forall x v, IS.ir_left (IS.irset_left x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_left : s5ir_left.
Lemma ir_hold__irset_left : forall x v, IS.ir_hold (IS.irset_left x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_left : s5ir_left.
Lemma ir_bits__irset_left : forall x v, IS.ir_bits (IS.irset_left x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_left : s5ir_left.
Lemma ir_in__irset_left : forall x v, IS.ir_in (IS.irset_left x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_left : s5ir_left.
Lemma ir_out__irset_left : forall x v, IS.ir_out (IS.irset_left x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_left : s5ir_left.
Lemma ir_ret__irset_left : forall x v, IS.ir_ret (IS.irset_left x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_left : s5ir_left.
Lemma ir_next__irset_hold : forall x v, IS.ir_next (IS.irset_hold x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_hold : s5ir_hold.
Lemma ir_have__irset_hold : forall x v, IS.ir_have (IS.irset_hold x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_hold : s5ir_hold.
Lemma ir_put__irset_hold : forall x v, IS.ir_put (IS.irset_hold x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_hold : s5ir_hold.
Lemma ir_left__irset_hold : forall x v, IS.ir_left (IS.irset_hold x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_hold : s5ir_hold.
Lemma ir_hold__irset_hold : forall x v, IS.ir_hold (IS.irset_hold x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_hold : s5ir_hold.
Lemma ir_bits__irset_hold : forall x v, IS.ir_bits (IS.irset_hold x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_hold : s5ir_hold.
Lemma ir_in__irset_hold : forall x v, IS.ir_in (IS.irset_hold x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_hold : s5ir_hold.
Lemma ir_out__irset_hold : forall x v, IS.ir_out (IS.irset_hold x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_hold : s5ir_hold.
Lemma ir_ret__irset_hold : forall x v, IS.ir_ret (IS.irset_hold x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_hold : s5ir_hold.
Lemma ir_next__irset_bits : forall x v, IS.ir_next (IS.irset_bits x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_bits : s5ir_bits.
Lemma ir_have__irset_bits : forall x v, IS.ir_have (IS.irset_bits x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_bits : s5ir_bits.
Lemma ir_put__irset_bits : forall x v, IS.ir_put (IS.irset_bits x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_bits : s5ir_bits.
Lemma ir_left__irset_bits : forall x v, IS.ir_left (IS.irset_bits x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_bits : s5ir_bits.
Lemma ir_hold__irset_bits : forall x v, IS.ir_hold (IS.irset_bits x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_bits : s5ir_bits.
Lemma ir_bits__irset_bits : forall x v, IS.ir_bits (IS.irset_bits x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_bits : s5ir_bits.
Lemma ir_in__irset_bits : forall x v, IS.ir_in (IS.irset_bits x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_bits : s5ir_bits.
Lemma ir_out__irset_bits : forall x v, IS.ir_out (IS.irset_bits x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_bits : s5ir_bits.
Lemma ir_ret__irset_bits : forall x v, IS.ir_ret (IS.irset_bits x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_bits : s5ir_bits.
Lemma ir_next__irset_in : forall x v, IS.ir_next (IS.irset_in x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_in : s5ir_in.
Lemma ir_have__irset_in : forall x v, IS.ir_have (IS.irset_in x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_in : s5ir_in.
Lemma ir_put__irset_in : forall x v, IS.ir_put (IS.irset_in x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_in : s5ir_in.
Lemma ir_left__irset_in : forall x v, IS.ir_left (IS.irset_in x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_in : s5ir_in.
Lemma ir_hold__irset_in : forall x v, IS.ir_hold (IS.irset_in x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_in : s5ir_in.
Lemma ir_bits__irset_in : forall x v, IS.ir_bits (IS.irset_in x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_in : s5ir_in.
Lemma ir_in__irset_in : forall x v, IS.ir_in (IS.irset_in x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_in : s5ir_in.
Lemma ir_out__irset_in : forall x v, IS.ir_out (IS.irset_in x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_in : s5ir_in.
Lemma ir_ret__irset_in : forall x v, IS.ir_ret (IS.irset_in x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_in : s5ir_in.
Lemma ir_next__irset_out : forall x v, IS.ir_next (IS.irset_out x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_out : s5ir_out.
Lemma ir_have__irset_out : forall x v, IS.ir_have (IS.irset_out x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_out : s5ir_out.
Lemma ir_put__irset_out : forall x v, IS.ir_put (IS.irset_out x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_out : s5ir_out.
Lemma ir_left__irset_out : forall x v, IS.ir_left (IS.irset_out x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_out : s5ir_out.
Lemma ir_hold__irset_out : forall x v, IS.ir_hold (IS.irset_out x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_out : s5ir_out.
Lemma ir_bits__irset_out : forall x v, IS.ir_bits (IS.irset_out x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_out : s5ir_out.
Lemma ir_in__irset_out : forall x v, IS.ir_in (IS.irset_out x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_out : s5ir_out.
Lemma ir_out__irset_out : forall x v, IS.ir_out (IS.irset_out x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_out : s5ir_out.
Lemma ir_ret__irset_out : forall x v, IS.ir_ret (IS.irset_out x v) = IS.ir_ret x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_out : s5ir_out.
Lemma ir_next__irset_ret : forall x v, IS.ir_next (IS.irset_ret x v) = IS.ir_next x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_next__irset_ret : s5ir_ret.
Lemma ir_have__irset_ret : forall x v, IS.ir_have (IS.irset_ret x v) = IS.ir_have x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_have__irset_ret : s5ir_ret.
Lemma ir_put__irset_ret : forall x v, IS.ir_put (IS.irset_ret x v) = IS.ir_put x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_put__irset_ret : s5ir_ret.
Lemma ir_left__irset_ret : forall x v, IS.ir_left (IS.irset_ret x v) = IS.ir_left x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_left__irset_ret : s5ir_ret.
Lemma ir_hold__irset_ret : forall x v, IS.ir_hold (IS.irset_ret x v) = IS.ir_hold x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_hold__irset_ret : s5ir_ret.
Lemma ir_bits__irset_ret : forall x v, IS.ir_bits (IS.irset_ret x v) = IS.ir_bits x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_bits__irset_ret : s5ir_ret.
Lemma ir_in__irset_ret : forall x v, IS.ir_in (IS.irset_ret x v) = IS.ir_in x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_in__irset_ret : s5ir_ret.
Lemma ir_out__irset_ret : forall x v, IS.ir_out (IS.irset_ret x v) = IS.ir_out x. Proof. reflexivity. Qed.
Global Hint Rewrite ir_out__irset_ret : s5ir_ret.
Lemma ir_ret__irset_ret : forall x v, IS.ir_ret (IS.irset_ret x v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite ir_ret__irset_ret : s5ir_ret.
Lemma w_s__wset_s : forall w v, IS.w_s (IS.wset_s w v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite w_s__wset_s : s5w.
Lemma w_c__wset_s : forall w v, IS.w_c (IS.wset_s w v) = IS.w_c w. Proof. reflexivity. Qed.
Global Hint Rewrite w_c__wset_s : s5w.
Lemma w_r__wset_s : forall w v, IS.w_r (IS.wset_s w v) = IS.w_r w. Proof. reflexivity. Qed.
Global Hint Rewrite w_r__wset_s : s5w.
Lemma w_s__wset_c : forall w v, IS.w_s (IS.wset_c w v) = IS.w_s w. Proof. reflexivity. Qed.
Global Hint Rewrite w_s__wset_c : s5w.
Lemma w_c__wset_c : forall w v, IS.w_c (IS.wset_c w v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite w_c__wset_c : s5w.
Lemma w_r__wset_c : forall w v, IS.w_r (IS.wset_c w v) = IS.w_r w. Proof. reflexivity. Qed.
Global Hint Rewrite w_r__wset_c : s5w.
Lemma w_s__wset_r : forall w v, IS.w_s (IS.wset_r w v) = IS.w_s w. Proof. reflexivity. Qed.
Global Hint Rewrite w_s__wset_r : s5w.
Lemma w_c__wset_r : forall w v, IS.w_c (IS.wset_r w v) = IS.w_c w. Proof. reflexivity. Qed.
Global Hint Rewrite w_c__wset_r : s5w.
Lemma w_r__wset_r : forall w v, IS.w_r (IS.wset_r w v) = v. Proof. reflexivity. Qed.
Global Hint Rewrite w_r__wset_r : s5w.
