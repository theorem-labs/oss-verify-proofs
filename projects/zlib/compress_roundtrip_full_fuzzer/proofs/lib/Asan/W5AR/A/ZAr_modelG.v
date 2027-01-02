(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.A.ZAr_modelG — the deflate model's size-pinned facts at every geometry, for the ASan deflate twin
      (mmap-port,           ; a copy of                    's statements and proofs, which are image-free, with
                          's [fb_buf_okG] defined here, so the ASan twin loads no plain-image text)

    [fb_buf_okG] / [fb_buf_ok_G]; [flush_ok_fboG]; [fbo_avail_outG]; [fbo_buf_okG]; [ILIG] / [ILI_G] / [ILI_stepG].  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSlow2 ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.ZCorollaries
  ubsan_halts.Z.SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition fb_buf_okG (WS : Z) (buf : option Z) (len : Z) : Prop :=
  match buf with Some off => 0 <= off /\ off + len <= 2 * WS | None => True end.


Lemma flush_ok_fboG : forall X last LB, flush_ok X last -> ds_lit_bufsize X = LB ->
  fb_safe X (fb_buf X) (fb_len X) last /\ SendModel.BINV (4 * LB) X /\ 0 <= ds_strstart X - ds_block_start X < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start X /\ 0 <= ds_strstart X <= 2 * ds_w_size X /\ 0 <= ds_lookahead X <= 2 * ds_w_size X
  /\ (forall j, 0 <= j < 2 * ds_w_size X -> 0 <= arr_get (ds_window X) j < 256)
  /\ SendModel.BINV (4 * LB) (fbo2 X last) /\ ds_pending (fbo3 X last) <= 4 * LB
  /\ 0 <= ds_pending (fbo3 X last) < 2 ^ 31 /\ 0 <= ds_pending_out (fbo3 X last)
  /\ ds_pending_out (fbo3 X last) + fp_len (fbo3 X last) <= 4 * LB
  /\ 0 <= cs_total_out (ds_strm (fbo3 X last)) < 2 ^ 64.
Proof. intros X last LB F E. unfold flush_ok in F. rewrite E in F. replace (LB * 4) with (4 * LB) in F by lia. exact F. Qed.

Lemma fbo_avail_outG : forall X last, flush_ok X last -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  0 <= cs_avail_out (ds_strm (flush_block_only X last)) <= cs_avail_out (ds_strm X).
Proof.
  intros X last F RA. destruct (flush_ok_fboG X last (ds_lit_bufsize X) F eq_refl) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RP & _).
  destruct (tfb_keep X last) as (_ & _ & _ & EAO). pose proof (fbo3_strm X last) as ES.
  rewrite fbo_eq.
  assert (EL : fp_len (fbo3 X last) = if cs_avail_out (ds_strm X) <? ds_pending (fbo3 X last) then cs_avail_out (ds_strm X) else ds_pending (fbo3 X last)).
  { unfold fp_len. rewrite ES, EAO, wrap32_id by lia. reflexivity. }
  destruct (fp_len (fbo3 X last) =? 0) eqn:E0; [rewrite ES, EAO; lia|].
  unfold fp_tail. cbv zeta.
  assert (EA : forall c l v w, cs_avail_out (cset_total_out (cset_avail_out (cs_emit c l) v) w) = v) by (intros [] l v w; reflexivity).
  destruct (_ - _ =? 0); dsred; rewrite ?EA, ?ES, ?EAO, ?EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending (fbo3 X last))); lia.
Qed.

Lemma fbo_buf_okG : forall X last WS, flush_ok X last -> ds_w_size X = WS -> WS <= 32768 ->
  fb_buf_okG WS (fb_buf X) (fb_len X) /\ fb_len X = ds_strstart X - ds_block_start X
  /\ (0 <= ds_block_start X -> fb_buf X = Some (ds_block_start X)) /\ (ds_block_start X < 0 -> fb_buf X = None).
Proof.
  intros X last WS F Hw HW. unfold flush_ok in F. cbv zeta in F. destruct F as (_ & _ & Hd & _ & Hs & _).
  destruct (fb_buf_ok_core X Hd Hs ltac:(lia)) as (_ & EL & ES & EN).
  split; [| exact (conj EL (conj ES EN))].
  unfold fb_buf_okG. destruct (Z_le_gt_dec 0 (ds_block_start X)) as [P|N].
  - rewrite (ES P). lia.
  - rewrite (EN ltac:(lia)). exact I.
Qed.

Definition ILIG (WS HS : Z) (X : deflate_state) : Prop :=
  0 <= ds_strstart X /\ 0 <= ds_ins_h X < 2^31 /\ ds_hash_mask X = HS - 1 /\ ds_w_mask X = WS - 1 /\ 0 <= ds_hash_shift X < 32
  /\ (forall j, 0 <= j < 2 * WS -> 0 <= arr_get (ds_window X) j < 256)
  /\ (forall j, 0 <= j < HS -> 0 <= arr_get (ds_head X) j < 65536)
  /\ 1 <= HS <= 65536.

Lemma ILI_G : forall X, ILI X -> ILIG 32768 32768 X.
Proof.
  intros X (H1 & H2 & H3 & H4 & H5 & H6 & H7). unfold ILIG.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj _ (conj _ _)))))));
    [intros j Hj; apply H6; lia| intros j Hj; apply H7; lia| lia].
Qed.

Lemma ILI_stepG : forall WS HS X mi, ILIG WS HS X ->
  ILIG WS HS (insl_st X mi) /\ ds_strstart (insl_st X mi) = ds_strstart X + 1 /\ ds_prev_length (insl_st X mi) = ds_prev_length X - 1.
Proof.
  intros WS HS X mi (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & HH).
  unfold ILIG, insl_st, RefDeflSlow2.ins_str. destruct (ds_strstart X + 1 <=? mi); dsred.
  - pose proof (update_hash_range (set_strstart X (ds_strstart X + 1)) (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 1 + 2)) ltac:(dsred; lia)) as Hh.
    dsred in Hh. rewrite Hhm in Hh.
    set (h := update_hash _ _ _) in *.
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
    intros j Hj; rewrite arr_get_set; destruct (_ && _); [pose proof (wrap16_range (ds_strstart X + 1)); lia | apply Hhb; exact Hj].
  - repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
Qed.

(** deflate_stored's first min_block at the geometry, [wrap32 (MIN (pending_buf_size - 5) w_size)]: a copy of
    W5G/P/Zg_sto_kitG's image-free [mbG] / [mbG_old] / [mbG_range] (mmap-port           , the ASan stored family). *)
Definition mbG (WS LB : Z) : Z := wrap32 (MIN (LB * 4 - 5) WS).

Lemma mbG_old : mbG 32768 16384 = 32768. Proof. reflexivity. Qed.

Lemma mbG_range : forall WS LB, 512 <= WS <= 32768 -> 128 <= LB <= 32768 -> 507 <= mbG WS LB <= WS.
Proof.
  intros WS LB HW HL. unfold mbG, MIN. destruct (Z.ltb_spec WS (LB * 4 - 5));
    rewrite wrap32_mod, Z.mod_small by lia; lia.
Qed.

(** The two arms of deflate_stored's min_block branch (for texts that do not load Z/DeflateBlk's MIN). *)
Lemma mbG_cases : forall WS LB, 512 <= WS <= 32768 -> 128 <= LB <= 32768 ->
  (WS < LB * 4 - 5 /\ mbG WS LB = WS) \/ (LB * 4 - 5 <= WS /\ mbG WS LB = LB * 4 - 5).
Proof.
  intros WS LB HW HL. unfold mbG, MIN. destruct (Z.ltb_spec WS (LB * 4 - 5)) as [C|C];
    rewrite wrap32_mod, Z.mod_small by lia; [left | right]; split; lia.
Qed.
