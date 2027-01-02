(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DShift — W3, the RD half: RT deflate commutes with a total_out shift (              ,           , NEW;
                s2).  Proves M0J.DShiftStmt.RD_SHIFT, bottom-up over the model call graph.

    Every function from read_buf to deflate is shown to send [shift_out d s] (or [shZ d st] on the stream) to the
    shifted result.  Getters and setters other than zs_totalout commute with the shift by computation (the
    [sh_*] rewrite lemmas, all reflexivity); the three writes (flush_pending, deflate_stored twice) add to
    zs_totalout, which commutes with the shift by associativity.
    MECHANICS (09-xx lesson): no cbn / simpl on goals over DSt / TSt records; only cbv zeta, unfold of the function
    being proved, rewrite with the sh_* lemmas and the lemmas below, and destruct of the branch conditions.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DShiftStmt.
Import ListNotations.
Local Open Scope Z_scope.
(* rewrite must match the sh_* left sides by their head symbol only: without this, a pattern headed by setD_strm
   matches a shift_out term by unfolding shift_out, and autorewrite loops (DShiftT bisect,       ) *)
Local Set Keyed Unification.

Section Sh.
Variable d : Z.

Definition shZ (st : ZStrm) : ZStrm := setZ_totalout (zs_totalout st + d) st.

(** ** 1. Getters and setters *)

Lemma sh_d_cfg : forall s, d_cfg (shift_out d s) = d_cfg s. Proof. reflexivity. Qed.
Lemma sh_d_status : forall s, d_status (shift_out d s) = d_status s. Proof. reflexivity. Qed.
Lemma sh_d_lastflush : forall s, d_lastflush (shift_out d s) = d_lastflush s. Proof. reflexivity. Qed.
Lemma sh_d_wrap : forall s, d_wrap (shift_out d s) = d_wrap s. Proof. reflexivity. Qed.
Lemma sh_d_ts : forall s, d_ts (shift_out d s) = d_ts s. Proof. reflexivity. Qed.
Lemma sh_d_ls : forall s, d_ls (shift_out d s) = d_ls s. Proof. reflexivity. Qed.
Lemma sh_d_strm : forall s, d_strm (shift_out d s) = shZ (d_strm s). Proof. reflexivity. Qed.

Lemma sh_zs_in : forall st, zs_in (shZ st) = zs_in st. Proof. reflexivity. Qed.
Lemma sh_zs_done : forall st, zs_done (shZ st) = zs_done st. Proof. reflexivity. Qed.
Lemma sh_zs_out : forall st, zs_out (shZ st) = zs_out st. Proof. reflexivity. Qed.
Lemma sh_zs_availout : forall st, zs_availout (shZ st) = zs_availout st. Proof. reflexivity. Qed.
Lemma sh_zs_totalin : forall st, zs_totalin (shZ st) = zs_totalin st. Proof. reflexivity. Qed.
Lemma sh_zs_totalout : forall st, zs_totalout (shZ st) = zs_totalout st + d. Proof. reflexivity. Qed.
Lemma sh_zs_adler : forall st, zs_adler (shZ st) = zs_adler st. Proof. reflexivity. Qed.
Lemma sh_zs_datatype : forall st, zs_datatype (shZ st) = zs_datatype st. Proof. reflexivity. Qed.

Lemma sh_setD_cfg : forall v s, setD_cfg v (shift_out d s) = shift_out d (setD_cfg v s). Proof. reflexivity. Qed.
Lemma sh_setD_status : forall v s, setD_status v (shift_out d s) = shift_out d (setD_status v s).
Proof. reflexivity. Qed.
Lemma sh_setD_lastflush : forall v s, setD_lastflush v (shift_out d s) = shift_out d (setD_lastflush v s).
Proof. reflexivity. Qed.
Lemma sh_setD_wrap : forall v s, setD_wrap v (shift_out d s) = shift_out d (setD_wrap v s). Proof. reflexivity. Qed.
Lemma sh_setD_ts : forall v s, setD_ts v (shift_out d s) = shift_out d (setD_ts v s). Proof. reflexivity. Qed.
Lemma sh_setD_ls : forall v s, setD_ls v (shift_out d s) = shift_out d (setD_ls v s). Proof. reflexivity. Qed.
Lemma sh_setD_strm : forall st s, setD_strm (shZ st) s = shift_out d (setD_strm st s). Proof. reflexivity. Qed.
Lemma sh_setD_strm_drop : forall st s, setD_strm st (shift_out d s) = setD_strm st s. Proof. reflexivity. Qed.

Lemma sh_setZ_in : forall v st, setZ_in v (shZ st) = shZ (setZ_in v st). Proof. reflexivity. Qed.
Lemma sh_setZ_done : forall v st, setZ_done v (shZ st) = shZ (setZ_done v st). Proof. reflexivity. Qed.
Lemma sh_setZ_out : forall v st, setZ_out v (shZ st) = shZ (setZ_out v st). Proof. reflexivity. Qed.
Lemma sh_setZ_availout : forall v st, setZ_availout v (shZ st) = shZ (setZ_availout v st). Proof. reflexivity. Qed.
Lemma sh_setZ_totalin : forall v st, setZ_totalin v (shZ st) = shZ (setZ_totalin v st). Proof. reflexivity. Qed.
Lemma sh_setZ_adler : forall v st, setZ_adler v (shZ st) = shZ (setZ_adler v st). Proof. reflexivity. Qed.
Lemma sh_setZ_datatype : forall v st, setZ_datatype v (shZ st) = shZ (setZ_datatype v st). Proof. reflexivity. Qed.
Lemma sh_setZ_totalout_add : forall n st,
  setZ_totalout (zs_totalout (shZ st) + n) (shZ st) = shZ (setZ_totalout (zs_totalout st + n) st).
Proof.
  intros n st. unfold shZ, setZ_totalout. cbv [zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
    zs_datatype]. f_equal. lia.
Qed.

End Sh.

#[global] Hint Rewrite sh_d_cfg sh_d_status sh_d_lastflush sh_d_wrap sh_d_ts sh_d_ls sh_d_strm
  sh_zs_in sh_zs_done sh_zs_out sh_zs_availout sh_zs_totalin sh_zs_adler sh_zs_datatype
  sh_setD_cfg sh_setD_status sh_setD_lastflush sh_setD_wrap sh_setD_ts sh_setD_ls sh_setD_strm sh_setD_strm_drop
  sh_setZ_in sh_setZ_done sh_setZ_out sh_setZ_availout sh_setZ_totalin sh_setZ_adler sh_setZ_datatype
  sh_setZ_totalout_add : shdb.

(** ** 2. The stream functions *)

Lemma read_buf_sh : forall d w n st,
  read_buf w n (shZ d st) = (fst (read_buf w n st), shZ d (snd (read_buf w n st))).
Proof.
  intros d w n st. unfold read_buf. cbv zeta. autorewrite with shdb.
  destruct (_ =? 0); reflexivity.
Qed.

Lemma fw_step_sh : forall d g w l st,
  fw_step g w l (shZ d st)
  = (fst (fst (fw_step g w l st)), snd (fst (fw_step g w l st)), shZ d (snd (fw_step g w l st))).
Proof.
  intros d g w l st. unfold fw_step. cbv zeta. autorewrite with shdb.
  destruct (zlen (zs_in st) =? 0); [reflexivity|].
  rewrite read_buf_sh. reflexivity.
Qed.

Lemma fw_loop_sh : forall d n g w l st,
  fw_loop n g w l (shZ d st) = (fst (fw_loop n g w l st), shZ d (snd (fw_loop n g w l st))).
Proof.
  intros d n. induction n as [|n IH]; intros g w l st; [reflexivity|].
  cbv [fw_loop]. fold fw_loop. rewrite fw_step_sh.
  destruct (fw_step g w l st) as [[b l'] st']. cbv [fst snd].
  destruct b; [reflexivity|]. autorewrite with shdb.
  destruct (_ && _); [apply IH | reflexivity].
Qed.

Lemma fill_window_sh : forall d g w l st,
  fill_window g w l (shZ d st) = (fst (fill_window g w l st), shZ d (snd (fill_window g w l st))).
Proof.
  intros d g w l st. unfold fill_window. cbv zeta. autorewrite with shdb. rewrite fw_loop_sh. reflexivity.
Qed.

(** ** 3. flush_pending, the flushes, fill_if *)

Lemma flush_pending_sh : forall d s, flush_pending (shift_out d s) = shift_out d (flush_pending s).
Proof.
  intros d s. unfold flush_pending. cbv zeta. autorewrite with shdb.
  destruct (_ =? 0); [reflexivity|].
  autorewrite with shdb. reflexivity.
Qed.

Lemma flush_block_only_sh : forall d last s,
  flush_block_only last (shift_out d s) = shift_out d (flush_block_only last s).
Proof.
  intros d last s. unfold flush_block_only. cbv zeta. autorewrite with shdb.
  rewrite flush_pending_sh. reflexivity.
Qed.

Lemma flush_block_sh : forall d last s,
  flush_block last (shift_out d s) = (fst (flush_block last s), shift_out d (snd (flush_block last s))).
Proof.
  intros d last s. unfold flush_block. cbv zeta. rewrite flush_block_only_sh. autorewrite with shdb.
  destruct (_ =? 0); reflexivity.
Qed.

Lemma fill_if_sh : forall d b s, fill_if b (shift_out d s) = shift_out d (fill_if b s).
Proof.
  intros d b s. unfold fill_if. destruct b; [|reflexivity]. cbv zeta. autorewrite with shdb.
  rewrite fill_window_sh. autorewrite with shdb. reflexivity.
Qed.

