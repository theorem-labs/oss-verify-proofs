(** * W5R.P.Z_slow_modelG — P/Z_slow_model's size-pinned facts at every deflateInit2 geometry (mmap-port,           ;
      geometry pin, kit gap for the deflate_slow family; beside P/Z_slow_model, which is unchanged)

    [flush_ok_fboG]: [flush_ok_fbo] with the pending buffer at [LB * 4] bytes; [fbo_buf_okG]: the block's window
    slice ends inside the [2 * WS]-byte window ([fb_buf_okG]); [ILIG] / [ILI_stepG]: [ILI] with the masks at
    [HS - 1] / [WS - 1] and the window / head ranges at [2 * WS] / [HS].  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.DeflateOverlay asan_agrees.Z.FlushBlockModel asan_agrees.Z.FillWinModel
  asan_agrees.Z.SendModel asan_agrees.Z.RefFlushBlk13 asan_agrees.Z.RefDeflFast1 asan_agrees.Z.RefDeflFastM asan_agrees.Z.RefDeflFast6 asan_agrees.Z.RefDeflSlow2 asan_agrees.Z.RefDeflSlow3 asan_agrees.Z.RefDeflSlow6 plain_halts.Z.ZCorollaries asan_agrees.Z.SymEx2Expr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_trees_ifaceG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma flush_ok_fboG : forall X last LB, flush_ok X last -> ds_lit_bufsize X = LB ->
  fb_safe X (fb_buf X) (fb_len X) last /\ SendModel.BINV (LB * 4) X /\ 0 <= ds_strstart X - ds_block_start X < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start X /\ 0 <= ds_strstart X <= 2 * ds_w_size X /\ 0 <= ds_lookahead X <= 2 * ds_w_size X
  /\ (forall j, 0 <= j < 2 * ds_w_size X -> 0 <= arr_get (ds_window X) j < 256)
  /\ SendModel.BINV (LB * 4) (fbo2 X last) /\ ds_pending (fbo3 X last) <= LB * 4
  /\ 0 <= ds_pending (fbo3 X last) < 2 ^ 31 /\ 0 <= ds_pending_out (fbo3 X last)
  /\ ds_pending_out (fbo3 X last) + fp_len (fbo3 X last) <= LB * 4
  /\ 0 <= cs_total_out (ds_strm (fbo3 X last)) < 2 ^ 64.
Proof. intros X last LB F E. unfold flush_ok in F. rewrite E in F. exact F. Qed.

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
