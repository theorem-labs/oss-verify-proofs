(** * ZL2.D4d14Twin —        D4d, the 1.4 arm: a CANDIDATE 1.4 twin of RT's deflate, and D4d14's [TW] for it.

    OWNER: g-residue (          ;           s1, D4d's 1.4 arm). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    zlib 1.4's deflate.c differs from 1.3.1's, on deflate()'s path, in FLUSH_BLOCK alone (1.4 l.1671-1677;               's
    Z model            , DeflateBlk.flush_block and DeflBlk14): with no room left after a LAST block, 1.4 answers
    finish_started only if output is still pending or a wrapper follows (wrap != 0), and otherwise falls through, so
    the caller answers finish_done.  RT's four LZ paths (slow, fast, rle, huff) share that last block in [ds_tail];
    stored does not use FLUSH_BLOCK.  So the twin is RT's text with [flush_block14] for [flush_block] at the last block
    of [ds_tail], and [dispatch14] / [deflate14c] over it.  deflate()'s own text is unchanged in 1.4, so
    [deflate_p] is RT's [deflate] with the dispatcher as a parameter ([deflate_p_rt]: at RT's dispatcher it IS RT's).

    - [tw14c]: D4d14's [TW] holds for [deflate14c]; so every theorem of D4d14 holds at [deflate14c] ([*_c] below).
    If the 1.4 harness instance uses a different twin text, D4d14 needs only that twin's [TW]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import D4d14.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The twin's text *)

(** FLUSH_BLOCK, zlib 1.4 *)
Definition flush_block14 (last : Z) (s : DSt) : option BlockState * DSt :=
  let s' := flush_block_only last s in
  if Z.eqb (zs_availout (d_strm s')) 0 then
    if Z.eqb last 0 then (Some NeedMore, s')
    else if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s')))) 0) || negb (Z.eqb (d_wrap s') 0)
    then (Some FinishStarted, s')
    else (None, s')
  else (None, s').

(** RT's [ds_tail] with [flush_block14] at the last block ([flush_block14 0] is [flush_block 0]) *)
Definition ds_tail14 (flush : Z) (emit_pending_lit : bool) (set_insert : bool)
                     (s : DSt) : BlockState * DSt :=
  let g := d_cfg s in
  let s1 :=
    if emit_pending_lit && negb (Z.eqb (ls_matchavail (d_ls s)) 0) then
      let tt := tr_tally_lit (ls_window (d_ls s) (ls_strstart (d_ls s) - 1))
                             (dg_sym_end g) (d_ts s) in
      setD_ls (setL_matchavail 0 (d_ls s)) (setD_ts (snd tt) s)
    else s in
  let l  := d_ls s1 in
  let s2 := setD_ls (setL_insert (if set_insert
                                  then (if Z.ltb (ls_strstart l) (MIN_MATCH - 1)
                                        then ls_strstart l else MIN_MATCH - 1)
                                  else 0) l) s1 in
  if Z.eqb flush Z_FINISH then
    match flush_block14 1 s2 with
    | (Some bs, s3) => (bs, s3)
    | (None, s3) => (FinishDone, s3)
    end
  else if negb (Z.eqb (ts_symnext (d_ts s2)) 0) then
    match flush_block 0 s2 with
    | (Some bs, s3) => (bs, s3)
    | (None, s3) => (BlockDone, s3)
    end
  else (BlockDone, s2).

Definition deflate_slow14 (flush : Z) (s : DSt) : BlockState * DSt :=
  match ds_loop (ds_fuel s) flush s with
  | (Some bs, s') => (bs, s')
  | (None, s') => ds_tail14 flush true true s'
  end.

Definition deflate_fast14 (flush : Z) (s : DSt) : BlockState * DSt :=
  match df_loop (ds_fuel s) flush s with
  | (Some bs, s') => (bs, s')
  | (None, s') => ds_tail14 flush false true s'
  end.

Definition deflate_rle14 (flush : Z) (s : DSt) : BlockState * DSt :=
  match dr_loop (ds_fuel s) flush s with
  | (Some bs, s') => (bs, s')
  | (None, s') => ds_tail14 flush false false s'
  end.

Definition deflate_huff14 (flush : Z) (s : DSt) : BlockState * DSt :=
  match dh_loop (ds_fuel s) flush s with
  | (Some bs, s') => (bs, s')
  | (None, s') => ds_tail14 flush false false s'
  end.

Definition dispatch14 (flush : Z) (s : DSt) : BlockState * DSt :=
  let g := d_cfg s in
  if Z.eqb (dg_level g) 0 then deflate_stored flush s
  else if Z.eqb (dg_strategy g) Z_HUFFMAN_ONLY then deflate_huff14 flush s
  else if Z.eqb (dg_strategy g) Z_RLE then deflate_rle14 flush s
  else match cfg_func (dg_level g) with
       | DfStored => deflate_stored flush s
       | DfFast   => deflate_fast14 flush s
       | DfSlow   => deflate_slow14 flush s
       end.

(** RT's [deflate_run] / [deflate_body] / [deflate], the dispatcher a parameter *)
Section P.
Variable disp : Z -> DSt -> BlockState * DSt.

Definition deflate_run_p (flush : Z) (s : DSt) : DfOut :=
  let s1 :=
    if (negb (Z.eqb (zlen (zs_in (d_strm s))) 0))
       || (negb (Z.eqb (ls_lookahead (d_ls s)) 0))
       || (negb (Z.eqb flush Z_NO_FLUSH) && negb (Z.eqb (d_status s) FINISH_STATE))
    then Some (disp flush s) else None in
  match s1 with
  | Some (bs, sa) =>
      let sb := match bs with
                | FinishStarted | FinishDone => setD_status FINISH_STATE sa
                | _ => sa
                end in
      match bs with
      | NeedMore | FinishStarted =>
          DfRet Z_OK (if Z.eqb (zs_availout (d_strm sb)) 0
                      then setD_lastflush (-1) sb else sb)
      | BlockDone =>
          let sc :=
            if Z.eqb flush Z_PARTIAL_FLUSH then setD_ts (tr_align (d_ts sb)) sb
            else if negb (Z.eqb flush Z_BLOCK) then
              let sd := setD_ts (tr_stored_block [] 0 0 (d_ts sb)) sb in
              if Z.eqb flush Z_FULL_FLUSH then
                let le := clear_hash (d_cfg sd) (d_ls sd) in
                setD_ls (if Z.eqb (ls_lookahead le) 0
                         then setL_insert 0 (setL_blockstart 0 (setL_strstart 0 le))
                         else le) sd
              else sd
            else sb in
          let se := flush_pending sc in
          if Z.eqb (zs_availout (d_strm se)) 0
          then DfRet Z_OK (setD_lastflush (-1) se)
          else if negb (Z.eqb flush Z_FINISH) then DfRet Z_OK se
          else if Z.leb (d_wrap se) 0 then DfRet Z_STREAM_END se
          else deflate_trailer se
      | FinishDone =>
          if negb (Z.eqb flush Z_FINISH) then DfRet Z_OK sb
          else if Z.leb (d_wrap sb) 0 then DfRet Z_STREAM_END sb
          else deflate_trailer sb
      end
  | None =>
      if negb (Z.eqb flush Z_FINISH) then DfRet Z_OK s
      else if Z.leb (d_wrap s) 0 then DfRet Z_STREAM_END s
      else deflate_trailer s
  end.

Definition deflate_body_p (flush : Z) (s : DSt) : DfOut :=
  if (Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s))) 0)
  then DfRet Z_BUF_ERROR s
  else
    let s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0)
              then setD_status BUSY_STATE s else s in
    if Z.eqb (d_status s0) INIT_STATE then
      let s1 := zlib_header s0 in
      let s2 := flush_pending s1 in
      if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s2)))) 0)
      then DfRet Z_OK (setD_lastflush (-1) s2)
      else deflate_run_p flush s2
    else if Z.eqb (d_status s0) GZIP_STATE then
      let s1 := gzip_header s0 in
      let s2 := flush_pending s1 in
      if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s2)))) 0)
      then DfRet Z_OK (setD_lastflush (-1) s2)
      else deflate_run_p flush s2
    else deflate_run_p flush s0.

Definition deflate_p (flush : Z) (s : DSt) : DfOut :=
  if (Z.ltb Z_BLOCK flush) || (Z.ltb flush 0) then DfRet Z_STREAM_ERROR s
  else if (Z.eqb (d_status s) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)
  then DfRet Z_STREAM_ERROR s
  else if Z.eqb (zs_availout (d_strm s)) 0 then DfRet Z_BUF_ERROR s
  else
    let old_flush := d_lastflush s in
    let s0 := setD_lastflush flush s in
    if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0) then
      let s1 := flush_pending s0 in
      if Z.eqb (zs_availout (d_strm s1)) 0 then DfRet Z_OK (setD_lastflush (-1) s1)
      else deflate_body_p flush s1
    else if (Z.eqb (zlen (zs_in (d_strm s0))) 0)
            && (Z.leb (RANK flush) (RANK old_flush))
            && negb (Z.eqb flush Z_FINISH)
    then DfRet Z_BUF_ERROR s0
    else deflate_body_p flush s0.

End P.

(** at RT's dispatcher, [deflate_p] is RT's [deflate] *)
Lemma deflate_p_rt : forall f s, deflate_p dispatch f s = deflate f s.
Proof.
  (* unfolded first: the two texts are then the same term (a bare reflexivity sends the unifier into the bodies) *)
  intros f s. unfold deflate_p, deflate, deflate_body_p, deflate_body, deflate_run_p, deflate_run.
  reflexivity.
Qed.

(** the candidate twin *)
Definition deflate14c : Z -> DSt -> DfOut := deflate_p dispatch14.

(** ** 2. The twin answers what RT answers, but for the one arm *)

(** the arm against               's Z model (Z/DeflBlk14): with a wrapper the two rules agree
    ([flush_block_14_131]); a raw last block with no room and nothing pending falls through ([flush_block_14_raw_fit]) *)
Lemma flush_block14_131 : forall last s, d_wrap (flush_block_only last s) <> 0 ->
  flush_block14 last s = flush_block last s.
Proof.
  intros last s Hw. unfold flush_block14, flush_block. cbv zeta.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); cbv beta iota; [|reflexivity].
  destruct (Z.eqb last 0); cbv beta iota; [reflexivity|].
  destruct (Z.eqb (d_wrap (flush_block_only last s)) 0) eqn:Ew; [apply Z.eqb_eq in Ew; contradiction|].
  change (negb false) with true. rewrite orb_true_r. reflexivity.
Qed.

Lemma flush_block14_raw_fit : forall last s, let s' := flush_block_only last s in
  Z.eqb (zs_availout (d_strm s')) 0 = true -> last <> 0 -> bw_out (ts_bw (d_ts s')) = [] -> d_wrap s' = 0 ->
  flush_block14 last s = (None, s').
Proof.
  intros last s s' Ha Hl Hp Hw. unfold flush_block14. cbv zeta. fold s'.
  rewrite Ha, (proj2 (Z.eqb_neq last 0) Hl), Hp, Hw. reflexivity.
Qed.

(** and at RT's own rule the arm is the only difference: a last block, no room, nothing pending, wrap 0 *)
Lemma flush_block14_same : forall last s, let s' := flush_block_only last s in
  ~ (Z.eqb (zs_availout (d_strm s')) 0 = true /\ last <> 0 /\ bw_out (ts_bw (d_ts s')) = [] /\ d_wrap s' = 0) ->
  flush_block14 last s = flush_block last s.
Proof.
  intros last s s' N. unfold flush_block14, flush_block. cbv zeta. fold s'.
  destruct (Z.eqb (zs_availout (d_strm s')) 0) eqn:Ea; cbv beta iota; [|reflexivity].
  destruct (Z.eqb last 0) eqn:El; cbv beta iota; [reflexivity|].
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s')))) 0) || negb (Z.eqb (d_wrap s') 0)) eqn:Ep;
    cbv beta iota; [reflexivity|].
  exfalso. apply N. apply orb_false_iff in Ep. destruct Ep as (E1 & E2).
  apply negb_false_iff in E1. apply negb_false_iff in E2. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
  split; [reflexivity|]. split; [apply Z.eqb_neq; exact El|]. split; [|exact E2].
  unfold zlen in E1. destruct (bw_out (ts_bw (d_ts s'))) as [|b l]; [reflexivity | cbn [length] in E1; lia].
Qed.

Lemma ds_tail14_tw : forall f e i s, ds_tail14 f e i s = ds_tail f e i s
  \/ (f = Z_FINISH /\ exists s', ds_tail f e i s = (FinishStarted, s') /\ ds_tail14 f e i s = (FinishDone, s')
      /\ bw_out (ts_bw (d_ts s')) = [] /\ d_wrap s' = 0).
Proof.
  (* every case split drops its dead branches (cbv beta iota) before a reflexivity: a dead branch holding the twin's
     function on one side and RT's on the other sends the unifier into comparing the two bodies *)
  intros f e i s. unfold ds_tail14, ds_tail. cbv zeta.
  destruct (Z.eqb f Z_FINISH) eqn:Ef; cbv beta iota; [|left; reflexivity].
  unfold flush_block14, flush_block. cbv zeta.
  set (s3 := flush_block_only 1 _).
  destruct (Z.eqb (zs_availout (d_strm s3)) 0); cbv beta iota; [|left; reflexivity].
  change (Z.eqb 1 0) with false. cbv beta iota.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s3)))) 0) || negb (Z.eqb (d_wrap s3) 0)) eqn:Ep; cbv beta iota;
    [left; reflexivity|].
  right. split; [apply Z.eqb_eq; exact Ef|]. exists s3. split; [reflexivity|]. split; [reflexivity|].
  apply orb_false_iff in Ep. destruct Ep as (E1 & E2).
  apply negb_false_iff in E1. apply negb_false_iff in E2. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
  split; [|exact E2].
  unfold zlen in E1. destruct (bw_out (ts_bw (d_ts s3))) as [|b l]; [reflexivity | cbn [length] in E1; lia].
Qed.

Lemma dispatch14_tw : forall f s, dispatch14 f s = dispatch f s
  \/ (f = Z_FINISH /\ exists s', dispatch f s = (FinishStarted, s') /\ dispatch14 f s = (FinishDone, s')
      /\ bw_out (ts_bw (d_ts s')) = [] /\ d_wrap s' = 0).
Proof.
  intros f s. unfold dispatch14, dispatch. cbv zeta.
  destruct (Z.eqb (dg_level (d_cfg s)) 0); cbv beta iota; [left; reflexivity|].
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_HUFFMAN_ONLY); cbv beta iota.
  { unfold deflate_huff14, deflate_huff.
    destruct (dh_loop (ds_fuel s) f s) as [[bs|] s']; cbv beta iota; [left; reflexivity | apply ds_tail14_tw]. }
  destruct (Z.eqb (dg_strategy (d_cfg s)) Z_RLE); cbv beta iota.
  { unfold deflate_rle14, deflate_rle.
    destruct (dr_loop (ds_fuel s) f s) as [[bs|] s']; cbv beta iota; [left; reflexivity | apply ds_tail14_tw]. }
  destruct (cfg_func (dg_level (d_cfg s))); cbv beta iota; [left; reflexivity | |].
  - unfold deflate_fast14, deflate_fast.
    destruct (df_loop (ds_fuel s) f s) as [[bs|] s']; cbv beta iota; [left; reflexivity | apply ds_tail14_tw].
  - unfold deflate_slow14, deflate_slow.
    destruct (ds_loop (ds_fuel s) f s) as [[bs|] s']; cbv beta iota; [left; reflexivity | apply ds_tail14_tw].
Qed.

Definition RunArm (a b : DfOut) (f : Z) : Prop :=
  f = Z_FINISH /\ exists t1 lf, b = DfRet Z_OK t1 /\ a = DfRet Z_STREAM_END (setD_lastflush lf t1)
  /\ d_status t1 = FINISH_STATE /\ bw_out (ts_bw (d_ts t1)) = [] /\ d_wrap t1 <= 0.

Lemma run_tw : forall f s, deflate_run_p dispatch14 f s = deflate_run_p dispatch f s
  \/ RunArm (deflate_run_p dispatch14 f s) (deflate_run_p dispatch f s) f.
Proof.
  intros f s. unfold deflate_run_p. cbv zeta.
  match goal with |- context [if ?c then Some (dispatch14 f s) else None] => destruct c end; cbv beta iota;
    [|left; reflexivity].
  destruct (dispatch14_tw f s) as [E | (Ef & s' & E1 & E2 & Hb & Hw)].
  - rewrite E. left; reflexivity.
  - rewrite E1, E2. right. split; [exact Ef|]. subst f.
    cbv beta iota zeta.
    change (negb (Z_FINISH =? Z_FINISH)) with false. cbv beta iota.
    assert (Wb : Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 = true) by (apply Z.leb_le; cbn [d_wrap setD_status]; lia).
    rewrite Wb. cbv beta iota.
    exists (if Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE s'))) 0
            then setD_lastflush (-1) (setD_status FINISH_STATE s') else setD_status FINISH_STATE s'),
           (d_lastflush s').
    split; [reflexivity|].
    destruct (Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE s'))) 0).
    + split; [destruct s'; reflexivity|]. split; [reflexivity|]. split; [exact Hb | cbn [d_wrap setD_status setD_lastflush]; lia].
    + split; [destruct s'; reflexivity|]. split; [reflexivity|]. split; [exact Hb | cbn [d_wrap setD_status]; lia].
Qed.

Lemma body_tw : forall f s, deflate_body_p dispatch14 f s = deflate_body_p dispatch f s
  \/ RunArm (deflate_body_p dispatch14 f s) (deflate_body_p dispatch f s) f.
Proof.
  intros f s. unfold deflate_body_p. cbv zeta.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota).
  all: first [apply run_tw | left; reflexivity].
Qed.

Lemma deflate_p_tw : forall f s, deflate_p dispatch14 f s = deflate_p dispatch f s
  \/ RunArm (deflate_p dispatch14 f s) (deflate_p dispatch f s) f.
Proof.
  intros f s. unfold deflate_p. cbv zeta.
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota).
  all: first [apply body_tw | left; reflexivity].
Qed.

Theorem tw14c : TW deflate14c.
Proof.
  intros f t. unfold TwArm, deflate14c. rewrite <- (deflate_p_rt f t).
  exact (deflate_p_tw f t).
Qed.

(** off the arm, the twin's call is RT's *)
Lemma deflate14c_same : forall f t, ~ TwArm deflate14c f t -> deflate14c f t = deflate f t.
Proof. intros f t N. destruct (tw14c f t) as [E | A]; [exact E | contradiction]. Qed.

(** ** 3. D4d's 1.4 arm at the candidate twin *)

Definition twin_run_c := twin_run deflate14c tw14c.
Definition step_ends14_c := step_ends14 deflate14c tw14c.
Definition sf0_step_ends14_c := sf0_step_ends14 deflate14c tw14c.
Definition l0_step_ends14_c := l0_step_ends14 deflate14c tw14c.
Definition h_step_ends14_c := h_step_ends14 deflate14c tw14c.
Definition r_step_ends14_c := r_step_ends14 deflate14c tw14c.
