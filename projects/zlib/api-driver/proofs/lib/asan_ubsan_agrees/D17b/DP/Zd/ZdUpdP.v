(*              (Part D,             the P twin by                  , for        's E7.5 P; the U original 10-27): moving srep_at across a call, for the calls that change the state.
   [srep_at_munch_off]: memory changed only away from the stream (the frame, a callee's stack): srep_at stays.
   [srep_at_upd]: the state struct / pending buffer / z_stream rewritten by the call: srep_at at the new state from the
   new memory's DS6u and z_stream facts, the arrays the call leaves alone, and the new state's model invariants.
   Plus the model facts of zmodel's tr_init the reset calls need. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrSmall6u.   (* its zst / tr_init lemmas are model-level *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a field's E1 cell as the walk's rw_cells (C8; ZdSmallU has C4) *)
Lemma cell_rw_C8 : forall (m : mem) a v S, MemRel.cell psegs m a 8 v -> wr_at psegs m S DS6p.ds6p_SIZE ->
  S <= a -> a + 8 <= S + DS6p.ds6p_SIZE -> 0 <= a ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v S C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m a v C); unfold DS6p.ds6p_SIZE in *; lia|].
  cbn [cells_size csize]. apply (wr_at_sub m S DS6p.ds6p_SIZE); unfold DS6p.ds6p_SIZE in *; first [exact W | lia].
Qed.

(** all the fields of a layout, across a change away from the struct *)
Lemma fields_munch : forall W (m m' : mem) A L vs size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true -> munch W m m' -> disjoint_from W A size ->
  0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs.
Proof.
  intros W m m' A L. induction L as [|[o w] L' IH]; intros vs size Hf HL MU D HA HAs.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' MU D HA HAs)].
    eapply cell_munch; [exact Hc | exact MU | lia | lia |]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
Qed.

(** srep_at across a change away from the z_stream, the struct and the four arrays *)
Lemma srep_at_munch_off : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_at m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply fields_munch; [exact SC | exact DS6p.ds6p_layout_within | exact MU | exact DS | lia | unfold DS6p.ds6p_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

(** srep_at at a new state [ds'] the call wrote into the struct / pending buffer / z_stream, from the new memory's facts
    for them, the three arrays the call leaves alone, and what the new state shares with the old *)
Lemma srep_at_upd : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** the same when the call also rewrites head (deflateReset's CLEAR_HASH): the new head's cells come from the caller *)
Lemma srep_at_upd2 : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  zsrep m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  DS6p.ds6p_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP ZS' SC' AR' PB' HD' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [exact HD'|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** the stack below a lower sp is apart too *)
Lemma stk_apart_mono : forall L pv ds lo (sp sp' : word), ZdStmt2DP.stk_apart L pv ds lo sp ->
  bv_unsigned sp' <= bv_unsigned sp -> ZdStmt2DP.stk_apart L pv ds lo sp'.
Proof.
  intros L pv ds lo sp sp' SA H. unfold ZdStmt2DP.stk_apart in *. eapply Forall_impl; [|exact SA].
  intros iv Hiv. cbv beta in *. lia.
Qed.

(** a state that differs only in its [ds_strm] (srep_def does not read it) *)
Lemma srep_at_set_strm : forall (m : mem) L HA pv z ds S p gh c,
  srep_at m L HA pv z ds S p gh -> srep_at m L HA pv z (set_strm ds c) S p gh.
Proof. intros m L HA pv z ds S p gh c H. exact H. Qed.

(** dsk_apart's fifteen pairs *)
Lemma dsk_apart_all : forall pv S p ds, dsk_apart pv S p ds ->
  let W := DSLayout.p_window p in let Wn := arr_len (ds_window ds) in
  let P := DSLayout.p_prev p in let Pn := 2 * arr_len (ds_prev ds) in
  let H := DSLayout.p_head p in let Hn := 2 * arr_len (ds_head ds) in
  let B := DSLayout.p_pending_buf p in let Bn := arr_len (ds_pending_buf ds) in
  (pv + 112 <= S \/ S + DS6p.ds6p_SIZE <= pv) /\ (pv + 112 <= W \/ W + Wn <= pv) /\ (pv + 112 <= P \/ P + Pn <= pv)
  /\ (pv + 112 <= H \/ H + Hn <= pv) /\ (pv + 112 <= B \/ B + Bn <= pv)
  /\ (S + DS6p.ds6p_SIZE <= W \/ W + Wn <= S) /\ (S + DS6p.ds6p_SIZE <= P \/ P + Pn <= S)
  /\ (S + DS6p.ds6p_SIZE <= H \/ H + Hn <= S) /\ (S + DS6p.ds6p_SIZE <= B \/ B + Bn <= S)
  /\ (W + Wn <= P \/ P + Pn <= W) /\ (W + Wn <= H \/ H + Hn <= W) /\ (W + Wn <= B \/ B + Bn <= W)
  /\ (P + Pn <= H \/ H + Hn <= P) /\ (P + Pn <= B \/ B + Bn <= P) /\ (H + Hn <= B \/ B + Bn <= H).
Proof.
  intros pv S p ds A. unfold dsk_apart in A. cbn [all_apart] in A. rewrite !Forall_cons_iff in A. cbn [fst snd] in A.
  cbv beta in A. cbv zeta.
  destruct A as ((A1 & A2 & A3 & A4 & A5 & _) & ((A6 & A7 & A8 & A9 & _) & ((A10 & A11 & A12 & _) & ((A13 & A14 & _) & ((A15 & _) & _))))).
  cbn [fst snd] in *. repeat split; assumption.
Qed.

(** the write set strm_ivls, explicitly, with each range inside its block (dsk_blocks, all five blocks present) *)
Lemma strm_ivls_explicit : forall L pv ds S p, dsk_blocks L ds S p ->
  exists bs bw bp bh bb : block,
    ZdStmt2DP.strm_ivls L pv ds =
      [(pv, pv + ZdStmtDP.ZSTRM_SIZE); (blk_addr bs, blk_addr bs + blk_size bs); (blk_addr bw, blk_addr bw + blk_size bw);
       (blk_addr bp, blk_addr bp + blk_size bp); (blk_addr bh, blk_addr bh + blk_size bh); (blk_addr bb, blk_addr bb + blk_size bb)]
    /\ S = blk_addr bs + HOOK_HDR /\ S + DS6p.ds6p_SIZE <= blk_addr bs + blk_size bs
    /\ DSLayout.p_window p = blk_addr bw + HOOK_HDR /\ DSLayout.p_window p + arr_len (ds_window ds) <= blk_addr bw + blk_size bw
    /\ DSLayout.p_prev p = blk_addr bp + HOOK_HDR /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= blk_addr bp + blk_size bp
    /\ DSLayout.p_head p = blk_addr bh + HOOK_HDR /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= blk_addr bh + blk_size bh
    /\ DSLayout.p_pending_buf p = blk_addr bb + HOOK_HDR
    /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= blk_addr bb + blk_size bb.
Proof.
  intros L pv ds S p ((bs & LS & ES & RS) & (iw & EW & (bw & LW & EWa & RW)) & (ip & EP & (bp & LP & EPa & RP))
                     & (ih & EH & (bh & LH & EHa & RH)) & (ib & EB & (bb & LB & EBa & RB)) & _).
  exists bs, bw, bp, bh, bb. split.
  - unfold ZdStmt2DP.strm_ivls, ZdStmt2DP.blk_ivls, LibInvD.def_blks. rewrite EW, EP, EH, EB.
    cbn [LibInvD.oblk app flat_map]. rewrite LS, LW, LP, LH, LB. reflexivity.
  - repeat split; assumption.
Qed.

(** r14b: the blocks of the write set lie outside the image (dsk_bout), so the write set misses every image range
    when the z_stream does *)
Lemma blk_ivls_out : forall L ds S p, dsk_blocks L ds S p ->
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv))
         (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds)).
Proof.
  intros L ds S p (_ & _ & _ & _ & _ & BO). unfold ZdStmt2DP.blk_ivls.
  apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:Lb; [|destruct Hiv].
  destruct Hiv as [<-|[]]. cbn [fst snd]. destruct (BO b blk Hb Lb) as (B1 & B2). lia.
Qed.

Lemma disjoint_out_img : forall (W W' : list (Z * Z)) a n,
  Forall (fun iv : Z * Z => 0 < fst iv /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv)) W ->
  AddrP.img_lo <= a -> a + n <= AddrP.img_hi -> disjoint_from W' a n -> disjoint_from (W ++ W') a n.
Proof.
  induction W as [|[l h] W IH]; intros W' a n FW L1 L2 D; [exact D|].
  inversion FW as [|? ? Hx FW']; subst. cbn [fst snd] in Hx. cbn [app disjoint_from].
  split; [lia| apply IH; assumption].
Qed.

(** the stack-apartness of the write set, per range *)
Lemma stk_apart_ranges : forall L pv ds S p lo (sp : word), dsk_blocks L ds S p -> ZdStmt2DP.stk_apart L pv ds lo sp ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv)
  /\ (S + DS6p.ds6p_SIZE <= lo \/ bv_unsigned sp <= S)
  /\ (DSLayout.p_window p + arr_len (ds_window ds) <= lo \/ bv_unsigned sp <= DSLayout.p_window p)
  /\ (DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= lo \/ bv_unsigned sp <= DSLayout.p_prev p)
  /\ (DSLayout.p_head p + 2 * arr_len (ds_head ds) <= lo \/ bv_unsigned sp <= DSLayout.p_head p)
  /\ (DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= lo \/ bv_unsigned sp <= DSLayout.p_pending_buf p).
Proof.
  intros L pv ds S p lo sp BLK SA.
  destruct (strm_ivls_explicit L pv ds S p BLK) as (bs & bw & bp & bh & bb & ER & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  unfold ZdStmt2DP.stk_apart in SA. rewrite ER in SA. rewrite !Forall_cons_iff in SA. cbn [fst snd] in SA.
  destruct SA as (A0 & A1 & A2 & A3 & A4 & A5 & _). unfold ZdStmtDP.ZSTRM_SIZE, HOOK_HDR, DS6p.ds6p_SIZE in *.
  repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** zmodel's tr_init (Trees): what it keeps and what it sets *)

(** set_gzhead commutes with the setters tr_init is made of (TrSmall6u.tr_init_eq6 / init_block_eq6u); by rewriting,
    since conversion of two tr_init terms unfolds the tree fills (a       ran past 180 s) *)
Lemma gz_bi_buf : forall s gh v, set_bi_buf (set_gzhead s gh) v = set_gzhead (set_bi_buf s v) gh.
Proof. intros. destruct s. reflexivity. Qed.
Lemma gz_bi_valid : forall s gh v, set_bi_valid (set_gzhead s gh) v = set_gzhead (set_bi_valid s v) gh.
Proof. intros. destruct s. reflexivity. Qed.
Lemma gz_tree_fc : forall s gh t, tree_fc (set_gzhead s gh) t = tree_fc s t.
Proof. intros s gh t. destruct t; reflexivity. Qed.
Lemma gz_set_tree_fc : forall s gh t a, set_tree_fc (set_gzhead s gh) t a = set_gzhead (set_tree_fc s t a) gh.
Proof. intros s gh t a. destruct t; destruct s; reflexivity. Qed.
Lemma gz_zst : forall s gh t k, TrSmall6u.zst (set_gzhead s gh) t k = set_gzhead (TrSmall6u.zst s t k) gh.
Proof. intros. unfold TrSmall6u.zst. rewrite gz_tree_fc, gz_set_tree_fc. reflexivity. Qed.
Lemma gz_sym_next : forall s gh v, set_sym_next (set_gzhead s gh) v = set_gzhead (set_sym_next s v) gh.
Proof. intros. destruct s. reflexivity. Qed.
Lemma gz_opt_len : forall s gh v, set_opt_len (set_gzhead s gh) v = set_gzhead (set_opt_len s v) gh.
Proof. intros. destruct s. reflexivity. Qed.
Lemma gz_static_len : forall s gh v, set_static_len (set_gzhead s gh) v = set_gzhead (set_static_len s v) gh.
Proof. intros. destruct s. reflexivity. Qed.
Lemma gz_matches : forall s gh v, set_matches (set_gzhead s gh) v = set_gzhead (set_matches s v) gh.
Proof. intros. destruct s. reflexivity. Qed.

Lemma tr_init_gzhead : forall s gh, tr_init (set_gzhead s gh) = set_gzhead (tr_init s) gh.
Proof.
  intros s gh. rewrite !TrSmall6u.tr_init_eq6, !TrSmall6u.init_block_eq6u. cbv zeta.
  rewrite gz_bi_buf, gz_bi_valid, !gz_zst, gz_tree_fc, gz_set_tree_fc, gz_sym_next, gz_opt_len, gz_static_len, gz_matches.
  reflexivity.
Qed.

Lemma tr_init_proj : forall s,
  ds_status (tr_init s) = ds_status s /\ ds_pending (tr_init s) = ds_pending s
  /\ ds_pending_out (tr_init s) = ds_pending_out s /\ ds_wrap (tr_init s) = ds_wrap s
  /\ ds_strstart (tr_init s) = ds_strstart s /\ ds_lookahead (tr_init s) = ds_lookahead s
  /\ ds_w_bits (tr_init s) = ds_w_bits s /\ ds_hash_bits (tr_init s) = ds_hash_bits s /\ ds_level (tr_init s) = ds_level s
  /\ ds_w_size (tr_init s) = ds_w_size s /\ ds_w_mask (tr_init s) = ds_w_mask s
  /\ ds_hash_size (tr_init s) = ds_hash_size s /\ ds_hash_mask (tr_init s) = ds_hash_mask s
  /\ ds_hash_shift (tr_init s) = ds_hash_shift s /\ ds_lit_bufsize (tr_init s) = ds_lit_bufsize s
  /\ ds_window_size (tr_init s) = ds_window_size s /\ ds_pending_buf_size (tr_init s) = ds_pending_buf_size s
  /\ ds_window (tr_init s) = ds_window s /\ ds_prev (tr_init s) = ds_prev s /\ ds_head (tr_init s) = ds_head s
  /\ ds_pending_buf (tr_init s) = ds_pending_buf s /\ ds_gzhead (tr_init s) = ds_gzhead s
  /\ ds_self_blk (tr_init s) = ds_self_blk s /\ ds_window_blk (tr_init s) = ds_window_blk s
  /\ ds_prev_blk (tr_init s) = ds_prev_blk s /\ ds_head_blk (tr_init s) = ds_head_blk s
  /\ ds_pending_buf_blk (tr_init s) = ds_pending_buf_blk s /\ ds_strm (tr_init s) = ds_strm s
  /\ ds_bi_valid (tr_init s) = 0 /\ ds_bi_buf (tr_init s) = 0.
Proof.
  intros s. repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.
