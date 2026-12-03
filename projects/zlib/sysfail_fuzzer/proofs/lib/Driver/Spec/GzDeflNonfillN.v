(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateSetters Trees DeflateLz DeflateBlk
  Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvFast DeflInvStored DeflInvHuff DeflInvRle
  DeflInvSlow2 DeflInvMain RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 RefDeflateCore_run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflDrain DeflLfKeep.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Lemma f2_hdr_lf : forall s f s2, RefDeflateHdr2.f2_spec s f = RefDeflateHdr2.F2Hdr s2 -> ds_last_flush s2 = f.
Proof.
  intros s f s2. unfold RefDeflateHdr2.f2_spec, err_return. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbv beta iota;
    intros E; try discriminate E; injection E as <-;
    rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflLfKeep.lf_flush_pending; apply last_flush_set_last_flush.
Qed.

Lemma f2_fin_status : forall s f s2, RefDeflateHdr2.f2_spec s f = RefDeflateHdr2.F2Fin s2 -> ds_status s = FINISH_STATE.
Proof.
  intros s f s2. unfold RefDeflateHdr2.f2_spec, err_return. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; cbv beta iota;
    intros E; try discriminate E;
    repeat match goal with H : (_ =? FINISH_STATE) = true |- _ => apply Z.eqb_eq in H end;
    rewrite ?GzDeflDrain.fp_status, ?status_set_last_flush in *; assumption.
Qed.

Lemma f2_buf_q : forall s s2, ds_status s <> FINISH_STATE ->
  RefDeflateHdr2.f2_spec s Z_NO_FLUSH = RefDeflateHdr2.F2Ret s2 Z_BUF_ERROR ->
  ds_pending s2 = 0 /\ cs_avail_in (ds_strm s2) = 0 /\ ds_last_flush s2 = Z_NO_FLUSH.
Proof.
  intros s s2 SF. unfold RefDeflateHdr2.f2_spec, err_return. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end; cbv beta iota;
    intros E; try discriminate E; injection E; intros; subst s2; try discriminate;
    repeat match goal with
           | H : (_ =? FINISH_STATE) = true |- _ => apply Z.eqb_eq in H
           | H : negb (_ =? 0) = false |- _ => apply negb_false_iff, Z.eqb_eq in H
           | H : (_ && _) = true |- _ => apply andb_prop in H as [? ?]
           | H : (_ =? 0) = true |- _ => apply Z.eqb_eq in H
           end;
    rewrite ?GzDeflDrain.fp_status, ?status_set_last_flush in *; try contradiction;
    cbn [ds_pending ds_strm ds_last_flush set_strm set_last_flush cset_msg cs_avail_in] in *;
    split; [assumption|]; split; [assumption | reflexivity].
Qed.

Section NF.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  #[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).
  #[local] Abbreviation AI s := (cs_avail_in (ds_strm s)).

   
  Hypothesis STORED_NM : forall ws hs PBL ILEN OCAP tot0 s flush,
    DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 <= flush <= 5 -> flush <> Z_FINISH -> snd (deflate_stored s flush) = need_more ->
    cs_avail_out (ds_strm (fst (deflate_stored s flush))) = 0
    \/ (cs_avail_in (ds_strm (fst (deflate_stored s flush))) = 0 /\ flush = Z_NO_FLUSH).

   
  Lemma cfunc_nf_drain : forall s, DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 s -> ds_status s = BUSY_STATE ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    let '(s1, bs) := run_compress_func s Z_NO_FLUSH in bs = need_more /\ (AO s1 = 0 \/ AI s1 = 0).
  Proof using HPBL STORED_NM.
    intros s Z SB W L. pose proof Z as (D & P0 & PO0).
    pose proof (DeflInvCore.co_cfg _ _ _ _ _ _ _ D) as C. pose proof (cf_level _ C) as LV.
    unfold run_compress_func.
    destruct (Z.eqb_spec (ds_level s) 0) as [L0|L0].
    - pose proof (DeflInvCore.dcore_dsr0 ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      pose proof (GzDeflDrain.stored_nf ws hs PBL ILEN OCAP tot0 s DR) as SN.
      pose proof (STORED_NM ws hs PBL ILEN OCAP tot0 s Z_NO_FLUSH DR W L ltac:(cbv; split; discriminate)
                    ltac:(cbv; discriminate)) as SM.
      destruct (deflate_stored s Z_NO_FLUSH) as [s1 bs]. destruct SN as (-> & _). cbn [fst snd] in SM.
      split; [reflexivity|]. destruct (SM eq_refl) as [X|[X _]]; [left | right]; exact X.
    - pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      assert (BP : forall s1 bs, DeflInvFast.BPOST ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH s s1 bs ->
                     bs = need_more /\ (AO s1 = 0 \/ AI s1 = 0)).
      { intros s1 bs (_ & _ & _ & R). destruct bs.
        - split; [reflexivity|]. destruct R as [A|[A _]]; [left; exact A | right; exact A].
        - exfalso. destruct R as (_ & _ & _ & _ & _ & NF). exact (NF eq_refl).
        - exfalso. destruct R as (_ & F & _). cbv [Z_NO_FLUSH Z_FINISH] in F. discriminate F.
        - exfalso. destruct R as (_ & _ & _ & F & _). cbv [Z_NO_FLUSH Z_FINISH] in F. discriminate F. }
      destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [SG2|SG2].
      { destruct (DeflInvHuff.huff_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_NO_FLUSH s DR SG2) as [_ BPx].
        destruct (deflate_huff s Z_NO_FLUSH) as [s1 bs]. exact (BP s1 bs BPx). }
      destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [SG3|SG3].
      { destruct (DeflInvRle.rle_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_NO_FLUSH s DR SG3) as [_ BPx].
        destruct (deflate_rle s Z_NO_FLUSH) as [s1 bs]. exact (BP s1 bs BPx). }
      assert (LZS : lz_strat s) by (split; assumption).
      destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
      { destruct (DeflInvFast.fast_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_NO_FLUSH s DR ltac:(lia) LZS) as [_ BPx].
        destruct (deflate_fast s Z_NO_FLUSH) as [s1 bs]. exact (BP s1 bs BPx). }
      { destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_NO_FLUSH s DR ltac:(lia) LZS) as [_ BPx].
        destruct (deflate_slow s Z_NO_FLUSH) as [s1 bs]. exact (BP s1 bs BPx). }
  Qed.

   
  Lemma core_q_nf : forall s, DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> ds_w_size s = 32768 ->
    ds_lit_bufsize s = 16384 -> 0 < AO s ->
    snd (deflate_core s Z_NO_FLUSH) <> Z_STREAM_ERROR -> 0 < AO (fst (deflate_core s Z_NO_FLUSH)) ->
    ds_pending (fst (deflate_core s Z_NO_FLUSH)) = 0 /\ AI (fst (deflate_core s Z_NO_FLUSH)) = 0
    /\ ds_last_flush (fst (deflate_core s Z_NO_FLUSH)) = Z_NO_FLUSH.
  Proof using HPBL STORED_NM.
    intros s D W L A0 NE A1. assert (HF : 0 <= Z_NO_FLUSH < 16) by (cbv [Z_NO_FLUSH]; lia).
    pose proof D as [C I CL Ews Ehs Epbl].
    rewrite RefDeflateHdr5.deflate_core_front in *. unfold RefDeflateHdr5.front_spec in *.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH HF s D) as F1.
    revert NE A1. destruct (RefDeflateHdr1.f1_spec s Z_NO_FLUSH) as [[s1 rc1]|] eqn:E1; cbn [fst snd]; intros NE A1.
    { exfalso. unfold RefDeflateHdr1.f1_spec in E1.
      destruct (deflateStateCheck s || (Z_BLOCK <? Z_NO_FLUSH) || (Z_NO_FLUSH <? 0)).
      { injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct ((ds_status s =? FINISH_STATE) && negb (Z_NO_FLUSH =? Z_FINISH)).
      { unfold err_return in E1. injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct (Z.eqb_spec (AO s) 0) as [Z0|Z0]; [lia | discriminate E1]. }
    destruct F1 as (F5 & A0' & SFF).
    assert (SNF : ds_status s <> FINISH_STATE)
      by (intros X; pose proof (SFF X) as Y; cbv [Z_NO_FLUSH Z_FINISH] in Y; discriminate Y).
    destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_NO_FLUSH HF s D F5 A0') as [_ P2].
    revert NE A1. destruct (RefDeflateHdr2.f2_spec s Z_NO_FLUSH) as [s2 rc2 | s2 | s2] eqn:E2; cbn [fst snd];
      intros NE A1.
    - destruct P2 as (D2 & [R|R] & RA).
      + exfalso. subst rc2. specialize (RA eq_refl). lia.
      + subst rc2. exact (f2_buf_q s s2 SNF E2).
    - destruct P2 as (Z2 & NF2 & A2 & K2).
      pose proof (f2_hdr_lf s Z_NO_FLUSH s2 E2) as LF2.
      destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflLfKeep.f3_lf_eq s2) as LF3.
      revert NE A1. destruct (RefDeflateHdr5.f3_spec s2) as [s3 [rc3|]] eqn:E3; cbn [fst snd]; intros NE A1.
      + destruct P3 as (_ & _ & A3). lia.
      + destruct P3 as (Z3 & SB3 & K3). specialize (LF3 s3 eq_refl).
        pose proof Z3 as (D3 & P30 & PO30). pose proof D3 as [C3 I3 CL3 Ews3 Ehs3 Epbl3].
        assert (W3 : ds_w_size s3 = 32768) by lia.
        assert (L3 : ds_lit_bufsize s3 = 16384) by lia.
        unfold RefDeflateHdr5.blocks_or_idle in *. revert NE A1.
        destruct (RefDeflateHdr5.blocks_cond s3 Z_NO_FLUSH) eqn:BC; cbn [fst snd]; intros NE A1.
        * unfold RefDeflateHdr5.blocks_body in *.
          pose proof (cfunc_nf_drain s3 Z3 SB3 W3 L3) as CF.
          destruct (DeflInvCore.cfunc_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds
                      HPBL Z_NO_FLUSH HF s3 Z3 SB3 F5) as [_ CP].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflLfKeep.lf_rcf s3 Z_NO_FLUSH) as LFC.
          revert NE A1 LFC CP. destruct (run_compress_func s3 Z_NO_FLUSH) as [s4 bs] eqn:E4.
          destruct CF as (-> & PR). cbn [block_state_eqb orb fst snd]. cbv zeta. intros NE A1 LFC CP.
          destruct (cs_avail_out (ds_strm s4) =? 0) eqn:EA; cbn [fst snd] in *.
          -- exfalso. apply Z.eqb_eq in EA. revert A1. cbn [ds_strm set_last_flush]. lia.
          -- apply Z.eqb_neq in EA. destruct CP as (_ & _ & FL & _). destruct (FL EA) as (P4 & _).
             split; [exact P4|]. split; [destruct PR as [X|X]; [contradiction | exact X]|].
             rewrite LFC, LF3, LF2. reflexivity.
        * cbv [Z_NO_FLUSH Z.eqb] in NE, A1 |- *. cbn [fst snd] in NE, A1 |- *.
          unfold RefDeflateHdr5.blocks_cond in BC.
          split; [exact P30|]. split.
          -- destruct (Z.eqb_spec (AI s3) 0) as [X|X]; [exact X | exfalso; cbn [negb orb] in BC; discriminate BC].
          -- rewrite LF3, LF2. reflexivity.
    - exfalso. exact (SNF (f2_fin_status s Z_NO_FLUSH s2 E2)).
  Qed.
End NF.

 
Lemma next_silent_nf : forall s' st, ds_pending s' = 0 -> ds_last_flush s' = Z_NO_FLUSH ->
  cs_avail_in st = 0 -> cs_out_rev st = [] -> 0 < cs_avail_out st ->
  snd (deflate_core (set_strm s' st) Z_NO_FLUSH) = Z_STREAM_ERROR
  \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm s' st) Z_NO_FLUSH))) = [].
Proof.
  intros s' st Hp Hl Hai Hor Hao.
  rewrite RefDeflateHdr5.deflate_core_front. unfold RefDeflateHdr5.front_spec, RefDeflateHdr1.f1_spec.
  destruct (deflateStateCheck (set_strm s' st) || (Z_BLOCK <? Z_NO_FLUSH) || (Z_NO_FLUSH <? 0)); [left; reflexivity|].
  destruct ((ds_status (set_strm s' st) =? FINISH_STATE) && negb (Z_NO_FLUSH =? Z_FINISH)); [left; reflexivity|].
  destruct (cs_avail_out (ds_strm (set_strm s' st)) =? 0) eqn:A0.
  { exfalso. apply Z.eqb_eq in A0. revert A0. cbn [ds_strm set_strm]. lia. }
  unfold RefDeflateHdr2.f2_spec, err_return. cbv zeta.
  assert (EP : ds_pending (set_last_flush (set_strm s' st) Z_NO_FLUSH) = 0)
    by (cbn [ds_pending set_last_flush set_strm]; exact Hp).
  rewrite EP. change (negb (0 =? 0)) with false. cbv iota.
  assert (EB : (cs_avail_in (ds_strm (set_last_flush (set_strm s' st) Z_NO_FLUSH)) =? 0)
               && (RANK Z_NO_FLUSH <=? RANK (ds_last_flush (set_strm s' st))) && negb (Z_NO_FLUSH =? Z_FINISH) = true).
  { cbn [ds_strm ds_last_flush set_last_flush set_strm]. rewrite Hai, Hl. reflexivity. }
  rewrite EB. cbv beta iota. right. cbn [fst ds_strm set_strm set_last_flush cset_msg cs_out_rev]. exact Hor.
Qed.

 
Lemma core_quiet_nf :
  (forall ws hs PBL ILEN OCAP tot0 s flush,
     DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
     0 <= flush <= 5 -> flush <> Z_FINISH -> snd (deflate_stored s flush) = need_more ->
     cs_avail_out (ds_strm (fst (deflate_stored s flush))) = 0
     \/ (cs_avail_in (ds_strm (fst (deflate_stored s flush))) = 0 /\ flush = Z_NO_FLUSH)) ->
  forall ws hs PBL ILEN OCAP tot0 s,
  DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 512 <= PBL -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
  0 < cs_avail_out (ds_strm s) ->
  snd (deflate_core s Z_NO_FLUSH) <> Z_STREAM_ERROR ->
  0 < cs_avail_out (ds_strm (fst (deflate_core s Z_NO_FLUSH))) ->
  forall st, cs_avail_in st = cs_avail_in (ds_strm (fst (deflate_core s Z_NO_FLUSH))) -> cs_out_rev st = [] ->
    0 < cs_avail_out st ->
    snd (deflate_core (set_strm (fst (deflate_core s Z_NO_FLUSH)) st) Z_NO_FLUSH) = Z_STREAM_ERROR
    \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm (fst (deflate_core s Z_NO_FLUSH)) st) Z_NO_FLUSH))) = [].
Proof.
  intros SNM ws hs PBL ILEN OCAP tot0 s D HPBL W L A0 NE A1 st SAI SOR SAO.
  destruct (core_q_nf ws hs PBL ILEN OCAP tot0 HPBL SNM s D W L A0 NE A1) as (Hp & Hai & Hlf).
  apply next_silent_nf; [exact Hp | exact Hlf | rewrite SAI; exact Hai | exact SOR | exact SAO].
Qed.
