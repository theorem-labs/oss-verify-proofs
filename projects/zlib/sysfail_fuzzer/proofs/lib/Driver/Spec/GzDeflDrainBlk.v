(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzDeflDrainBlk to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_defl_path.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateInv DeflInvFw DeflInvFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain DeflInvHuff DeflInvRle DeflInvSlow2
  DeflInvStored GzHeader DeflateGz RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4
  RefDeflateHdr5 RefDeflateCore_run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts GzDeflDrain GzDeflAiKit GzDeflBlkSS.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Abbreviation AI s := (cs_avail_in (ds_strm s)).

 
Ltac no_break E :=
  repeat match type of E with
         | context [match ?p with pair _ _ => _ end] => let a := fresh "a" in let b := fresh "b" in destruct p as [a b]
         | context [if ?c then _ else _] => destruct c
         | context [match ?o with Some _ => _ | None => _ end] => destruct o
         end; discriminate E.

 
Lemma fast_body_break_ai : forall ws hs PBL ILEN OCAP tot0 s s1,
  drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> deflate_fast_body s Z_BLOCK = (s1, LBreak) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s s1 D. unfold deflate_fast_body.
  destruct (ds_lookahead s <? MIN_LOOKAHEAD) eqn:HL; intros E; cbv zeta in E.
  - apply Z.ltb_lt in HL.
    replace (Z_BLOCK =? Z_NO_FLUSH) with false in E by reflexivity. rewrite andb_false_r in E.
    destruct (ds_lookahead (fill_window s) =? 0) eqn:E0.
    + cbv iota in E. injection E as <-. apply Z.eqb_eq in E0.
      exact (GzDeflAiKit.fw_break_ai ws hs PBL ILEN OCAP tot0 s D HL E0).
    + cbv iota in E. no_break E.
  - cbv iota in E. no_break E.
Qed.

Lemma fast_loop_break_ai : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall n s s1, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
  lzm s < Z.of_nat n -> deflate_fast_loop n s Z_BLOCK = (s1, None) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL. induction n as [|n IH]; intros s s1 D Hlv Hst HM E.
  { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
  cbn [deflate_fast_loop] in E.
  destruct (trip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL Z_BLOCK s D Hlv Hst)
    as [_ TP].
  destruct (deflate_fast_body s Z_BLOCK) as [s' o] eqn:EB. unfold LZPOST in TP. destruct TP as [[EL ES] TP].
  destruct o as [| |bs].
  - destruct TP as [D1 M1]. rewrite Nat2Z.inj_succ in HM.
    apply (IH s' s1 D1); [rewrite EL; exact Hlv | unfold lz_strat; rewrite ES; exact Hst | lia | exact E].
  - injection E as <-. exact (fast_body_break_ai ws hs PBL ILEN OCAP tot0 s s' D EB).
  - discriminate E.
Qed.

Lemma fast_blk_drain : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 1 <= ds_level s <= 3 -> lz_strat s ->
  deflate_fast s Z_BLOCK = (s', block_done) -> AI s' = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL s s' D Hlv Hst E. unfold deflate_fast in E.
  pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
  assert (HM : lzm s < Z.of_nat (lz_fuel s)).
  { unfold lz_fuel, lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia. }
  destruct (loop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL Z_BLOCK
              (lz_fuel s) s D Hlv Hst HM) as [_ LP].
  destruct (deflate_fast_loop (lz_fuel s) s Z_BLOCK) as [s1 r] eqn:EL. destruct LP as (_ & _ & LP).
  destruct r as [bs|].
  - injection E as _ EBS. rewrite EBS in LP. destruct LP as (X & _). discriminate X.
  - pose proof (GzDeflAiKit.ai_tail
                  (set_insert s1 (if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1)) Z_BLOCK) as T.
    rewrite E in T. cbn [fst] in T. rewrite T, GzDeflAiKit.ai_set_insert.
    exact (fast_loop_break_ai ws hs PBL ILEN OCAP tot0 HPBL (lz_fuel s) s s1 D Hlv Hst HM EL).
Qed.

 
Lemma lzm_fuel : forall ws hs PBL ILEN OCAP tot0 s, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> lzm s < Z.of_nat (lz_fuel s).
Proof.
  intros ws hs PBL ILEN OCAP tot0 s D. pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
  unfold lz_fuel, lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL). rewrite Z2Nat.id by lia. lia.
Qed.

 
Lemma huff_body_break_ai : forall ws hs PBL ILEN OCAP tot0 s s1,
  drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> deflate_huff_body s Z_BLOCK = (s1, LBreak) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s s1 D. unfold deflate_huff_body.
  destruct (ds_lookahead s =? 0) eqn:HL; intros E; cbv zeta in E.
  - apply Z.eqb_eq in HL.
    destruct (ds_lookahead (fill_window s) =? 0) eqn:E0.
    + replace (Z_BLOCK =? Z_NO_FLUSH) with false in E by reflexivity. cbv iota in E. injection E as <-.
      apply Z.eqb_eq in E0. assert (KML : MIN_LOOKAHEAD = 262) by reflexivity.
      exact (GzDeflAiKit.fw_break_ai ws hs PBL ILEN OCAP tot0 s D ltac:(lia) E0).
    + cbv iota in E. no_break E.
  - cbv iota in E. no_break E.
Qed.

Lemma huff_loop_break_ai : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall n s s1, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
  lzm s < Z.of_nat n -> deflate_huff_loop n s Z_BLOCK = (s1, None) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL. induction n as [|n IH]; intros s s1 D Hnl HM E.
  { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
  cbn [deflate_huff_loop] in E.
  destruct (DeflInvHuff.htrip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
              Z_BLOCK s D Hnl) as [_ TP].
  destruct (deflate_huff_body s Z_BLOCK) as [s' o] eqn:EB. unfold LZPOST in TP. destruct TP as [[EL ES] TP].
  destruct o as [| |bs].
  - destruct TP as [D1 M1]. rewrite Nat2Z.inj_succ in HM.
    apply (IH s' s1 D1); [unfold lz_strat; rewrite ES; exact Hnl | lia | exact E].
  - injection E as <-. exact (huff_body_break_ai ws hs PBL ILEN OCAP tot0 s s' D EB).
  - discriminate E.
Qed.

Lemma huff_blk_drain : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_HUFFMAN_ONLY ->
  deflate_huff s Z_BLOCK = (s', block_done) -> AI s' = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL s s' D SG E. unfold deflate_huff in E.
  assert (Hnl : ~ lz_strat s) by (intros [X _]; exact (X SG)).
  pose proof (lzm_fuel ws hs PBL ILEN OCAP tot0 s D) as HM.
  destruct (DeflInvHuff.hloop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
              Z_BLOCK (lz_fuel s) s D Hnl HM) as [_ LP].
  destruct (deflate_huff_loop (lz_fuel s) s Z_BLOCK) as [s1 r] eqn:EL. destruct LP as (_ & _ & LP).
  destruct r as [bs|].
  - injection E as _ EBS. rewrite EBS in LP. destruct LP as (X & _). discriminate X.
  - pose proof (GzDeflAiKit.ai_tail (set_insert s1 0) Z_BLOCK) as T.
    rewrite E in T. cbn [fst] in T. rewrite T, GzDeflAiKit.ai_set_insert.
    exact (huff_loop_break_ai ws hs PBL ILEN OCAP tot0 HPBL (lz_fuel s) s s1 D Hnl HM EL).
Qed.

 
Lemma rle_body_break_ai : forall ws hs PBL ILEN OCAP tot0 s s1,
  drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> deflate_rle_body s Z_BLOCK = (s1, LBreak) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s s1 D. unfold deflate_rle_body.
  destruct (ds_lookahead s <=? MAX_MATCH) eqn:HL; intros E; cbv zeta in E.
  - apply Z.leb_le in HL.
    replace (Z_BLOCK =? Z_NO_FLUSH) with false in E by reflexivity. rewrite andb_false_r in E.
    destruct (ds_lookahead (fill_window s) =? 0) eqn:E0.
    + cbv iota in E. injection E as <-. apply Z.eqb_eq in E0.
      assert (KML : MIN_LOOKAHEAD = 262) by reflexivity. assert (KMM : MAX_MATCH = 258) by reflexivity.
      exact (GzDeflAiKit.fw_break_ai ws hs PBL ILEN OCAP tot0 s D ltac:(lia) E0).
    + cbv iota in E. no_break E.
  - cbv iota in E. no_break E.
Qed.

Lemma rle_loop_break_ai : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall n s s1, drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ~ lz_strat s ->
  lzm s < Z.of_nat n -> deflate_rle_loop n s Z_BLOCK = (s1, None) -> AI s1 = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL. induction n as [|n IH]; intros s s1 D Hnl HM E.
  { exfalso. unfold lzm in HM. pose proof (di_look _ _ _ _ (dp_inv _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))).
    pose proof (dc_ai _ _ _ _ (dp_call _ _ _ _ _ _ _ _ _ _ (dr_post _ _ _ _ _ _ _ _ _ _ D))). cbn in HM. lia. }
  cbn [deflate_rle_loop] in E.
  destruct (DeflInvRle.rtrip_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
              Z_BLOCK s D Hnl) as [_ TP].
  destruct (deflate_rle_body s Z_BLOCK) as [s' o] eqn:EB. unfold LZPOST in TP. destruct TP as [[EL ES] TP].
  destruct o as [| |bs].
  - destruct TP as [D1 M1]. rewrite Nat2Z.inj_succ in HM.
    apply (IH s' s1 D1); [unfold lz_strat; rewrite ES; exact Hnl | lia | exact E].
  - injection E as <-. exact (rle_body_break_ai ws hs PBL ILEN OCAP tot0 s s' D EB).
  - discriminate E.
Qed.

Lemma rle_blk_drain : forall ws hs PBL ILEN OCAP tot0, 512 <= PBL ->
  forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> ds_strategy s = Z_RLE ->
  deflate_rle s Z_BLOCK = (s', block_done) -> AI s' = 0.
Proof.
  intros ws hs PBL ILEN OCAP tot0 HPBL s s' D SG E. unfold deflate_rle in E.
  assert (Hnl : ~ lz_strat s) by (intros [_ X]; exact (X SG)).
  pose proof (lzm_fuel ws hs PBL ILEN OCAP tot0 s D) as HM.
  destruct (DeflInvRle.rloop_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
              Z_BLOCK (lz_fuel s) s D Hnl HM) as [_ LP].
  destruct (deflate_rle_loop (lz_fuel s) s Z_BLOCK) as [s1 r] eqn:EL. destruct LP as (_ & _ & LP).
  destruct r as [bs|].
  - injection E as _ EBS. rewrite EBS in LP. destruct LP as (X & _). discriminate X.
  - pose proof (GzDeflAiKit.ai_tail (set_insert s1 0) Z_BLOCK) as T.
    rewrite E in T. cbn [fst] in T. rewrite T, GzDeflAiKit.ai_set_insert.
    exact (rle_loop_break_ai ws hs PBL ILEN OCAP tot0 HPBL (lz_fuel s) s s1 D Hnl HM EL).
Qed.

 
#[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).

Lemma ao_tr_flush_bits : forall s, AO (tr_flush_bits s) = AO s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush, put_short, put_byte.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct s; reflexivity.
Qed.

 
Lemma ao_flush_pending : forall s, 0 <= AO s -> 0 <= AO (flush_pending s) <= AO s.
Proof.
  intros s H. unfold flush_pending. cbv zeta. rewrite <- (ao_tr_flush_bits s) in H |- *.
  set (t := tr_flush_bits s) in *.
  assert (W : 0 <= wrap32 (ds_pending t)) by (unfold wrap32; apply Z.land_nonneg; right; lia).
  repeat match goal with |- context [if ?c then _ else _] => let C := fresh "C" in destruct c eqn:C end;
    rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.eqb_eq, ?Z.eqb_neq in *;
    destruct t; cbn in *; repeat match goal with c : cstrm |- _ => destruct c end; cbn in *; lia.
Qed.

Lemma strm_set_last_flush : forall s v, ds_strm (set_last_flush s v) = ds_strm s.
Proof. intros s v. destruct s; reflexivity. Qed.

 
Definition slow_blk_stmt : Prop := forall (ws hs PBL ILEN OCAP tot0 : Z), 512 <= PBL ->
  forall s s', drunR 3 0 true ws hs PBL ILEN OCAP tot0 s -> 3 < ds_level s -> lz_strat s ->
  deflate_slow s Z_BLOCK = (s', block_done) -> cs_avail_in (ds_strm s') = 0.
Definition stored_blk_stmt : Prop := forall (ws hs PBL ILEN OCAP tot0 : Z), 512 <= PBL ->
  forall s, DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s ->
  let '(s', bs) := deflate_stored s Z_BLOCK in
  (bs = need_more \/ bs = block_done) /\ 0 <= AO s' /\ AO s' <= AO s /\ (0 < AO s -> AO s' < AO s \/ AI s' = 0).

Section Core.
  Hypothesis SLOW_BLK : slow_blk_stmt.
  Hypothesis STORED_BLK : stored_blk_stmt.

  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  

  Lemma cfunc_blk : forall s, DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 s -> ds_status s = BUSY_STATE ->
    let '(s1, bs) := run_compress_func s Z_BLOCK in
    (bs = need_more \/ bs = block_done) /\ (AO s1 = 0 \/ AI s1 = 0 \/ (0 <= AO s1 /\ AO s1 < AO s)).
  Proof using SLOW_BLK STORED_BLK HPBL.
    intros s Z SB. pose proof Z as (D & P0 & PO0).
    unfold run_compress_func.
    destruct (Z.eqb_spec (ds_level s) 0) as [L0|L0].
    - pose proof (DeflInvCore.dcore_dsr0 ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      pose proof (STORED_BLK ws hs PBL ILEN OCAP tot0 HPBL s DR) as SN. destruct (deflate_stored s Z_BLOCK) as [s1 bs].
      destruct SN as (BS & NN & LE & PR). split; [exact BS|].
      destruct (Z.eq_dec (AO s) 0) as [A0|A0]; [left; lia|].
      destruct (PR ltac:(lia)) as [X|X]; [right; right; lia | right; left; exact X].
    - pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      assert (BP : forall s1 bs, DeflInvFast.BPOST ws hs PBL ILEN OCAP tot0 Z_BLOCK s s1 bs ->
                     (bs = block_done -> AI s1 = 0) ->
                     (bs = need_more \/ bs = block_done) /\ (AO s1 = 0 \/ AI s1 = 0 \/ (0 <= AO s1 /\ AO s1 < AO s))).
      { intros s1 bs (_ & _ & _ & R) BD. destruct bs.
        - split; [left; reflexivity|]. destruct R as [A|[_ F]]; [left; exact A | cbv [Z_BLOCK Z_NO_FLUSH] in F; discriminate F].
        - split; [right; reflexivity|]. right; left; exact (BD eq_refl).
        - exfalso. destruct R as (_ & F & _). cbv [Z_BLOCK Z_FINISH] in F. discriminate F.
        - exfalso. destruct R as (_ & _ & _ & F & _). cbv [Z_BLOCK Z_FINISH] in F. discriminate F. }
      destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [SG2|SG2].
      { destruct (DeflInvHuff.huff_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_BLOCK s DR SG2) as [_ BPx].
        destruct (deflate_huff s Z_BLOCK) as [s1 bs] eqn:EH. apply (BP s1 bs BPx). intros ->.
        exact (huff_blk_drain ws hs PBL ILEN OCAP tot0 HPBL s s1 DR SG2 EH). }
      destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [SG3|SG3].
      { destruct (DeflInvRle.rle_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_BLOCK s DR SG3) as [_ BPx].
        destruct (deflate_rle s Z_BLOCK) as [s1 bs] eqn:EH. apply (BP s1 bs BPx). intros ->.
        exact (rle_blk_drain ws hs PBL ILEN OCAP tot0 HPBL s s1 DR SG3 EH). }
      assert (LZS : lz_strat s) by (split; assumption).
      pose proof (DeflInvCore.co_cfg _ _ _ _ _ _ _ D) as C. pose proof (cf_level _ C) as LV.
      destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
      { destruct (fast_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_BLOCK s DR ltac:(lia) LZS) as [_ BPx].
        destruct (deflate_fast s Z_BLOCK) as [s1 bs] eqn:EH. apply (BP s1 bs BPx). intros ->.
        exact (fast_blk_drain ws hs PBL ILEN OCAP tot0 HPBL s s1 DR ltac:(lia) LZS EH). }
      { destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                    Z_BLOCK s DR ltac:(lia) LZS) as [_ BPx].
        destruct (deflate_slow s Z_BLOCK) as [s1 bs] eqn:EH. apply (BP s1 bs BPx). intros ->.
        exact (SLOW_BLK ws hs PBL ILEN OCAP tot0 HPBL s s1 DR ltac:(lia) LZS EH). }
  Qed.

   
  Lemma f2_buf_blk : forall s s2, f2_spec s Z_BLOCK = F2Ret s2 Z_BUF_ERROR -> AI s2 = 0 \/ ds_status s = FINISH_STATE.
  Proof using.
    intros s s2 E. revert E. unfold f2_spec. cbv zeta.
    destruct (negb (ds_pending (set_last_flush s Z_BLOCK) =? 0)).
    - destruct (AO (flush_pending (set_last_flush s Z_BLOCK)) =? 0).
      + intros E. injection E as _ X. cbv [Z_OK Z_BUF_ERROR] in X. discriminate X.
      + cbv beta iota.
        destruct (ds_status (flush_pending (set_last_flush s Z_BLOCK)) =? FINISH_STATE) eqn:ES.
        * intros _. right. rewrite GzDeflDrain.fp_status in ES. apply Z.eqb_eq in ES. exact ES.
        * cbn [andb]. destruct (ds_status (flush_pending (set_last_flush s Z_BLOCK)) =? FINISH_STATE); intros E; discriminate E.
    - destruct ((AI (set_last_flush s Z_BLOCK) =? 0) && (RANK Z_BLOCK <=? RANK (ds_last_flush s)) && negb (Z_BLOCK =? Z_FINISH)) eqn:EB.
      + cbv beta iota. intros E. injection E as E1. subst s2. left.
        apply andb_prop in EB as [EB _]. apply andb_prop in EB as [EB _]. apply Z.eqb_eq in EB. exact EB.
      + cbv beta iota.
        destruct (ds_status (set_last_flush s Z_BLOCK) =? FINISH_STATE) eqn:ES.
        * intros _. right. apply Z.eqb_eq in ES. exact ES.
        * cbn [andb]. intros E. discriminate E.
  Qed.

   
  Lemma core_blk : forall s, DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 0 < AO s ->
    snd (deflate_core s Z_BLOCK) <> Z_STREAM_ERROR ->
    AO (fst (deflate_core s Z_BLOCK)) < AO s \/ AI (fst (deflate_core s Z_BLOCK)) = 0.
  Proof using SLOW_BLK STORED_BLK HPBL.
    intros s D A0 NE. assert (HF : 0 <= Z_BLOCK < 16) by (cbv [Z_BLOCK]; lia).
    rewrite deflate_core_front in *. unfold front_spec in *.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 Z_BLOCK HF s D) as F1.
    revert NE. destruct (f1_spec s Z_BLOCK) as [[s1 rc1]|] eqn:E1; cbn [fst snd]; intros NE.
    { exfalso. unfold f1_spec in E1.
      destruct (deflateStateCheck s || (Z_BLOCK <? Z_BLOCK) || (Z_BLOCK <? 0)).
      { injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct ((ds_status s =? FINISH_STATE) && negb (Z_BLOCK =? Z_FINISH)).
      { unfold err_return in E1. injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct (Z.eqb_spec (AO s) 0) as [Z0|Z0]; [lia | discriminate E1]. }
    destruct F1 as (F5 & A0' & SFF).
    destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_BLOCK HF s D F5 A0') as [_ P2].
    pose proof (f2_buf_blk s) as FB.
    revert NE. destruct (f2_spec s Z_BLOCK) as [s2 rc2 | s2 | s2] eqn:E2; cbn [fst snd]; intros NE.
    - destruct P2 as (D2 & [R|R] & RA).
      + left. rewrite (RA R). lia.
      + subst rc2. destruct (FB s2 eq_refl) as [X|X]; [right; exact X|].
        exfalso. pose proof (SFF X) as Y. cbv [Z_BLOCK Z_FINISH] in Y. discriminate Y.
    - destruct P2 as (Z2 & NF2 & A2 & K2).
      destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      revert NE. destruct (f3_spec s2) as [s3 [rc3|]] eqn:E3; cbn [fst snd]; intros NE.
      + destruct P3 as (_ & _ & A3). left. rewrite A3. lia.
      + destruct P3 as (Z3 & SB3 & K3). unfold DeflInvCore.F2K in K2, K3.
        unfold blocks_or_idle in *. revert NE. destruct (blocks_cond s3 Z_BLOCK) eqn:BC; cbn [fst snd]; intros NE.
        * unfold blocks_body in *. pose proof (cfunc_blk s3 Z3 SB3) as CF.
          revert NE. destruct (run_compress_func s3 Z_BLOCK) as [s0 bs]. destruct CF as ([-> | ->] & PR).
          -- cbn [block_state_eqb orb]. cbv zeta.
             destruct (AO s0 =? 0) eqn:EA; cbn [fst snd]; intros NE; rewrite ?strm_set_last_flush.
             ++ left. apply Z.eqb_eq in EA. rewrite EA. lia.
             ++ destruct PR as [X|[X|X]]; [left; lia | right; exact X | left; lia].
          -- cbn [block_state_eqb orb]. cbv zeta.
             replace (Z_BLOCK =? Z_PARTIAL_FLUSH) with false by reflexivity.
             replace (negb (Z_BLOCK =? Z_BLOCK)) with false by reflexivity.
             assert (CT : forall x, core_tail x Z_BLOCK = (x, Z_OK)) by reflexivity.
             destruct PR as [X|[X|X]].
             ++ pose proof (ao_flush_pending s0 ltac:(lia)) as FP.
                destruct (AO (flush_pending s0) =? 0); cbv beta iota zeta; intros NE;
                  rewrite ?CT; cbn [fst snd]; rewrite ?strm_set_last_flush; left; lia.
             ++ pose proof (GzDeflAiKit.ai_flush_pending s0) as FA.
                destruct (AO (flush_pending s0) =? 0); cbv beta iota zeta; intros NE;
                  rewrite ?CT; cbn [fst snd]; rewrite ?strm_set_last_flush; right; lia.
             ++ pose proof (ao_flush_pending s0 ltac:(lia)) as FP.
                destruct (AO (flush_pending s0) =? 0); cbv beta iota zeta; intros NE;
                  rewrite ?CT; cbn [fst snd]; rewrite ?strm_set_last_flush; left; lia.
        * exfalso. unfold blocks_cond in BC. rewrite SB3 in BC. cbv in BC.
          repeat match type of BC with context [if ?c then _ else _] => destruct c end; discriminate BC.
    - destruct P2 as (Z2 & SF2 & AI2 & A2 & K2). right.
      revert NE. unfold blocks_or_idle.
      destruct (blocks_cond s2 Z_BLOCK) eqn:BC; cbn [fst snd]; intros NE.
      + exfalso. clear BC. revert E2. unfold f2_spec. cbv zeta.
        destruct (negb (ds_pending (set_last_flush s Z_BLOCK) =? 0)).
        * destruct (AO (flush_pending (set_last_flush s Z_BLOCK)) =? 0); [intros E; discriminate E|].
          cbv beta iota. destruct (ds_status (flush_pending (set_last_flush s Z_BLOCK)) =? FINISH_STATE) eqn:ES.
          -- intros _. rewrite GzDeflDrain.fp_status in ES. apply Z.eqb_eq in ES. pose proof (SFF ES) as Y.
             cbv [Z_BLOCK Z_FINISH] in Y. discriminate Y.
          -- cbn [andb]. intros E; discriminate E.
        * destruct ((AI (set_last_flush s Z_BLOCK) =? 0) && (RANK Z_BLOCK <=? RANK (ds_last_flush s)) && negb (Z_BLOCK =? Z_FINISH)).
          -- cbv beta iota. intros E; discriminate E.
          -- cbv beta iota. destruct (ds_status (set_last_flush s Z_BLOCK) =? FINISH_STATE) eqn:ES.
             ++ intros _. apply Z.eqb_eq in ES. pose proof (SFF ES) as Y. cbv [Z_BLOCK Z_FINISH] in Y. discriminate Y.
             ++ cbn [andb]. intros E; discriminate E.
      + unfold core_tail. cbn [fst snd]. exact AI2.
  Qed.
End Core.



Theorem deflate_gm_blk_drain_of : slow_blk_stmt -> stored_blk_stmt ->
  forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao : Z),
  GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 < ao ->
  zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK)) <> Z_STREAM_ERROR ->
  zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK))) = 0 ->
  zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK)) = zlength inp.
Proof.
    intros SLOW STORED z ds inp ao (DI0 & LB & AD & _) G0 ZC A0 NE NO.
    destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
    rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK G0 N1 N2 N3 N4) in NE, NO |- *.
    cbn [snd] in NE, NO |- *. unfold zret_of_cs in NE, NO |- *. cbn [zr_rc zr_output zr_consumed] in NE, NO |- *.
    set (s := set_strm ds (cstrm_of_call (mkZCall inp ao z))) in *.
    assert (HF : 0 <= Z_BLOCK < 16) by (cbv [Z_BLOCK]; lia).
    pose proof (DeflInvCore.dcore_entry (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao
                  (zs_total_out z) ds (mkZCall inp ao z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
    fold s in D.
    pose proof (core_blk SLOW STORED (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao
                  (zs_total_out z) LB s D ltac:(exact A0) NE) as PR.
    destruct (DeflInvCore.core_inv (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z)
                DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB Z_BLOCK HF s D) as (_ & D1 & _).
    pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ D1) as CL1.
    pose proof (dc_out _ _ _ _ CL1) as OUT1. pose proof (dc_in _ _ _ _ CL1) as IN1.
    rewrite GzDinvFacts.zlength_cs_output in NO.
    destruct PR as [LT | Z0]; [exfalso; cbn [s set_strm ds_strm cstrm_of_call cs_avail_out zc_avail_out] in LT; lia | lia].
Qed.

 
Theorem deflate_gm_blk_drain : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao : Z),
  GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 < ao ->
  zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK)) <> Z_STREAM_ERROR ->
  zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK))) = 0 ->
  zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_BLOCK)) = zlength inp.
Proof. exact (deflate_gm_blk_drain_of GzDeflBlkSS.slow_blk_drain GzDeflBlkSS.stored_blk_drain). Qed.
