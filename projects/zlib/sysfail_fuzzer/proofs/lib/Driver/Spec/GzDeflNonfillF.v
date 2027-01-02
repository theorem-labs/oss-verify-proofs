(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr4 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain DeflateInvKeep DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFast DeflInvHuff DeflInvRle DeflInvSlow2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvStored DeflInvBits RefFlushPend1 RefDeflStored2 RefDeflStored3
  RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflLfKeep DeflMuCf.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



Lemma next_quiet : forall s1 flush st, 0 <= flush <= 5 -> flush <> Z_FINISH ->
  ds_pending s1 = 0 -> ds_last_flush s1 = flush -> cs_avail_in st = 0 -> cs_out_rev st = [] -> 0 < cs_avail_out st ->
  snd (deflate_core (set_strm s1 st) flush) = Z_STREAM_ERROR
  \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm s1 st) flush))) = [].
Proof.
  intros s1 flush st F NF P L AI OR AO.
  unfold deflate_core.
  destruct (deflateStateCheck (set_strm s1 st) || (Z_BLOCK <? flush) || (flush <? 0)); [left; reflexivity|].
  destruct ((ds_status (set_strm s1 st) =? FINISH_STATE) && negb (flush =? Z_FINISH)); [left; reflexivity|].
  change (cs_avail_out (ds_strm (set_strm s1 st))) with (cs_avail_out st).
  destruct (Z.eqb_spec (cs_avail_out st) 0) as [A0|A0]; [lia|].
  cbv zeta.
  change (ds_pending (set_last_flush (set_strm s1 st) flush)) with (ds_pending s1). rewrite P. cbn [Z.eqb negb].
  change (cs_avail_in (ds_strm (set_last_flush (set_strm s1 st) flush))) with (cs_avail_in st). rewrite AI.
  change (ds_last_flush (set_strm s1 st)) with (ds_last_flush s1). rewrite L, Z.leb_refl.
  destruct (Z.eqb_spec flush Z_FINISH) as [F4|F4]; [exfalso; exact (NF F4)|].
  cbn [Z.eqb andb negb]. unfold err_return. cbn [fst]. right. exact OR.
Qed.

 
Lemma f2_buf : forall s flush s', f2_spec s flush = F2Ret s' Z_BUF_ERROR ->
  ds_status s = FINISH_STATE \/ (ds_pending s' = 0 /\ cs_avail_in (ds_strm s') = 0 /\ ds_last_flush s' = flush).
Proof.
  intros s flush s' E. unfold f2_spec in E. cbv zeta in E.
  destruct (Z.eqb_spec (ds_pending (set_last_flush s flush)) 0) as [P|P]; cbn [negb] in E.
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)) eqn:C; cbv beta iota in E.
    + unfold err_return in E. cbv beta iota in E. injection E as E. subst s'. right.
      apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [C _]. apply Z.eqb_eq in C.
      split; [exact P|]. split; [exact C | reflexivity].
    + destruct ((ds_status (set_last_flush s flush) =? FINISH_STATE) && negb (cs_avail_in (ds_strm (set_last_flush s flush)) =? 0))
        eqn:C2; cbv beta iota in E.
      * left. apply andb_true_iff in C2 as [C2 _]. apply Z.eqb_eq in C2. exact C2.
      * destruct (ds_status (set_last_flush s flush) =? FINISH_STATE); discriminate E.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0) as [A|A]; cbv beta iota in E.
    + injection E as _ X. discriminate X.
    + pose proof (flush_pending_keeps (set_last_flush s flush)) as (ST & _).
      destruct ((ds_status (flush_pending (set_last_flush s flush)) =? FINISH_STATE)
                && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s flush))) =? 0)) eqn:C2; cbv beta iota in E.
      * left. apply andb_true_iff in C2 as [C2 _]. apply Z.eqb_eq in C2. rewrite ST in C2. exact C2.
      * destruct (ds_status (flush_pending (set_last_flush s flush)) =? FINISH_STATE); discriminate E.
Qed.

Lemma f2_hdr_lf : forall s flush s', f2_spec s flush = F2Hdr s' -> ds_last_flush s' = flush.
Proof.
  intros s flush s' E. unfold f2_spec in E. cbv zeta in E.
  destruct (Z.eqb_spec (ds_pending (set_last_flush s flush)) 0) as [P|P]; cbn [negb] in E.
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct ((ds_status (set_last_flush s flush) =? FINISH_STATE) && negb (cs_avail_in (ds_strm (set_last_flush s flush)) =? 0));
      cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct (ds_status (set_last_flush s flush) =? FINISH_STATE); [discriminate E|]. injection E as <-. reflexivity.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0) as [A|A]; cbv beta iota in E;
      [discriminate E|].
    pose proof (flush_pending_keeps (set_last_flush s flush)) as (_ & _ & _ & _ & _ & _ & LF & _).
    destruct ((ds_status (flush_pending (set_last_flush s flush)) =? FINISH_STATE)
              && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s flush))) =? 0));
      cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct (ds_status (flush_pending (set_last_flush s flush)) =? FINISH_STATE); [discriminate E|].
    injection E as <-. rewrite LF. reflexivity.
Qed.

Lemma f2_fin_status : forall s flush s', f2_spec s flush = F2Fin s' -> ds_status s = FINISH_STATE.
Proof.
  intros s flush s' E. unfold f2_spec in E. cbv zeta in E.
  destruct (Z.eqb_spec (ds_pending (set_last_flush s flush)) 0) as [P|P]; cbn [negb] in E.
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct ((ds_status (set_last_flush s flush) =? FINISH_STATE) && negb (cs_avail_in (ds_strm (set_last_flush s flush)) =? 0));
      cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct (Z.eqb_spec (ds_status (set_last_flush s flush)) FINISH_STATE) as [SF|SF]; [exact SF | discriminate E].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0) as [A|A]; cbv beta iota in E;
      [discriminate E|].
    pose proof (flush_pending_keeps (set_last_flush s flush)) as (ST & _).
    destruct ((ds_status (flush_pending (set_last_flush s flush)) =? FINISH_STATE)
              && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s flush))) =? 0));
      cbv beta iota in E; [unfold err_return in E; discriminate E|].
    destruct (Z.eqb_spec (ds_status (flush_pending (set_last_flush s flush))) FINISH_STATE) as [SF|SF];
      [rewrite ST in SF; exact SF | discriminate E].
Qed.

Lemma clear_hash_lf_strm : forall s, ds_last_flush (clear_hash s) = ds_last_flush s /\ ds_strm (clear_hash s) = ds_strm s.
Proof. intros s. destruct s. split; reflexivity. Qed.

Lemma reset0_lf_strm : forall s,
  ds_last_flush (set_insert (set_block_start (set_strstart s 0) 0) 0) = ds_last_flush s
  /\ ds_strm (set_insert (set_block_start (set_strstart s 0) 0) 0) = ds_strm s.
Proof. intros s. destruct s. split; reflexivity. Qed.

 
Lemma post_keep : forall s flush,
  let s1 :=
    if flush =? Z_PARTIAL_FLUSH then tr_align s
    else if negb (flush =? Z_BLOCK) then
      let s0 := tr_stored_block s None 0 0 in
      if flush =? Z_FULL_FLUSH then
        let s1 := clear_hash s0 in
        if ds_lookahead s1 =? 0 then set_insert (set_block_start (set_strstart s1 0) 0) 0 else s1
      else s0
    else s in
  ds_last_flush (flush_pending s1) = ds_last_flush s /\ cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in (ds_strm s).
Proof.
  intros s flush. cbv zeta.
  lazymatch goal with |- context [flush_pending ?X] =>
    pose proof (flush_pending_keeps X) as (_ & AI & _ & _ & _ & _ & LF & _); rewrite AI, LF; clear AI LF end.
  pose proof (DeflateInvKeep.ep_tr_align s) as EA. pose proof (DeflateInvKeep.ep_tr_stored_block s None 0 0) as ES.
  destruct (flush =? Z_PARTIAL_FLUSH).
  - rewrite (DeflateInvKeep.ep_last_flush _ _ EA), (DeflateInvKeep.ep_strm _ _ EA). split; reflexivity.
  - destruct (negb (flush =? Z_BLOCK)); [| split; reflexivity].
    destruct (flush =? Z_FULL_FLUSH).
    + destruct (ds_lookahead (clear_hash (tr_stored_block s None 0 0)) =? 0);
        [rewrite (proj1 (reset0_lf_strm _)), (proj2 (reset0_lf_strm _)) |];
        rewrite (proj1 (clear_hash_lf_strm _)), (proj2 (clear_hash_lf_strm _)),
          (DeflateInvKeep.ep_last_flush _ _ ES), (DeflateInvKeep.ep_strm _ _ ES); split; reflexivity.
    + rewrite (DeflateInvKeep.ep_last_flush _ _ ES), (DeflateInvKeep.ep_strm _ _ ES). split; reflexivity.
Qed.



Lemma fin_not_bd : forall s flush s1, deflate_stored_fin s flush <> (s1, block_done).
Proof.
  intros s flush s1 E. unfold deflate_stored_fin in E. cbv zeta in E.
  destruct (_ || _) in E; [| discriminate E].
  destruct (negb _) in E; discriminate E.
Qed.

Lemma mid_fin : forall s flush, exists s', deflate_stored_mid s flush = deflate_stored_fin s' flush.
Proof.
  intros s flush. unfold deflate_stored_mid. cbv zeta.
  lazymatch goal with |- context [match ?X with pair _ _ => _ end] => destruct X as [s3 h3] end.
  cbv beta iota zeta.
  destruct (negb _).
  - lazymatch goal with |- context [match ?X with pair _ _ => _ end] => destruct X as [s4 x4] end.
    cbv beta iota zeta. eexists. reflexivity.
  - eexists. reflexivity.
Qed.

Lemma stored_bd_ai : forall s flush s1, deflate_stored s flush = (s1, block_done) -> cs_avail_in (ds_strm s1) = 0.
Proof.
  intros s flush s1 E. unfold deflate_stored in E. cbv zeta in E.
  destruct (deflate_stored_loop _ _ _ _) as [sl last] in E. cbv beta iota zeta in E.
  remember (deflate_stored_used sl (cs_avail_in (ds_strm s))) as su eqn:Esu. clear Esu.
  destruct (negb (last =? 0)) in E; [discriminate E|].
  destruct (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm su) =? 0)
            && (ds_strstart su =? ds_block_start su)) eqn:C in E.
  - injection E as <-. apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [_ C]. apply Z.eqb_eq in C. exact C.
  - exfalso. destruct (mid_fin su flush) as [s' Hm]. rewrite Hm in E. exact (fin_not_bd _ _ _ E).
Qed.

 
Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap32 x = x.
Proof.
  intros x H. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. exact H.
Qed.

Lemma bi_flush_bv0 : forall x, ds_bi_valid x = 0 -> Trees.bi_flush x = x.
Proof. intros x B. unfold Trees.bi_flush. rewrite B. reflexivity. Qed.

Lemma fp_ao : forall x, ds_bi_valid x = 0 -> 0 <= ds_pending x < 2 ^ 32 ->
  cs_avail_out (ds_strm (flush_pending x)) = cs_avail_out (ds_strm x) - RefFlushPend1.fp_len x.
Proof.
  intros x B P. assert (TF : Trees.tr_flush_bits x = x) by (unfold Trees.tr_flush_bits; exact (bi_flush_bv0 x B)).
  rewrite RefFlushPend1.flush_pending_eq by (rewrite TF; exact P). rewrite TF. cbv zeta.
  destruct (Z.eqb_spec (RefFlushPend1.fp_len x) 0) as [L0|L0]; [rewrite L0; lia|].
  unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); reflexivity.
Qed.

Lemma fp_block_start : forall x, ds_block_start (flush_pending x) = ds_block_start x.
Proof.
  intros x. unfold flush_pending, Trees.tr_flush_bits, Trees.bi_flush. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma sleft_le : forall s, 0 <= RefDeflStored2.sleft s -> 0 <= cs_avail_in (ds_strm s) ->
  RefDeflStored2.slen s <= RefDeflStored2.sleft s + cs_avail_in (ds_strm s).
Proof.
  intros s L A. unfold RefDeflStored2.slen, RefDeflStored2.sL1.
  destruct (Z.ltb_spec (RefDeflStored2.sleft s + cs_avail_in (ds_strm s)) MAX_STORED) as [M|M].
  - rewrite wrap32_small by (unfold MAX_STORED in M; lia).
    match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
  - match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; unfold MAX_STORED in *; lia.
Qed.

Lemma slen_nonneg : forall s, RefDeflStored2.hdrb s <= cs_avail_out (ds_strm s) -> 0 <= RefDeflStored2.sleft s ->
  0 <= cs_avail_in (ds_strm s) -> 0 <= RefDeflStored2.slen s.
Proof.
  intros s H L A. unfold RefDeflStored2.slen, RefDeflStored2.sL1.
  destruct (Z.ltb_spec (RefDeflStored2.sleft s + cs_avail_in (ds_strm s)) MAX_STORED) as [M|M].
  - rewrite wrap32_small by (unfold MAX_STORED in M; lia).
    match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
  - match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; unfold MAX_STORED in *; lia.
Qed.

 
Lemma hdr4_ss : forall s1 len, ds_strstart (RefDeflStored2.hdr4 s1 len) = ds_strstart s1.
Proof. intros. reflexivity. Qed.
Lemma hdr4_bs : forall s1 len, ds_block_start (RefDeflStored2.hdr4 s1 len) = ds_block_start s1.
Proof. intros. reflexivity. Qed.
Lemma hdr4_strm : forall s1 len, ds_strm (RefDeflStored2.hdr4 s1 len) = ds_strm s1.
Proof. intros. reflexivity. Qed.
Lemma aw_ss : forall s L, ds_strstart (RefDeflStored2.awpost s L) = ds_strstart s.
Proof. intros. reflexivity. Qed.
Lemma aw_bs : forall s L, ds_block_start (RefDeflStored2.awpost s L) = ds_block_start s + L.
Proof. intros. reflexivity. Qed.
Lemma aw_ai : forall s L, cs_avail_in (ds_strm (RefDeflStored2.awpost s L)) = cs_avail_in (ds_strm s).
Proof. intros. reflexivity. Qed.
Lemma sst_ss : forall s st, ds_strstart (set_strm s st) = ds_strstart s.
Proof. intros. reflexivity. Qed.
Lemma sst_bs : forall s st, ds_block_start (set_strm s st) = ds_block_start s.
Proof. intros. reflexivity. Qed.



Lemma tripA_fields : forall s, RefDeflStored2.hdrb s <= cs_avail_out (ds_strm s) -> 0 <= RefDeflStored2.sleft s ->
  0 <= cs_avail_in (ds_strm s) ->
  let L := if negb (RefDeflStored2.sleft s =? 0) then RefDeflStored3.sL s else 0 in
  ds_strstart (RefDeflStored3.tripA s) = ds_strstart s
  /\ ds_block_start (RefDeflStored3.tripA s) = ds_block_start s + L
  /\ (RefDeflStored2.slen s - L = 0 -> cs_avail_in (ds_strm (RefDeflStored3.tripA s)) = cs_avail_in (ds_strm s)).
Proof.
  intros s H SL A0. cbv zeta. pose proof (sleft_le s SL A0) as LE. pose proof (slen_nonneg s H SL A0) as SLN.
  unfold RefDeflStored3.tripA. cbv zeta.
  pose proof (DeflateInvKeep.ep_tr_stored_block s None 0 0) as E1.
  remember (tr_stored_block s None 0 0) as s1 eqn:Es1. clear Es1.
  pose proof (DeflateInvKeep.ep_strstart _ _ E1) as S1. pose proof (DeflateInvKeep.ep_block_start _ _ E1) as B1.
  pose proof (DeflateInvKeep.ep_strm _ _ E1) as M1. clear E1.
  pose proof (hdr4_ss s1 (RefDeflStored2.slen s)) as S2. pose proof (hdr4_bs s1 (RefDeflStored2.slen s)) as B2.
  pose proof (hdr4_strm s1 (RefDeflStored2.slen s)) as M2.
  remember (RefDeflStored2.hdr4 s1 (RefDeflStored2.slen s)) as s2 eqn:Es2. clear Es2.
  pose proof (flush_pending_keeps s2) as (_ & AI3 & _ & _ & _ & _ & _ & S3 & _).
  pose proof (fp_block_start s2) as B3.
  remember (flush_pending s2) as s3 eqn:Es3. clear Es3.
  assert (AIs3 : cs_avail_in (ds_strm s3) = cs_avail_in (ds_strm s)) by (rewrite AI3, M2, M1; reflexivity).
  assert (Ss3 : ds_strstart s3 = ds_strstart s) by (rewrite S3, S2, S1; reflexivity).
  assert (Bs3 : ds_block_start s3 = ds_block_start s) by (rewrite B3, B2, B1; reflexivity).
  clear AI3 S3 B3 S2 B2 M2 S1 B1 M1.
  destruct (Z.eqb_spec (RefDeflStored2.sleft s) 0) as [LZ|LZ]; cbn [negb]; cbv beta iota.
  - destruct (Z.eqb_spec (RefDeflStored2.slen s) 0) as [N0|N0]; cbn [negb]; cbv beta iota.
    + split; [exact Ss3|]. split; [lia|]. intros _. exact AIs3.
    + destruct (DeflInvStored.rbpost_shape s3 (RefDeflStored2.slen s) ltac:(rewrite AIs3; lia))
        as (st' & ER & _). rewrite ER, sst_ss, sst_bs.
      split; [exact Ss3|]. split; [lia|]. intros X. lia.
  - pose proof (aw_ss s3 (RefDeflStored3.sL s)) as Sa. pose proof (aw_bs s3 (RefDeflStored3.sL s)) as Ba.
    pose proof (aw_ai s3 (RefDeflStored3.sL s)) as Aa.
    remember (RefDeflStored2.awpost s3 (RefDeflStored3.sL s)) as s4 eqn:Es4. clear Es4.
    destruct (Z.eqb_spec (RefDeflStored2.slen s - RefDeflStored3.sL s) 0) as [N0|N0]; cbn [negb]; cbv beta iota.
    + split; [rewrite Sa; exact Ss3|]. split; [rewrite Ba, Bs3; reflexivity|]. intros _. rewrite Aa. exact AIs3.
    + assert (LL : RefDeflStored3.sL s = RefDeflStored2.sleft s /\ RefDeflStored2.sleft s <= RefDeflStored2.slen s).
      { unfold RefDeflStored3.sL in *. destruct (Z.ltb_spec (RefDeflStored2.slen s) (RefDeflStored2.sleft s)); lia. }
      destruct LL as [LL GE].
      destruct (DeflInvStored.rbpost_shape s4 (RefDeflStored2.slen s - RefDeflStored3.sL s)
                  ltac:(rewrite Aa, AIs3, LL; lia)) as (st' & ER & _).
      rewrite ER, sst_ss, sst_bs.
      split; [rewrite Sa; exact Ss3|]. split; [rewrite Ba, Bs3; reflexivity|]. intros X. exfalso. exact (N0 X).
Qed.

 
Lemma upd_big_f : forall s, ds_bi_valid (RefDeflStored6.upd_big s) = ds_bi_valid s /\ ds_strm (RefDeflStored6.upd_big s) = ds_strm s.
Proof. intros. split; reflexivity. Qed.
Lemma upd_cp_f : forall s u, ds_bi_valid (RefDeflStored6.upd_cp s u) = ds_bi_valid s /\ ds_strm (RefDeflStored6.upd_cp s u) = ds_strm s.
Proof. intros. split; reflexivity. Qed.
Lemma upd_slide_f : forall s, ds_bi_valid (RefDeflStored6.upd_slide s) = ds_bi_valid s
  /\ ds_strm (RefDeflStored6.upd_slide s) = ds_strm s.
Proof.
  intros s. unfold RefDeflStored6.upd_slide. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity.
Qed.
Lemma upd_used_f : forall s u, ds_bi_valid (RefDeflStored9.upd_used s u) = ds_bi_valid s
  /\ ds_strm (RefDeflStored9.upd_used s u) = ds_strm s.
Proof.
  intros s u. unfold RefDeflStored9.upd_used. destruct (_ <=? u); [exact (upd_big_f s)|].
  destruct (upd_cp_f (if ds_window_size s - ds_strstart s <=? u then RefDeflStored6.upd_slide s else s) u) as [A B].
  rewrite A, B. destruct (_ <=? u); [exact (upd_slide_f s) | split; reflexivity].
Qed.
Lemma sbs_f : forall s v, ds_bi_valid (set_block_start s v) = ds_bi_valid s /\ ds_strm (set_block_start s v) = ds_strm s
  /\ ds_strstart (set_block_start s v) = ds_strstart s /\ ds_block_start (set_block_start s v) = v.
Proof. intros. repeat split; reflexivity. Qed.

Lemma hw_fields : forall s,
  ds_strstart (RefDeflStored6.hwpost s) = ds_strstart s /\ ds_block_start (RefDeflStored6.hwpost s) = ds_block_start s
  /\ ds_strm (RefDeflStored6.hwpost s) = ds_strm s /\ ds_bi_valid (RefDeflStored6.hwpost s) = ds_bi_valid s
  /\ ds_bi_buf (RefDeflStored6.hwpost s) = ds_bi_buf s /\ ds_pending (RefDeflStored6.hwpost s) = ds_pending s
  /\ ds_pending_buf_size (RefDeflStored6.hwpost s) = ds_pending_buf_size s /\ ds_w_size (RefDeflStored6.hwpost s) = ds_w_size s.
Proof. intros s. unfold RefDeflStored6.hwpost. destruct (_ <? _); repeat split; reflexivity. Qed.

Lemma used_fields : forall ain0 s,
  ds_bi_valid (RefDeflStored9.used_post ain0 s) = ds_bi_valid s
  /\ ds_strm (RefDeflStored9.used_post ain0 s) = ds_strm s
  /\ RefDeflStored2.sleft (RefDeflStored9.used_post ain0 s)
     = (if RefDeflStored6.sused ain0 s =? 0 then RefDeflStored2.sleft s else 0).
Proof.
  intros ain0 s. unfold RefDeflStored9.used_post. cbv zeta. unfold RefDeflStored2.sleft.
  destruct (Z.eqb_spec (RefDeflStored6.sused ain0 s) 0) as [U0|U0]; cbn [negb].
  - destruct (hw_fields s) as (A & B & C & D & _). rewrite A, B, C, D. repeat split; reflexivity.
  - lazymatch goal with |- context [RefDeflStored6.hwpost ?X] => destruct (hw_fields X) as (A & B & C & D & _) end.
    rewrite A, B, C, D.
    destruct (sbs_f (RefDeflStored9.upd_used s (RefDeflStored6.sused ain0 s))
                    (ds_strstart (RefDeflStored9.upd_used s (RefDeflStored6.sused ain0 s)))) as (E & F & G & H).
    rewrite E, F, G, H. destruct (upd_used_f s (RefDeflStored6.sused ain0 s)) as [I J]. rewrite I, J.
    repeat split; try reflexivity; lia.
Qed.

 
Lemma rbw_ss : forall x n, ds_strstart (RefDeflStored9.rbw x n) = ds_strstart x + n.
Proof. intros. reflexivity. Qed.
Lemma rbw_bs : forall x n, ds_block_start (RefDeflStored9.rbw x n) = ds_block_start x.
Proof. intros. reflexivity. Qed.
Lemma rbw_bv : forall x n, ds_bi_valid (RefDeflStored9.rbw x n) = ds_bi_valid x.
Proof. intros. reflexivity. Qed.
Lemma slide2_f : forall x,
  ds_strstart (RefDeflStored7.slide2 x) = ds_strstart x - ds_w_size x
  /\ ds_block_start (RefDeflStored7.slide2 x) = ds_block_start x - ds_w_size x
  /\ ds_bi_valid (RefDeflStored7.slide2 x) = ds_bi_valid x /\ ds_strm (RefDeflStored7.slide2 x) = ds_strm x.
Proof.
  intros x. unfold RefDeflStored7.slide2. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
Qed.

Lemma mid_fields : forall s,
  ds_bi_valid (RefDeflStored9.mid_post s) = ds_bi_valid s
  /\ RefDeflStored2.sleft (RefDeflStored9.mid_post s) = RefDeflStored2.sleft s + RefDeflStored9.mid_n s.
Proof.
  intros s. unfold RefDeflStored2.sleft.
  assert (S2 : ds_bi_valid (RefDeflStored9.mid_s2 s) = ds_bi_valid s
               /\ ds_strstart (RefDeflStored9.mid_s2 s) - ds_block_start (RefDeflStored9.mid_s2 s)
                  = ds_strstart s - ds_block_start s).
  { unfold RefDeflStored9.mid_s2. destruct (RefDeflStored9.mid_c s); [| split; reflexivity].
    destruct (slide2_f s) as (A & B & C & _). rewrite A, B, C. split; [reflexivity | lia]. }
  destruct S2 as [V2 L2].
  unfold RefDeflStored9.mid_post.
  destruct (Z.eqb_spec (RefDeflStored9.mid_n s) 0) as [N0|N0]; cbn [negb].
  - rewrite N0. split; [exact V2 | lia].
  - rewrite rbw_bv, rbw_ss, rbw_bs. split; [exact V2 | lia].
Qed.

Lemma sbs_fields : forall s v, ds_bi_valid (set_block_start s v) = ds_bi_valid s /\ ds_pending (set_block_start s v) = ds_pending s
  /\ ds_strm (set_block_start s v) = ds_strm s.
Proof. intros. repeat split; reflexivity. Qed.

 
Lemma fin_emit_eq : forall flush h, RefDeflStored9.fin_emit flush h =
  flush_pending (set_block_start (tr_stored_block h (Some (ds_block_start h)) (RefDeflStored8.tlen h) (RefDeflStored8.tlast flush h))
    (ds_block_start (tr_stored_block h (Some (ds_block_start h)) (RefDeflStored8.tlen h) (RefDeflStored8.tlast flush h))
     + RefDeflStored8.tlen h)).
Proof. intros. reflexivity. Qed.

 
Lemma emit_core : forall (h s2 : deflate_state) (len v : Z), 0 <= ds_bi_valid h -> ds_bi_valid s2 = 0 ->
  ds_bi_valid h + 35 + 8 * len <= 8 * ds_pending s2 -> ds_pending s2 <= 7 + len -> 0 <= len <= 65535 ->
  ds_strm s2 = ds_strm h ->
  0 < cs_avail_out (ds_strm (flush_pending (set_block_start s2 v))) ->
  ds_bi_valid h + 43 + 8 * len <= 8 * cs_avail_out (ds_strm h).
Proof.
  intros h s2 len v BH B0 V1 P2 TL M1 R.
  destruct (sbs_fields s2 v) as (XB & XP & XM).
  assert (P0 : 0 <= ds_pending s2) by lia.
  rewrite (fp_ao (set_block_start s2 v) ltac:(rewrite XB; exact B0) ltac:(rewrite XP; lia)) in R.
  unfold RefFlushPend1.fp_len in R. rewrite XM, M1, XP in R.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm h)) (ds_pending s2)) as [LT|GE]; lia.
Qed.

Lemma emit_ao : forall flush h, 0 <= ds_bi_valid h <= 16 -> 0 <= ds_bi_buf h < 2 ^ 16 -> ds_pending h = 0 ->
  0 <= RefDeflStored8.tlen h <= 65535 ->
  0 < cs_avail_out (ds_strm (RefDeflStored9.fin_emit flush h)) ->
  ds_bi_valid h + 43 + 8 * RefDeflStored8.tlen h <= 8 * cs_avail_out (ds_strm h).
Proof.
  intros flush h BV BB P TL R. rewrite fin_emit_eq in R.
  assert (LA : 0 <= RefDeflStored8.tlast flush h <= 1) by (unfold RefDeflStored8.tlast; destruct (_ && _ && _); lia).
  destruct (DeflInvBits.tr_stored_block_bits h (Some (ds_block_start h)) (RefDeflStored8.tlen h) (RefDeflStored8.tlast flush h)
              (DeflInvBits.MkBITS h BV BB ltac:(lia)) LA ltac:(lia)) as (_ & (V1 & _) & B0 & (P1 & P2)).
  unfold DeflInvBits.bvol in V1. rewrite P in V1, P1, P2.
  pose proof (DeflateInvKeep.ep_strm _ _ (DeflateInvKeep.ep_tr_stored_block h (Some (ds_block_start h)) (RefDeflStored8.tlen h)
                (RefDeflStored8.tlast flush h))) as M1.
  exact (emit_core h _ (RefDeflStored8.tlen h) _ ltac:(lia) B0 ltac:(lia) ltac:(lia) TL M1 R).
Qed.



Lemma crux : forall a d L A n bv tlen flush,
  0 <= a -> 0 <= L -> 0 <= n <= A -> 0 <= bv <= 16 -> 8 * d <= bv + 42 < 8 * d + 8 -> 0 <= flush <= 5 -> flush <> 4 ->
  (0 < A - n -> 32768 <= L + n) ->
  (flush <> 0 -> ~ (A = 0 /\ L = 0)) ->
  (a < d \/ (Z.min (a - d) (Z.min (L + A) 65535) < 32768
             /\ ((Z.min (a - d) (Z.min (L + A) 65535) = 0 /\ flush <> 4) \/ flush = 0
                 \/ ~ (L <= Z.min (a - d) (Z.min (L + A) 65535) /\ Z.min (a - d) (Z.min (L + A) 65535) - L = A)))) ->
  tlen = Z.min (L + n) (65536 - d) ->
  (bv + 43 + 8 * tlen <= 8 * a
   \/ (L + n < 32768 /\ ~ ((L + n <> 0 \/ flush = 4) /\ flush <> 0 /\ A - n = 0 /\ L + n <= 65536 - d))) ->
  A - n = 0 /\ flush = 0.
Proof.
  intros a d L A n bv tlen flush Ha HL Hn Hbv Hd Hf Hf4 MF BD EX TL EM.
  assert (D5 : 5 <= d <= 7) by (clear - Hbv Hd; lia).
  destruct (Z.eq_dec (A - n) 0) as [N0|N0].
  - destruct (Z.eq_dec flush 0) as [F0|F0]; [split; assumption|]. exfalso.
    destruct EM as [EM|(T1 & T2)].
    + subst tlen. destruct EX as [EX|(S1 & S2)]; [lia|].
      destruct S2 as [(S0 & _)|[S2|S2]]; [| exact (F0 S2)|]; [apply (BD F0); lia|].
      apply S2. lia.
    + apply T2. split; [| split; [exact F0| split; [exact N0| lia]]]. left. intros Z0. apply (BD F0). lia.
  - exfalso. pose proof (MF ltac:(lia)) as W.
    destruct EM as [EM|(T1 & _)]; [| lia].
    subst tlen. destruct EX as [EX|(S1 & S2)]; lia.
Qed.

 
Lemma hdrb_b : forall s, 8 * RefDeflStored2.hdrb s <= ds_bi_valid s + 42 < 8 * RefDeflStored2.hdrb s + 8.
Proof.
  intros s. unfold RefDeflStored2.hdrb. change (2 ^ 3) with 8.
  pose proof (Z.div_mod (ds_bi_valid s + 42) 8 ltac:(discriminate)) as E.
  pose proof (Z.mod_pos_bound (ds_bi_valid s + 42) 8 ltac:(lia)) as M. lia.
Qed.

Lemma min_eq : forall a b, MIN a b = Z.min a b.
Proof. intros a b. unfold MIN. destruct (Z.ltb_spec b a); lia. Qed.

Lemma slen_eq : forall s, 0 <= RefDeflStored2.sleft s -> 0 <= cs_avail_in (ds_strm s) ->
  RefDeflStored2.slen s
  = Z.min (cs_avail_out (ds_strm s) - RefDeflStored2.hdrb s) (Z.min (RefDeflStored2.sleft s + cs_avail_in (ds_strm s)) 65535).
Proof.
  intros s L A. unfold RefDeflStored2.slen, RefDeflStored2.sL1, MAX_STORED.
  destruct (Z.ltb_spec (RefDeflStored2.sleft s + cs_avail_in (ds_strm s)) 65535) as [M|M];
    [rewrite wrap32_small by lia|];
    match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
Qed.

Lemma sbrk_prop : forall flush s, RefDeflStored2.sbrk flush 32768 s = true ->
  RefDeflStored2.slen s < 32768
  /\ ((RefDeflStored2.slen s = 0 /\ flush <> 4) \/ flush = 0
      \/ ~ (RefDeflStored2.sleft s <= RefDeflStored2.slen s /\ RefDeflStored2.slen s - RefDeflStored2.sleft s
                                                                = cs_avail_in (ds_strm s))).
Proof.
  intros flush s H. unfold RefDeflStored2.sbrk, RefDeflStored2.sall in H.
  apply andb_true_iff in H as [H1 H2]. apply Z.ltb_lt in H1. split; [exact H1|].
  apply orb_true_iff in H2 as [H2|H2]; [apply orb_true_iff in H2 as [H2|H2]|].
  - left. apply andb_true_iff in H2 as [A B]. apply Z.eqb_eq in A. apply negb_true_iff, Z.eqb_neq in B.
    split; [exact A | exact B].
  - right; left. apply Z.eqb_eq in H2. exact H2.
  - right; right. apply negb_true_iff in H2. intros [A B].
    apply andb_false_iff in H2 as [H2|H2]; [apply Z.leb_gt in H2; lia | apply Z.eqb_neq in H2; lia].
Qed.

Lemma thave_eq : forall h, ds_pending_buf_size h = 65536 -> 0 <= ds_bi_valid h <= 16 ->
  RefDeflStored8.thave h = 65536 - RefDeflStored2.hdrb h.
Proof.
  intros h P B. pose proof (hdrb_b h). unfold RefDeflStored8.thave. rewrite min_eq, P. unfold MAX_STORED. lia.
Qed.

Lemma tlen_eq : forall h, ds_pending_buf_size h = 65536 -> 0 <= ds_bi_valid h <= 16 ->
  RefDeflStored8.tlen h = Z.min (RefDeflStored8.tleft h) (65536 - RefDeflStored2.hdrb h).
Proof. intros h P B. unfold RefDeflStored8.tlen. rewrite min_eq, (thave_eq h P B). reflexivity. Qed.

Lemma tc_false : forall flush h, ds_pending_buf_size h = 65536 -> ds_w_size h = 32768 -> 0 <= ds_bi_valid h <= 16 ->
  RefDeflStored8.tcond1 h || RefDeflStored8.tcond2 flush h = false ->
  RefDeflStored8.tleft h < 32768
  /\ ~ ((RefDeflStored8.tleft h <> 0 \/ flush = 4) /\ flush <> 0 /\ cs_avail_in (ds_strm h) = 0
        /\ RefDeflStored8.tleft h <= 65536 - RefDeflStored2.hdrb h).
Proof.
  intros flush h P W B T. pose proof (hdrb_b h) as HB. apply orb_false_iff in T as [T1 T2].
  unfold RefDeflStored8.tcond1, RefDeflStored8.tmb in T1. rewrite min_eq, (thave_eq h P B), W in T1.
  apply Z.leb_gt in T1. split; [lia|].
  unfold RefDeflStored8.tcond2 in T2. rewrite (thave_eq h P B) in T2.
  intros (A & C & D & E).
  assert (X1 : negb (RefDeflStored8.tleft h =? 0) || (flush =? Z_FINISH) = true).
  { apply orb_true_iff. destruct A as [A|A]; [left; apply negb_true_iff, Z.eqb_neq; exact A | right; apply Z.eqb_eq; exact A]. }
  assert (X2 : negb (flush =? Z_NO_FLUSH) = true) by (apply negb_true_iff, Z.eqb_neq; exact C).
  assert (X3 : (cs_avail_in (ds_strm h) =? 0) = true) by (apply Z.eqb_eq; exact D).
  assert (X4 : (RefDeflStored8.tleft h <=? 65536 - RefDeflStored2.hdrb h) = true) by (apply Z.leb_le; exact E).
  rewrite X1, X2, X3, X4 in T2. discriminate T2.
Qed.

Section Stored.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  #[local] Notation DSR0 := (DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

  Lemma dsr0_facts : forall s, DSR0 s ->
    0 <= ds_block_start s <= ds_strstart s /\ ds_strstart s < 2 ^ 32 /\ 0 <= cs_avail_out (ds_strm s)
    /\ 0 <= cs_avail_in (ds_strm s) /\ 0 <= ds_bi_valid s <= 16 /\ 0 <= ds_bi_buf s < 2 ^ 16 /\ ds_pending s = 0.
  Proof.
    intros s D. destruct (DeflInvStored.dsr0_wf ws hs PBL ILEN OCAP tot0 s D) as (_ & BS & SS & AO).
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS.
    pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ DS) as I. pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ DS) as C.
    split; [exact BS|]. split; [exact SS|]. split; [exact AO|]. split; [exact (DeflateInv.dc_ai _ _ _ _ C)|].
    split; [exact (DeflateInv.di_bv _ _ _ _ I)|]. split; [exact (DeflateInv.di_bb _ _ _ _ I)|].
    exact (DeflInvStored.sr_pend _ _ _ _ _ _ _ D).
  Qed.

   
  Lemma sloop_exit : forall flush mb fuel s, DSR0 s -> flush <> Z_FINISH -> cs_avail_out (ds_strm s) < Z.of_nat fuel ->
    cs_avail_out (ds_strm (fst (deflate_stored_loop fuel s flush mb))) < RefDeflStored2.hdrb (fst (deflate_stored_loop fuel s flush mb))
    \/ RefDeflStored2.sbrk flush mb (fst (deflate_stored_loop fuel s flush mb)) = true.
  Proof.
    intros flush mb fuel. induction fuel as [|f IH]; intros s D NF AF.
    - destruct (dsr0_facts s D) as (_ & _ & A0 & _). cbn [Z.of_nat] in AF. lia.
    - destruct (dsr0_facts s D) as (BS & SS & A0 & _).
      rewrite (RefDeflStored3.loopA_model flush mb f s NF BS SS).
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H|H]; cbv beta iota; [left; exact H|].
      destruct (RefDeflStored2.sbrk flush mb s) eqn:SB; cbv beta iota; [right; exact SB|].
      rewrite DeflInvStored.tripA_eqG.
      destruct (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H ltac:(lia)) as (_ & D' & A' & _).
      apply IH; [exact D' | exact NF | rewrite Nat2Z.inj_succ in AF; lia].
  Qed.

   
  Definition SINV (ain0 : Z) (s : deflate_state) : Prop :=
    cs_avail_in (ds_strm s) = ain0 \/ RefDeflStored2.sleft s = 0.

  Lemma sloop_sinv : forall flush mb fuel ain0 s, DSR0 s -> flush <> Z_FINISH -> cs_avail_out (ds_strm s) < Z.of_nat fuel ->
    SINV ain0 s -> SINV ain0 (fst (deflate_stored_loop fuel s flush mb)).
  Proof.
    intros flush mb fuel. induction fuel as [|f IH]; intros ain0 s D NF AF I.
    - destruct (dsr0_facts s D) as (_ & _ & A0 & _). cbn [Z.of_nat] in AF. lia.
    - destruct (dsr0_facts s D) as (BS & SS & A0 & AI0 & _).
      rewrite (RefDeflStored3.loopA_model flush mb f s NF BS SS).
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H|H]; cbv beta iota; [exact I|].
      destruct (RefDeflStored2.sbrk flush mb s) eqn:SB; cbv beta iota; [exact I|].
      assert (SL0 : 0 <= RefDeflStored2.sleft s) by (unfold RefDeflStored2.sleft; lia).
      destruct (tripA_fields s H SL0 AI0) as (TS & TB & TA). cbv zeta in TB, TA.
      assert (I' : SINV ain0 (RefDeflStored3.tripA s)).
      { unfold SINV in *. unfold RefDeflStored2.sleft in *.
        destruct (Z.eqb_spec (ds_strstart s - ds_block_start s) 0) as [Z0|NZ]; cbn [negb] in TB, TA.
        - right. rewrite TS, TB. lia.
        - destruct (Z.eqb_spec (RefDeflStored2.slen s - RefDeflStored3.sL s) 0) as [E0|E0].
          + left. destruct I as [I|I]; [rewrite (TA E0); exact I | exfalso; lia].
          + right. rewrite TS, TB. unfold RefDeflStored3.sL, RefDeflStored2.sleft in *.
            destruct (Z.ltb_spec (RefDeflStored2.slen s) (ds_strstart s - ds_block_start s)); lia. }
      rewrite DeflInvStored.tripA_eqG in I' |- *.
      destruct (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H ltac:(lia)) as (_ & D' & A' & _).
      apply IH; [exact D' | exact NF | rewrite Nat2Z.inj_succ in AF; lia | exact I'].
  Qed.

   
  Lemma mid_full_l : forall s, DSR0 s -> 0 < cs_avail_in (ds_strm (RefDeflStored9.mid_post s)) ->
    ws <= RefDeflStored2.sleft s + RefDeflStored9.mid_n s.
  Proof.
    intros s D HAI.
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & _ & _ & AIP & _ & AI3 & MNR & MN0).
    destruct (mid_fields s) as (_ & SLm).
    destruct (dsr0_facts s D) as ((BS0 & BS1) & SS & _).
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS.
    pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ DS) as C. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ DS) as I.
    pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS) as EW.
    pose proof (DeflateInv.cf_wsz _ C) as WSZ. pose proof (DeflateInv.di_sl _ _ _ _ I) as SL.
    pose proof (DeflateInv.di_look _ _ _ _ I) as LK.
    rewrite AI3 in HAI.
    destruct (Z.eq_dec (RefDeflStored9.mid_n s) 0) as [N0|N0].
    { destruct (MN0 N0) as [A0|LT]; [lia | unfold RefDeflStored2.sleft in SLm |- *; lia]. }
    assert (MS : ds_strm (RefDeflStored9.mid_s2 s) = ds_strm s).
    { unfold RefDeflStored9.mid_s2. destruct (RefDeflStored9.mid_c s); [exact (proj2 (proj2 (proj2 (slide2_f s)))) | reflexivity]. }
    assert (MN : RefDeflStored9.mid_n s = (if cs_avail_in (ds_strm s) <? RefDeflStored9.mid_hv2 s then cs_avail_in (ds_strm s)
                                           else RefDeflStored9.mid_hv2 s))
      by (unfold RefDeflStored9.mid_n; rewrite MS; reflexivity).
    rewrite MN in HAI |- *. revert HAI.
    destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (RefDeflStored9.mid_hv2 s)) as [L|L]; intros HAI; [lia|].
    unfold RefDeflStored9.mid_hv2 in *. unfold RefDeflStored2.sleft.
    destruct (RefDeflStored9.mid_c s) eqn:MC; [unfold RefDeflStored9.mid_hv in *; lia|].
    unfold RefDeflStored9.mid_c in MC. unfold RefDeflStored9.mid_hv in *.
    rewrite (proj2 (Z.ltb_lt (ds_window_size s - ds_strstart s) (cs_avail_in (ds_strm s))) ltac:(lia)) in MC.
    cbn [andb] in MC. apply Z.leb_gt in MC. lia.
  Qed.
End Stored.



Lemma stored_nmprog : forall ws hs PBL ILEN OCAP tot0 s flush,
  DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0 s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
  0 <= flush <= 5 -> flush <> Z_FINISH -> snd (deflate_stored s flush) = need_more ->
  cs_avail_out (ds_strm (fst (deflate_stored s flush))) = 0
  \/ (cs_avail_in (ds_strm (fst (deflate_stored s flush))) = 0 /\ flush = Z_NO_FLUSH).
Proof.
  intros ws hs PBL ILEN OCAP tot0 s flush D W LB F NF NM.
  assert (F4 : flush <> 4) by exact NF.
  destruct (dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (BS0 & SS0 & AO0 & AI0 & BV0 & BB0 & P0).
  pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS0.
  pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ DS0) as C0. pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ DS0) as CL0.
  pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS0) as EW0. pose proof (DeflInvStored.st_pbl _ _ _ _ _ _ _ DS0) as EP0.
  pose proof (DeflateInv.cf_pbs _ C0) as PBS0.
  pose proof (DeflateInv.dc_in _ _ _ _ CL0) as IN0. pose proof (DeflateInv.dc_ni _ _ _ _ CL0) as NI0.
  pose proof (DeflateInv.dc_ilen32 _ _ _ _ CL0) as IL0.
  assert (WS : ws = 32768) by lia. assert (PB : PBL = 65536) by lia.
  unfold deflate_stored in NM |- *. cbv zeta in NM |- *.
  assert (MB : wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)) = 32768) by (rewrite PBS0, LB, W; reflexivity).
  rewrite MB in NM |- *.
  remember (Z.to_nat (cs_avail_out (ds_strm s) + 1)) as fuel eqn:EF.
  assert (AF : cs_avail_out (ds_strm s) < Z.of_nat fuel) by (subst fuel; rewrite Z2Nat.id by lia; lia).
  destruct (DeflInvStored.sloopA_run ws hs PBL ILEN OCAP tot0 flush 32768 fuel s D NF AF) as [_ LP].
  pose proof (sloop_exit ws hs PBL ILEN OCAP tot0 flush 32768 fuel s D NF AF) as EX.
  pose proof (sloop_sinv ws hs PBL ILEN OCAP tot0 flush 32768 fuel (cs_avail_in (ds_strm s)) s D NF AF (or_introl eq_refl)) as SI.
  destruct (deflate_stored_loop fuel s flush 32768) as [sl last]. cbn [fst] in EX, SI.
  destruct LP as (Dl & EL0 & AIl & AOl & _). subst last.
  cbv beta iota zeta in NM |- *.
  rewrite RefDeflStored9.ds_used_eq in NM |- *.
  change (negb (0 =? 0)) with false in NM |- *. cbv beta iota in NM |- *.
  destruct (dsr0_facts ws hs PBL ILEN OCAP tot0 sl Dl) as ((BSl & BSl') & SSl & AOl0 & AIl0 & BVl & BBl & Pl).
  pose proof (DeflateInv.dc_in _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ Dl))) as INl.
  destruct (DeflInvStored.sused_run ws hs PBL ILEN OCAP tot0 (cs_avail_in (ds_strm s)) sl Dl ltac:(lia) AIl ltac:(lia))
    as (_ & Du & _).
  destruct (used_fields (cs_avail_in (ds_strm s)) sl) as (BVu & Mu & SLu).
  assert (SLu' : RefDeflStored2.sleft (RefDeflStored9.used_post (cs_avail_in (ds_strm s)) sl) = RefDeflStored2.sleft sl).
  { rewrite SLu. unfold RefDeflStored6.sused. rewrite wrap32_small by lia.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sl)) 0) as [E|E]; [reflexivity|].
    unfold SINV in SI. destruct SI as [SI|SI]; [lia | rewrite SI; reflexivity]. }
  set (su := RefDeflStored9.used_post (cs_avail_in (ds_strm s)) sl) in *. clearbody su. clear SLu.
  revert NM.
  destruct (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm su) =? 0)
            && (ds_strstart su =? ds_block_start su)) eqn:BD; intros NM; [cbn in NM; discriminate NM|].
  assert (BD' : flush <> 0 -> ~ (cs_avail_in (ds_strm sl) = 0 /\ RefDeflStored2.sleft sl = 0)).
  { intros F0 [A L]. rewrite (proj2 (Z.eqb_neq flush Z_NO_FLUSH) F0), (proj2 (Z.eqb_neq flush Z_FINISH) NF) in BD.
    rewrite Mu, A in BD. unfold RefDeflStored2.sleft in SLu', L.
    rewrite (proj2 (Z.eqb_eq (ds_strstart su) (ds_block_start su)) ltac:(lia)) in BD. discriminate BD. }
  destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 su Du) as (_ & D3 & HV & HV2 & AIP & AO3 & AI3 & MNR & MN0).
  rewrite (RefDeflStored9.mid_eq flush su HV HV2 AIP) in NM |- *.
  destruct (mid_fields su) as (BVm & SLm).
  pose proof (mid_full_l ws hs PBL ILEN OCAP tot0 su Du) as MF.
  set (n := RefDeflStored9.mid_n su) in *. clearbody n.
  set (m := RefDeflStored9.mid_post su) in *. clearbody m.
  destruct (DeflInvStored.sfin_run ws hs PBL ILEN OCAP tot0 flush m D3 F) as (_ & SP & FP).
  destruct (dsr0_facts ws hs PBL ILEN OCAP tot0 m D3) as ((BSm & BSm') & SSm & AOm & AIm & BVm0 & BBm & Pm).
  pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D3) as DS3.
  pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS3) as EW3. pose proof (DeflInvStored.st_pbl _ _ _ _ _ _ _ DS3) as EP3.
  pose proof (DeflateInv.cf_pbs _ (DeflInvStored.st_cfg _ _ _ _ _ _ _ DS3)) as PBS3.
  destruct (hw_fields m) as (HS & HB & HM & HBV & HBB & HP & HPB & HW).
  rewrite (RefDeflStored9.ds_fin_eq flush m ltac:(rewrite HB, HS; lia) ltac:(rewrite HS; lia)) in NM, FP, SP |- *.
  set (h := RefDeflStored6.hwpost m) in *. clearbody h.
  assert (Hpbs : ds_pending_buf_size h = 65536) by (clear - HPB EP3 PBS3 PB Pm; lia).
  assert (Hw : ds_w_size h = 32768) by (clear - HW EW3 WS W; lia).
  assert (Hbv : 0 <= ds_bi_valid h <= 16) by (clear - HBV BVm0 BVm BVu; lia).
  assert (Hd : RefDeflStored2.hdrb h = RefDeflStored2.hdrb sl) by (unfold RefDeflStored2.hdrb; rewrite HBV, BVm, BVu; reflexivity).
  assert (Ha : cs_avail_out (ds_strm h) = cs_avail_out (ds_strm sl)) by (rewrite HM, AO3, Mu; reflexivity).
  assert (Hai : cs_avail_in (ds_strm h) = cs_avail_in (ds_strm sl) - n) by (rewrite HM, AI3, Mu; reflexivity).
  assert (Hl : RefDeflStored8.tleft h = RefDeflStored2.sleft sl + n).
  { unfold RefDeflStored8.tleft. rewrite HS, HB. unfold RefDeflStored2.sleft in SLm, SLu' |- *. clear - SLm SLu'; lia. }
  assert (HMF : 0 < cs_avail_in (ds_strm sl) - n -> 32768 <= RefDeflStored2.sleft sl + n).
  { intros X. rewrite <- SLu'. rewrite <- WS. apply MF. rewrite AI3, Mu. exact X. }
  assert (HN : 0 <= n <= cs_avail_in (ds_strm sl)) by (rewrite Mu in MNR; exact MNR).
  pose proof (hdrb_b sl) as HDB.
  assert (HL0 : 0 <= RefDeflStored2.sleft sl) by (unfold RefDeflStored2.sleft; lia).
  assert (HEX : cs_avail_out (ds_strm sl) < RefDeflStored2.hdrb sl
                \/ (Z.min (cs_avail_out (ds_strm sl) - RefDeflStored2.hdrb sl)
                          (Z.min (RefDeflStored2.sleft sl + cs_avail_in (ds_strm sl)) 65535) < 32768
                    /\ ((Z.min (cs_avail_out (ds_strm sl) - RefDeflStored2.hdrb sl)
                               (Z.min (RefDeflStored2.sleft sl + cs_avail_in (ds_strm sl)) 65535) = 0 /\ flush <> 4)
                        \/ flush = 0
                        \/ ~ (RefDeflStored2.sleft sl <= Z.min (cs_avail_out (ds_strm sl) - RefDeflStored2.hdrb sl)
                                                            (Z.min (RefDeflStored2.sleft sl + cs_avail_in (ds_strm sl)) 65535)
                              /\ Z.min (cs_avail_out (ds_strm sl) - RefDeflStored2.hdrb sl)
                                       (Z.min (RefDeflStored2.sleft sl + cs_avail_in (ds_strm sl)) 65535)
                                 - RefDeflStored2.sleft sl = cs_avail_in (ds_strm sl))))).
  { destruct EX as [EX|EX]; [left; exact EX | right].
    rewrite <- (slen_eq sl HL0 AIl0). exact (sbrk_prop flush sl EX). }
  clear EX.
  destruct (RefDeflStored8.tcond1 h || RefDeflStored8.tcond2 flush h) eqn:TC; cbv beta iota in NM, FP, SP |- *; cbn [fst].
  -  
    unfold DeflInvStored.FINPROG in FP. destruct FP as (EAI & _ & _).
    unfold DeflInvStored.SPOST in SP. cbv beta in SP. destruct SP as (DSs' & _ & _).
    pose proof (DeflateInv.dc_ao _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ DSs')) as AOs'.
    destruct (Z.eq_dec (cs_avail_out (ds_strm (RefDeflStored9.fin_emit flush h))) 0) as [Z0|NZ]; [left; exact Z0|]. right.
    assert (TL : 0 <= RefDeflStored8.tlen h <= 65535).
    { rewrite (tlen_eq h Hpbs Hbv). pose proof (hdrb_b h) as HDh. clear - Hl HL0 HN HDh Hbv. lia. }
    pose proof (emit_ao flush h Hbv ltac:(clear - HBB BBm; lia) ltac:(clear - HP Pm; lia) TL ltac:(clear - NZ AOs'; lia))
      as EM.
    rewrite (tlen_eq h Hpbs Hbv), Hl, Hd, Ha, HBV, BVm, BVu in EM.
    destruct (crux (cs_avail_out (ds_strm sl)) (RefDeflStored2.hdrb sl) (RefDeflStored2.sleft sl) (cs_avail_in (ds_strm sl)) n
                (ds_bi_valid sl) (Z.min (RefDeflStored2.sleft sl + n) (65536 - RefDeflStored2.hdrb sl)) flush
                AOl0 HL0 HN BVl HDB F F4 HMF BD' HEX eq_refl (or_introl EM)) as [A0 F0].
    split; [rewrite EAI, AI3, Mu; clear - A0; lia | exact F0].
  -  
    unfold DeflInvStored.FINPROG in FP. destruct FP as (EAI & _ & _).
    destruct (Z.eq_dec (cs_avail_out (ds_strm h)) 0) as [Z0|NZ]; [left; exact Z0|]. right.
    destruct (tc_false flush h Hpbs Hw Hbv TC) as [T1 T2]. rewrite Hl in T1. rewrite Hl, Hai, Hd in T2.
    destruct (crux (cs_avail_out (ds_strm sl)) (RefDeflStored2.hdrb sl) (RefDeflStored2.sleft sl) (cs_avail_in (ds_strm sl)) n
                (ds_bi_valid sl) (Z.min (RefDeflStored2.sleft sl + n) (65536 - RefDeflStored2.hdrb sl)) flush
                AOl0 HL0 HN BVl HDB F F4 HMF BD' HEX eq_refl (or_intror (conj T1 T2))) as [A0 F0].
    split; [rewrite Hai; clear - A0; lia | exact F0].
Qed.

Section Blk.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  #[local] Notation dcore := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).
  #[local] Notation ZB := (DeflInvCore.ZB ws hs PBL ILEN OCAP tot0).
  #[local] Notation BLK flush := (flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH \/ flush = Z_BLOCK).

   
  Lemma nm_room_stored : forall s flush s1, ZB s -> ds_status s = BUSY_STATE -> BLK flush -> ds_level s = 0 ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    deflate_stored s flush = (s1, need_more) -> cs_avail_out (ds_strm s1) = 0.
  Proof.
    intros s flush s1 ZS SB B L0 W LB DS. pose proof ZS as (D & P0 & PO0).
    assert (FR : 0 <= flush <= 5 /\ flush <> Z_FINISH /\ flush <> Z_NO_FLUSH)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK, Z_FINISH, Z_NO_FLUSH in *;
          destruct B as [->|[->|[->| ->]]]; repeat split; lia).
    destruct FR as (F & NF & N0).
    pose proof (stored_nmprog ws hs PBL ILEN OCAP tot0 s flush
                  (DeflInvCore.dcore_dsr0 ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) W LB F NF
                  ltac:(rewrite DS; reflexivity)) as H.
    rewrite DS in H. cbn [fst] in H. destruct H as [H|[_ H]]; [exact H | exfalso; exact (N0 H)].
  Qed.

   
  Lemma nm_room_lz : forall s flush s1, ZB s -> ds_status s = BUSY_STATE -> BLK flush -> ds_level s <> 0 ->
    run_compress_func s flush = (s1, need_more) -> cs_avail_out (ds_strm s1) = 0.
  Proof.
    intros s flush s1 Z SB B L0 RC. pose proof Z as (D & P0 & PO0).
    pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
    assert (NF0 : flush <> Z_NO_FLUSH)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK, Z_NO_FLUSH in *; destruct B as [->|[->|[->| ->]]]; lia).
    assert (NMP : forall s', DeflInvFast.NMPROG flush s' -> cs_avail_out (ds_strm s') = 0)
      by (intros s' [A|[_ F]]; [exact A | exfalso; exact (NF0 F)]).
    unfold run_compress_func in RC. rewrite (proj2 (Z.eqb_neq _ _) L0) in RC.
    destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [SG2|SG2].
    { destruct (DeflInvHuff.huff_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR SG2) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. unfold DeflInvFast.BPOST in BP. cbv zeta beta iota in BP.
      destruct BP as (_ & _ & _ & NM). exact (NMP s1 NM). }
    destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [SG3|SG3].
    { destruct (DeflInvRle.rle_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR SG3) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. unfold DeflInvFast.BPOST in BP. cbv zeta beta iota in BP.
      destruct BP as (_ & _ & _ & NM). exact (NMP s1 NM). }
    assert (LZS : DeflateInv.lz_strat s) by (split; assumption).
    destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
    { destruct (DeflInvFast.fast_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR ltac:(lia) LZS) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. unfold DeflInvFast.BPOST in BP. cbv zeta beta iota in BP.
      destruct BP as (_ & _ & _ & NM). exact (NMP s1 NM). }
    { destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  flush s DR ltac:(lia) LZS) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. unfold DeflInvFast.BPOST in BP. cbv zeta beta iota in BP.
      destruct BP as (_ & _ & _ & NM). exact (NMP s1 NM). }
  Qed.

  Lemma nm_room : forall s flush s1, ZB s -> ds_status s = BUSY_STATE -> BLK flush ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    run_compress_func s flush = (s1, need_more) -> cs_avail_out (ds_strm s1) = 0.
  Proof.
    intros s flush s1 Z SB B W LB RC. destruct (Z.eq_dec (ds_level s) 0) as [L0|L0].
    - unfold run_compress_func in RC. rewrite L0 in RC. cbn [Z.eqb] in RC.
      exact (nm_room_stored s flush s1 Z SB B L0 W LB RC).
    - exact (nm_room_lz s flush s1 Z SB B L0 RC).
  Qed.

  Lemma bd_ai : forall s flush s1, ZB s -> ds_status s = BUSY_STATE -> BLK flush ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    run_compress_func s flush = (s1, block_done) -> cs_avail_in (ds_strm s1) = 0.
  Proof.
    intros s flush s1 ZS SB B W LB RC. pose proof ZS as (D & _ & _).
    assert (F5 : 0 <= flush <= 5)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in B; destruct B as [->|[->|[->| ->]]]; lia).
    assert (HLW : PBL <= 4 * ws).
    { pose proof (DeflInvCore.co_pbl _ _ _ _ _ _ _ D) as E1. pose proof (DeflInvCore.co_ws _ _ _ _ _ _ _ D) as E2.
      clear - E1 E2 W LB. lia. }
    destruct (DeflMuCf.cfunc_mu ws hs PBL ILEN OCAP tot0 HPBL HLW flush F5 s ZS SB) as [_ BD].
    rewrite RC in BD. exact (proj2 (BD eq_refl)).
  Qed.

  

  Lemma blocks_room : forall s flush, ZB s -> ds_status s = BUSY_STATE -> BLK flush ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 < cs_avail_out (ds_strm (fst (blocks_body s flush))) ->
    snd (blocks_body s flush) = None /\ ds_pending (fst (blocks_body s flush)) = 0
    /\ cs_avail_in (ds_strm (fst (blocks_body s flush))) = 0 /\ ds_last_flush (fst (blocks_body s flush)) = ds_last_flush s.
  Proof.
    intros s flush Z SB B W LB R.
    assert (F5 : 0 <= flush < 16 /\ flush <= 5)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK in B; destruct B as [->|[->|[->| ->]]]; lia).
    destruct F5 as [F16 F5].
    destruct (DeflInvCore.blocks_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                flush F16 s Z SB F5) as [_ BI].
    destruct (DeflInvCore.cfunc_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                flush F16 s Z SB F5) as [_ CP].
    pose proof (DeflLfKeep.lf_rcf s flush) as LF.
    unfold blocks_body in *.
    destruct (run_compress_func s flush) as [s1 bs] eqn:RC. cbn [fst] in LF.
    destruct bs; cbn [block_state_eqb orb] in *; cbv zeta in *.
    -  
      exfalso. pose proof (nm_room s flush s1 Z SB B W LB RC) as A0.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [A|A]; cbn [fst] in R.
      + change (cs_avail_out (ds_strm (set_last_flush s1 (-1)))) with (cs_avail_out (ds_strm s1)) in R. lia.
      + exact (A A0).
    -  
      pose proof (bd_ai s flush s1 Z SB B W LB RC) as AI1.
      destruct (post_keep s1 flush) as [LK AK]. cbv zeta in LK, AK.
      lazymatch goal with |- context [flush_pending ?X] =>
        revert BI R LK AK; generalize (flush_pending X) as s2; intros s2 BI R LK AK end.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A|A].
      + exfalso. cbn [fst] in R. change (cs_avail_out (ds_strm (set_last_flush s2 (-1)))) with (cs_avail_out (ds_strm s2)) in R.
        lia.
      + cbn [fst snd] in *. cbv iota beta in BI. destruct BI as (_ & P2 & _). split; [reflexivity|]. split; [exact P2|].
        split; [rewrite AK; exact AI1 | rewrite LK; exact LF].
    -  
      exfalso. cbv iota beta in CP. unfold DeflInvCore.CPOST in CP. cbv iota beta in CP.
      repeat match type of CP with _ /\ _ => let X := fresh "X" in destruct CP as [X CP] end.
      match goal with H : flush = Z_FINISH |- _ => rewrite H in B end.
      destruct B as [E|[E|[E|E]]]; discriminate E.
    -  
      exfalso. cbv iota beta in CP. unfold DeflInvCore.CPOST in CP. cbv iota beta in CP.
      repeat match type of CP with _ /\ _ => let X := fresh "X" in destruct CP as [X CP] end.
      match goal with H : flush = Z_FINISH |- _ => rewrite H in B end.
      destruct B as [E|[E|[E|E]]]; discriminate E.
  Qed.

   
  Lemma blk_first : forall flush s, BLK flush -> dcore s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 < cs_avail_out (ds_strm s) ->
    snd (deflate_core s flush) <> Z_STREAM_ERROR -> 0 < cs_avail_out (ds_strm (fst (deflate_core s flush))) ->
    ds_pending (fst (deflate_core s flush)) = 0 /\ cs_avail_in (ds_strm (fst (deflate_core s flush))) = 0
    /\ ds_last_flush (fst (deflate_core s flush)) = flush.
  Proof.
    intros flush s B D W LB A0 NE A1.
    assert (FR : 0 <= flush < 16 /\ flush <= 5 /\ flush <> Z_FINISH /\ flush <> Z_NO_FLUSH)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK, Z_FINISH, Z_NO_FLUSH in *;
          destruct B as [->|[->|[->| ->]]]; repeat split; lia).
    destruct FR as (F16 & F5 & NF4 & NF0).
    rewrite deflate_core_front in NE, A1 |- *. unfold front_spec in NE, A1 |- *.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 flush F16 s D) as F1I.
    destruct (f1_spec s flush) as [[s' rc]|] eqn:F1; cbv beta iota in NE, A1 |- *.
    - exfalso. cbn [fst snd] in NE, A1. destruct F1I as [_ [R|R]]; [exact (NE R)|].
      unfold f1_spec in F1.
      destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)).
      { injection F1 as _ X. rewrite <- X in R. discriminate R. }
      destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)).
      { unfold err_return in F1. injection F1 as _ X. rewrite <- X in R. discriminate R. }
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [Z0|Z0]; [lia | discriminate F1].
    - destruct F1I as (_ & AO0 & SFIN).
      pose proof (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL flush F16 s D F5 AO0) as [_ F2I].
      destruct (f2_spec s flush) as [s' rc | s' | s'] eqn:F2; cbv beta iota in NE, A1 |- *.
      + cbn [fst snd] in NE, A1 |- *. destruct F2I as (_ & [RO|RB] & AZ).
        * exfalso. pose proof (AZ RO). lia.
        * subst rc. destruct (f2_buf s flush s' F2) as [SF|(P & AI & LF)]; [exfalso; exact (NF4 (SFIN SF)) |].
          split; [exact P|]. split; [exact AI | exact LF].
      + destruct F2I as (Z' & NFS' & AO' & K').
        pose proof (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s' Z' NFS') as (_ & _ & F3I).
        pose proof (f2_hdr_lf s flush s' F2) as LF'.
        destruct (f3_spec s') as [s'' [rc|]] eqn:F3; cbv beta iota in F3I, NE, A1 |- *.
        * exfalso. cbn [fst snd] in A1. destruct F3I as (_ & _ & AZ). lia.
        * destruct F3I as (Z'' & SB'' & K'').
          pose proof (DeflLfKeep.f3_lf_eq s' s'' F3) as LF''.
          unfold blocks_or_idle in NE, A1 |- *.
          assert (BC : blocks_cond s'' flush = true).
          { unfold blocks_cond. rewrite SB''. apply orb_true_iff. right. apply andb_true_iff.
            split; apply negb_true_iff; apply Z.eqb_neq; [exact NF0 | discriminate]. }
          rewrite BC in NE, A1 |- *.
          pose proof D as [_ _ _ Ews _ Epbl]. pose proof Z'' as (D'' & _ & _). pose proof D'' as [_ _ _ Ews'' _ Epbl''].
          assert (W'' : ds_w_size s'' = 32768) by (rewrite Ews'', <- Ews; exact W).
          assert (LB'' : ds_lit_bufsize s'' = 16384) by lia.
          pose proof (blocks_room s'' flush Z'' SB'' B W'' LB'') as BR.
          destruct (blocks_body s'' flush) as [s2 r] eqn:BB. cbn [fst snd] in BR.
          destruct r as [rc|]; cbv beta iota in NE, A1 |- *.
          -- exfalso. cbn [fst] in A1. destruct (BR A1) as [X _]. discriminate X.
          -- unfold core_tail in NE, A1 |- *. rewrite (proj2 (Z.eqb_neq flush Z_FINISH) NF4) in NE, A1 |- *.
             cbn [negb fst] in NE, A1 |- *.
             destruct (BR A1) as (_ & P2 & AI2 & LF2). split; [exact P2|]. split; [exact AI2|].
             rewrite LF2, LF'', LF'. reflexivity.
      + exfalso. exact (NF4 (SFIN (f2_fin_status s flush s' F2))).
  Qed.

   
  Lemma core_quiet_blk_S : forall flush s, BLK flush -> dcore s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 < cs_avail_out (ds_strm s) ->
    snd (deflate_core s flush) <> Z_STREAM_ERROR ->
    0 < cs_avail_out (ds_strm (fst (deflate_core s flush))) ->
    forall st, cs_avail_in st = cs_avail_in (ds_strm (fst (deflate_core s flush))) -> cs_out_rev st = [] ->
      0 < cs_avail_out st ->
      snd (deflate_core (set_strm (fst (deflate_core s flush)) st) flush) = Z_STREAM_ERROR
      \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm (fst (deflate_core s flush)) st) flush))) = [].
  Proof.
    intros flush s B D W LB A0 NE A1 st AIst OR AOst.
    destruct (blk_first flush s B D W LB A0 NE A1) as (P & AI & LF).
    assert (FR : 0 <= flush <= 5 /\ flush <> Z_FINISH)
      by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_BLOCK, Z_FINISH in *;
          destruct B as [->|[->|[->| ->]]]; split; lia).
    apply next_quiet; [exact (proj1 FR) | exact (proj2 FR) | exact P | exact LF | rewrite AIst; exact AI | exact OR | exact AOst].
  Qed.
End Blk.



Lemma core_quiet_blk : forall flush ws hs PBL ILEN OCAP tot0 s,
  (flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH \/ flush = Z_BLOCK) ->
  DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 512 <= PBL -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
  0 < cs_avail_out (ds_strm s) ->
  snd (deflate_core s flush) <> Z_STREAM_ERROR ->
  0 < cs_avail_out (ds_strm (fst (deflate_core s flush))) ->
  forall st, cs_avail_in st = cs_avail_in (ds_strm (fst (deflate_core s flush))) -> cs_out_rev st = [] ->
    0 < cs_avail_out st ->
    snd (deflate_core (set_strm (fst (deflate_core s flush)) st) flush) = Z_STREAM_ERROR
    \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm (fst (deflate_core s flush)) st) flush))) = [].
Proof.
  intros flush ws hs PBL ILEN OCAP tot0 s B D HP W LB.
  exact (core_quiet_blk_S ws hs PBL ILEN OCAP tot0 HP flush s B D W LB).
Qed.
