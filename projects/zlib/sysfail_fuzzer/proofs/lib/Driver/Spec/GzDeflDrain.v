(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvFast DeflInvSlow2 DeflInvHuff DeflInvRle DeflInvStored
  DeflInvMain RefDeflStored7 RefDeflStored9 GzHeader DeflateGz RefDeflateRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4
  RefDeflateHdr5 RefDeflateCore_run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
Import ListNotations.
Local Open Scope Z_scope.
 
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Lemma fp_status : forall x, ds_status (flush_pending x) = ds_status x.
Proof.
  intros x. unfold flush_pending, Trees.tr_flush_bits, Trees.bi_flush. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Section Drain.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.

  #[local] Abbreviation AO s := (cs_avail_out (ds_strm s)).
  #[local] Abbreviation AI s := (cs_avail_in (ds_strm s)).
  #[local] Abbreviation DSR0 := (DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

   
  Lemma rb_fields : forall x n r1 rx, 0 < n <= AI x -> read_buf x (RB_window (ds_strstart x)) n = (r1, rx) ->
    ds_strstart r1 = ds_strstart x /\ ds_block_start r1 = ds_block_start x /\ AI r1 = AI x - n.
  Proof.
    intros x n r1 rx Hn E. unfold read_buf in E. cbv zeta in E.
    assert (EL : (if n <? AI x then n else AI x) = n) by (destruct (Z.ltb_spec n (AI x)); lia).
    rewrite EL in E. replace (n =? 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
    injection E as E1 _. subst r1.
    split; [reflexivity|]. split; [reflexivity|].
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  Qed.

  Lemma rbw_fields : forall x n, 0 < n <= AI x ->
    ds_strstart (RefDeflStored9.rbw x n) = ds_strstart x + n /\ ds_block_start (RefDeflStored9.rbw x n) = ds_block_start x
    /\ AI (RefDeflStored9.rbw x n) = AI x - n.
  Proof.
    intros x n Hn. rewrite <- (RefDeflStored9.rbw_eq x n ltac:(lia) ltac:(lia)).
    destruct (read_buf x (RB_window (ds_strstart x)) n) as [r1 rx] eqn:ER.
    destruct (rb_fields x n r1 rx Hn ER) as (A & B & C). cbv zeta. cbn [ds_strstart ds_block_start ds_strm set_insert set_strstart].
    split; [lia|]. split; [exact B | exact C].
  Qed.

  Lemma slide2_fields : forall x,
    ds_strstart (RefDeflStored7.slide2 x) = ds_strstart x - ds_w_size x
    /\ ds_block_start (RefDeflStored7.slide2 x) = ds_block_start x - ds_w_size x
    /\ ds_strm (RefDeflStored7.slide2 x) = ds_strm x.
  Proof.
    intros x. unfold RefDeflStored7.slide2. cbv zeta.
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; reflexivity.
  Qed.

   
  Lemma mid_full : forall s, DSR0 s -> 0 < AI (RefDeflStored9.mid_post s) ->
    ws <= ds_strstart (RefDeflStored9.mid_post s) - ds_block_start (RefDeflStored9.mid_post s).
  Proof.
    intros s D HAI.
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & _ & _ & AIP & _ & AI3 & MNR & MN0).
    pose proof (DeflInvStored.dsr0_wf _ _ _ _ _ _ s D) as (_ & (BS0 & BS1) & _ & _).
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS.
    pose proof (DeflInvStored.st_cfg _ _ _ _ _ _ _ DS) as C. pose proof (DeflInvStored.st_inv _ _ _ _ _ _ _ DS) as I.
    pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS) as EW.
    pose proof (cf_wsz _ C) as WSZ. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_look _ _ _ _ I) as LK.
    destruct (Z.eq_dec (RefDeflStored9.mid_n s) 0) as [N0|N0].
    { destruct (MN0 N0) as [A0|LT]; [exfalso; rewrite AI3, N0, A0 in HAI; lia | lia]. }
    rewrite AI3 in HAI.
    unfold RefDeflStored9.mid_post.
    replace (negb (RefDeflStored9.mid_n s =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N0).
    unfold RefDeflStored9.mid_n, RefDeflStored9.mid_hv2, RefDeflStored9.mid_s2 in *.
    unfold RefDeflStored9.mid_hv in *.
    destruct (RefDeflStored9.mid_c s) eqn:MC.
    - destruct (slide2_fields s) as (S1 & S2 & S3).
      rewrite S3 in *.
      destruct (Z.ltb_spec (AI s) (ds_window_size s - ds_strstart s + ds_w_size s)) as [L|L]; [lia|].
      destruct (rbw_fields (RefDeflStored7.slide2 s) (ds_window_size s - ds_strstart s + ds_w_size s) ltac:(rewrite S3; lia)) as (R1 & R2 & _).
      rewrite R1, R2, S1, S2. lia.
    - destruct (Z.ltb_spec (AI s) (ds_window_size s - ds_strstart s)) as [L|L]; [lia|].
      unfold RefDeflStored9.mid_c, RefDeflStored9.mid_hv in MC.
      replace (ds_window_size s - ds_strstart s <? AI s) with true in MC by (symmetry; apply Z.ltb_lt; lia).
      cbn [andb] in MC. apply Z.leb_gt in MC.
      destruct (rbw_fields s (ds_window_size s - ds_strstart s) ltac:(lia)) as (R1 & R2 & _).
      rewrite R1, R2. lia.
  Qed.

   
  Lemma stored_nf : forall s, DSR0 s ->
    let '(s', bs) := deflate_stored s Z_NO_FLUSH in
    bs = need_more /\ 0 <= AO s' /\ AO s' <= AO s /\ (0 < AO s -> AO s' < AO s \/ AI s' = 0).
  Proof.
    intros s D.
    pose proof (DeflInvStored.dsr0_wf ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & _ & AO0).
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D)) as CL0.
    pose proof (dc_in _ _ _ _ CL0) as IN0. pose proof (dc_ni _ _ _ _ CL0) as NI0. pose proof (dc_ai _ _ _ _ CL0) as AI0.
    pose proof (dc_ilen32 _ _ _ _ CL0) as IL0.
    unfold deflate_stored. cbv zeta.
    destruct (DeflInvStored.sloopA_run ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s)))
                (Z.to_nat (AO s + 1)) s D ltac:(discriminate) ltac:(rewrite Z2Nat.id by lia; lia)) as [_ LP].
    destruct (deflate_stored_loop (Z.to_nat (AO s + 1)) s Z_NO_FLUSH (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))
      as [s1 last].
    destruct LP as (D1 & EL & AI1 & AO1 & SAME). subst last.
    pose proof (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D1)) as CL1.
    pose proof (dc_in _ _ _ _ CL1) as IN1. pose proof (dc_ni _ _ _ _ CL1) as NI1.
    rewrite !Z.eqb_refl. cbn [negb andb].
    rewrite RefDeflStored9.ds_used_eq.
    destruct (DeflInvStored.sused_run ws hs PBL ILEN OCAP tot0 (AI s) s1 D1 ltac:(lia) AI1 ltac:(lia)) as (_ & D2 & E2).
    set (s2 := RefDeflStored9.used_post (AI s) s1) in *.
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 s2 D2) as (_ & D3 & HV & HV2 & AIP & AO3 & _ & _ & _).
    rewrite (RefDeflStored9.mid_eq Z_NO_FLUSH s2 HV HV2 AIP).
    destruct (DeflInvStored.sfin_run ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH (RefDeflStored9.mid_post s2) D3 ltac:(unfold Z_NO_FLUSH; lia))
      as (_ & SP & FP).
    pose proof (mid_full s2 D2) as MF.
    set (m := RefDeflStored9.mid_post s2) in *.
    revert SP FP. destruct (deflate_stored_fin m Z_NO_FLUSH) as [s' bs]. intros SP FP.
    unfold DeflInvStored.SPOST in SP. destruct SP as (DS' & _ & SR).
    unfold DeflInvStored.FINPROG in FP. destruct FP as (EAI & AOm & FPD).
    pose proof (dc_ao _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ DS')) as AO'.
    assert (Em : AO m = AO s1) by (rewrite AO3, E2; reflexivity).
    split.
    { destruct bs; [reflexivity | | |]; exfalso.
      - destruct SR as (_ & NF & _). exact (NF eq_refl).
      - cbv [Z_NO_FLUSH Z_FINISH] in SR. discriminate SR.
      - destruct SR as (_ & F). cbv [Z_NO_FLUSH Z_FINISH] in F. discriminate F. }
    split; [exact AO'|]. split; [lia|].
    intros HP. destruct SAME as [ES|LT]; [| left; lia].
    assert (Es1 : AO s1 = AO s) by (rewrite ES; reflexivity).
    destruct (Z.eq_dec (AI m) 0) as [Z0|NZ]; [right; rewrite EAI; exact Z0|].
    left. pose proof (MF ltac:(pose proof (dc_ai _ _ _ _ (DeflInvStored.st_call _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ D3))); lia)) as W.
    destruct FPD as [X | (_ & LTW & _)]; [| exfalso; lia].
    pose proof (X ltac:(lia)). lia.
  Qed.

   
  Lemma cfunc_nf : forall s, DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 s -> ds_status s = BUSY_STATE ->
    let '(s1, bs) := run_compress_func s Z_NO_FLUSH in
    bs = need_more /\ (AO s1 = 0 \/ AI s1 = 0 \/ AO s1 < AO s).
  Proof.
    intros s Z SB. pose proof Z as (D & P0 & PO0).
    pose proof (DeflInvCore.co_cfg _ _ _ _ _ _ _ D) as C. pose proof (cf_level _ C) as LV.
    pose proof (dc_ao _ _ _ _ (DeflInvCore.co_call _ _ _ _ _ _ _ D)) as AOD.
    unfold run_compress_func.
    destruct (Z.eqb_spec (ds_level s) 0) as [L0|L0].
    - pose proof (DeflInvCore.dcore_dsr0 ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      pose proof (stored_nf s DR) as SN. destruct (deflate_stored s Z_NO_FLUSH) as [s1 bs].
      destruct SN as (-> & NN & LE & PR). split; [reflexivity|].
      destruct (Z.eq_dec (AO s) 0) as [A0|A0]; [left; lia|].
      destruct (PR ltac:(lia)) as [X|X]; [right; right; exact X | right; left; exact X].
    - pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
      assert (BP : forall s1 bs, DeflInvFast.BPOST ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH s s1 bs ->
                     bs = need_more /\ (AO s1 = 0 \/ AI s1 = 0 \/ AO s1 < AO s)).
      { intros s1 bs (_ & _ & _ & R). destruct bs.
        - split; [reflexivity|]. destruct R as [A|[A _]]; [left; exact A | right; left; exact A].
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

   
  Lemma f2_buf : forall s s2, f2_spec s Z_NO_FLUSH = F2Ret s2 Z_BUF_ERROR -> AI s2 = 0 \/ ds_status s = FINISH_STATE.
  Proof.
    intros s s2 E. revert E. unfold f2_spec. cbv zeta.
    destruct (negb (ds_pending (set_last_flush s Z_NO_FLUSH) =? 0)).
    - destruct (AO (flush_pending (set_last_flush s Z_NO_FLUSH)) =? 0).
      + intros E. injection E as _ X. cbv [Z_OK Z_BUF_ERROR] in X. discriminate X.
      + cbv beta iota.
        destruct (ds_status (flush_pending (set_last_flush s Z_NO_FLUSH)) =? FINISH_STATE) eqn:ES.
        * intros _. right. rewrite fp_status in ES. apply Z.eqb_eq in ES. exact ES.
        * cbn [andb]. destruct (ds_status (flush_pending (set_last_flush s Z_NO_FLUSH)) =? FINISH_STATE); intros E; discriminate E.
    - destruct ((AI (set_last_flush s Z_NO_FLUSH) =? 0) && (RANK Z_NO_FLUSH <=? RANK (ds_last_flush s)) && negb (Z_NO_FLUSH =? Z_FINISH)) eqn:EB.
      + cbv beta iota. intros E. injection E as E1. subst s2. left.
        apply andb_prop in EB as [EB _]. apply andb_prop in EB as [EB _]. apply Z.eqb_eq in EB. exact EB.
      + cbv beta iota.
        destruct (ds_status (set_last_flush s Z_NO_FLUSH) =? FINISH_STATE) eqn:ES.
        * intros _. right. apply Z.eqb_eq in ES. exact ES.
        * cbn [andb]. intros E. discriminate E.
  Qed.

   
  Lemma core_nf : forall s, DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 0 < AO s ->
    snd (deflate_core s Z_NO_FLUSH) <> Z_STREAM_ERROR ->
    AO (fst (deflate_core s Z_NO_FLUSH)) < AO s \/ AI (fst (deflate_core s Z_NO_FLUSH)) = 0.
  Proof.
    intros s D A0 NE. assert (HF : 0 <= Z_NO_FLUSH < 16) by (cbv [Z_NO_FLUSH]; lia).
    rewrite deflate_core_front in *. unfold front_spec in *.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 Z_NO_FLUSH HF s D) as F1.
    revert NE. destruct (f1_spec s Z_NO_FLUSH) as [[s1 rc1]|] eqn:E1; cbn [fst snd]; intros NE.
    { exfalso. unfold f1_spec in E1.
      destruct (deflateStateCheck s || (Z_BLOCK <? Z_NO_FLUSH) || (Z_NO_FLUSH <? 0)).
      { injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct ((ds_status s =? FINISH_STATE) && negb (Z_NO_FLUSH =? Z_FINISH)).
      { unfold err_return in E1. injection E1 as _ X. subst rc1. exact (NE eq_refl). }
      destruct (Z.eqb_spec (AO s) 0) as [Z0|Z0]; [lia | discriminate E1]. }
    destruct F1 as (F5 & A0' & SFF).
    destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_NO_FLUSH HF s D F5 A0') as [_ P2].
    pose proof (f2_buf s) as FB.
    revert NE. destruct (f2_spec s Z_NO_FLUSH) as [s2 rc2 | s2 | s2] eqn:E2; cbn [fst snd]; intros NE.
    - destruct P2 as (D2 & [R|R] & RA).
      + left. rewrite (RA R). lia.
      + subst rc2. destruct (FB s2 eq_refl) as [X|X]; [right; exact X|].
        exfalso. pose proof (SFF X) as Y. cbv [Z_NO_FLUSH Z_FINISH] in Y. discriminate Y.
    - destruct P2 as (Z2 & NF2 & A2 & K2).
      destruct (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s2 Z2 NF2) as (_ & _ & P3).
      revert NE. destruct (f3_spec s2) as [s3 [rc3|]] eqn:E3; cbn [fst snd]; intros NE.
      + destruct P3 as (_ & _ & A3). left. rewrite A3. lia.
      + destruct P3 as (Z3 & SB3 & K3).
        unfold blocks_or_idle in *. revert NE. destruct (blocks_cond s3 Z_NO_FLUSH) eqn:BC; cbn [fst snd]; intros NE.
        * unfold blocks_body in *. pose proof (cfunc_nf s3 Z3 SB3) as CF.
          revert NE. destruct (run_compress_func s3 Z_NO_FLUSH) as [s0 bs]. destruct CF as (-> & PR).
          cbn [block_state_eqb orb]. cbv zeta.
          destruct (AO s0 =? 0) eqn:EA; cbn [fst snd]; intros NE.
          -- left. apply Z.eqb_eq in EA. cbn [ds_strm set_last_flush]. rewrite EA. lia.
          -- unfold DeflInvCore.F2K in K2, K3. destruct PR as [X|[X|X]]; [left; lia | right; exact X | left; lia].
        * cbv [Z_NO_FLUSH Z.eqb] in NE |- *. cbn [fst snd] in NE |- *.
          unfold blocks_cond in BC. right.
          destruct (Z.eqb_spec (AI s3) 0) as [X|X]; [exact X | exfalso; cbn [negb orb] in BC; discriminate BC].
    - destruct P2 as (Z2 & SF2 & AI2 & A2 & K2).
      exfalso. destruct (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_NO_FLUSH HF s D F5 A0') as [_ P2'].
      rewrite E2 in P2'.  
      clear P2'. revert E2. unfold f2_spec. cbv zeta.
      destruct (negb (ds_pending (set_last_flush s Z_NO_FLUSH) =? 0)).
      + destruct (AO (flush_pending (set_last_flush s Z_NO_FLUSH)) =? 0); [intros E; discriminate E|].
        cbv beta iota. destruct (ds_status (flush_pending (set_last_flush s Z_NO_FLUSH)) =? FINISH_STATE) eqn:ES.
        * intros _. rewrite fp_status in ES. apply Z.eqb_eq in ES. pose proof (SFF ES) as Y. cbv [Z_NO_FLUSH Z_FINISH] in Y. discriminate Y.
        * cbn [andb]. intros E; discriminate E.
      + destruct ((AI (set_last_flush s Z_NO_FLUSH) =? 0) && (RANK Z_NO_FLUSH <=? RANK (ds_last_flush s)) && negb (Z_NO_FLUSH =? Z_FINISH)).
        * cbv beta iota. intros E; discriminate E.
        * cbv beta iota. destruct (ds_status (set_last_flush s Z_NO_FLUSH) =? FINISH_STATE) eqn:ES.
          -- intros _. apply Z.eqb_eq in ES. pose proof (SFF ES) as Y. cbv [Z_NO_FLUSH Z_FINISH] in Y. discriminate Y.
          -- cbn [andb]. intros E; discriminate E.
  Qed.
End Drain.



Theorem deflate_gm_nf_drain : forall (z : zstrm) (ds : deflate_state) (inp : list Z) (ao : Z),
  GzDinvFacts.gz_dinv z ds -> ds_gzhead ds = 0 -> RefDeflateRel.zcall_ok (mkZCall inp ao z) -> 0 < ao ->
  zr_rc (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_NO_FLUSH)) <> Z_STREAM_ERROR ->
  zlength (zr_output (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_NO_FLUSH))) = 0 ->
  zr_consumed (snd (DeflateGz.deflate_gm GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_NO_FLUSH)) = zlength inp.
Proof.
  intros z ds inp ao (DI0 & LB & AD & _) G0 ZC A0 NE NO.
  destruct (GzDinvFacts.DI_status ds DI0) as (N1 & N2 & N3 & N4).
  rewrite (ZdDeflGzU.deflate_gm_null GzHeader.gz_header_zero ds (mkZCall inp ao z) Z_NO_FLUSH G0 N1 N2 N3 N4) in NE, NO |- *.
  cbn [snd] in NE, NO |- *. unfold zret_of_cs in NE, NO |- *. cbn [zr_rc zr_output zr_consumed] in NE, NO |- *.
  set (s := set_strm ds (cstrm_of_call (mkZCall inp ao z))) in *.
  assert (HF : 0 <= Z_NO_FLUSH < 16) by (cbv [Z_NO_FLUSH]; lia).
  pose proof (DeflInvCore.dcore_entry (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z)
                ds (mkZCall inp ao z) DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  fold s in D.
  pose proof (core_nf (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z) LB s D
                ltac:(exact A0) NE) as PR.
  destruct (DeflInvCore.core_inv (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inp) ao (zs_total_out z)
              DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds LB Z_NO_FLUSH HF s D) as (_ & D1 & _).
  pose proof (DeflInvCore.co_call _ _ _ _ _ _ _ D1) as CL1.
  pose proof (dc_out _ _ _ _ CL1) as OUT1. pose proof (dc_in _ _ _ _ CL1) as IN1.
  rewrite GzDinvFacts.zlength_cs_output in NO.
  destruct PR as [LT | Z0]; [exfalso; cbn [s set_strm ds_strm cstrm_of_call cs_avail_out zc_avail_out] in LT; lia | lia].
Qed.
