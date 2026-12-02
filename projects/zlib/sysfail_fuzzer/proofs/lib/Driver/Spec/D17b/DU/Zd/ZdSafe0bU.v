(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvMain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6u_E8M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdSafe0aU.
Import ListNotations.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Open Scope Z_scope.

Unset Lia Cache.

Set Default Proof Using "All".

Section S.

Variables (ws hs PBL ILEN OCAP tot0 : Z).

Hypothesis HPBL : 512 <= PBL.

Hypothesis HOCAP : OCAP < 2 ^ 31.

Variable f : Z.

Hypothesis Hf : 0 <= f <= 5.

Lemma Hf16 : 0 <= f < 16. Proof. lia. Qed.

Lemma bd_facts : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> ds_sym_next X = 0 ->
  ds_lookahead X = 0 -> ds_match_available X = 0 ->
  fp_pre6 PBL (bd_stg f X) /\ 0 <= cs_avail_out (ds_strm (flush_pending (bd_stg f X))) < 2 ^ 31.
Proof.
  intros X Z SB SN L0 MA.
  assert (P17 : PBL <= 2 ^ 17) by (pose proof (dcore_basics _ _ _ _ _ _ HPBL X (proj1 Z)) as BB; lia).
  destruct (bd_inv _ _ _ _ _ _ HPBL f X Z SB SN L0 MA) as (BOK & D2 & _).
  destruct BOK as (_ & _ & _ & FPS).
  revert FPS D2. unfold bd_stg, Defl6_M_free.bd_st, Z_PARTIAL_FLUSH, Z_BLOCK, Z_FULL_FLUSH. cbv zeta.
  destruct (f =? 1); [| destruct (f =? 5); cbn [negb]; [| destruct (f =? 3)]];
    intros (FP & _) D2; (split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP P17 FP)
                                | pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB; lia]).
Qed.

Lemma trl_facts : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = FINISH_STATE -> 0 < ds_wrap X ->
  fp_pre6 PBL (trl_stg X) /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X
  /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63.
Proof.
  intros X (D & P0 & PO0) SF W.
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (P17 : PBL <= 2 ^ 17) by lia.
  pose proof (proj2 (di_finlook _ _ _ _ I SF)) as SN.
  assert (NI0 : ds_status X <> INIT_STATE) by (rewrite SF; discriminate).
  assert (NG0 : ds_status X <> GZIP_STATE) by (rewrite SF; discriminate).
  assert (TR : forall cs, zlength cs <= 8 -> trl_stg X = fold_left put_byte cs X ->
    fp_pre6 PBL (trl_stg X) /\ ds_wrap (flush_pending (trl_stg X)) = ds_wrap X
    /\ 0 <= ds_pending (flush_pending (trl_stg X)) < 2 ^ 63).
  { intros cs L E. rewrite E.
    destruct (dcore_put_bytes _ _ _ _ _ _ HPBL cs X D SN NI0 NG0 ltac:(rewrite P0, PO0; pose proof (Zle_0_nat (length cs)); unfold zlength in *; lia))
      as (D1 & P1 & V1 & PO1 & SN1 & ST1 & SM1 & W1).
    cbv zeta in D1, P1, V1, PO1, SN1, ST1, SM1, W1.
    split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP P17 (dcore_fp_ok _ _ _ _ _ _ HPBL _ D1))|].
    destruct (dcore_fp _ _ _ _ _ _ HPBL _ D1 SN1 ltac:(rewrite ST1; exact NI0) ltac:(rewrite ST1; exact NG0))
      as (D2 & _ & _ & _ & _ & _ & W2 & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB2.
    split; [rewrite W2; exact W1 | lia]. }
  destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2].
  - apply (TR [cs_adler (ds_strm X); cs_adler (ds_strm X) / 2 ^ 8; cs_adler (ds_strm X) / 2 ^ 16;
               cs_adler (ds_strm X) / 2 ^ 24; cs_total_in (ds_strm X); cs_total_in (ds_strm X) / 2 ^ 8;
               cs_total_in (ds_strm X) / 2 ^ 16; cs_total_in (ds_strm X) / 2 ^ 24]); [unfold zlength; simpl length; lia|].
    unfold trl_stg. rewrite (proj2 (Z.eqb_eq _ _) W2). reflexivity.
  - apply (TR [cs_adler (ds_strm X) / 2 ^ 24; cs_adler (ds_strm X) / 2 ^ 16; cs_adler (ds_strm X) / 2 ^ 8;
               cs_adler (ds_strm X)]); [unfold zlength; simpl length; lia|].
    unfold trl_stg. rewrite (proj2 (Z.eqb_neq _ _) W2), <- (Defl6_M_free.trl_st_eq X). reflexivity.
Qed.

End S.

Section B.

Variables (ws hs PBL ILEN OCAP tot0 : Z).

Hypothesis HPBL : 512 <= PBL.

Hypothesis HOCAP : OCAP < 2 ^ 31.

Variable f : Z.

Hypothesis Hf : 0 <= f <= 5.

Variable Y : deflate_state.

Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.

Hypothesis AO : 0 < cs_avail_out (ds_strm Y).

Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.

Hypothesis NI : cs_next_in (ds_strm Y) = 0.

Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.

Variable CSAFE : deflate_state -> Z -> Prop.

Hypothesis CS : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CSAFE X f.

Lemma P17 : PBL <= 2 ^ 17.
Proof. exact (pbl17 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666). Qed.

Theorem dsafe6h_Y : dsafe6h CSAFE Y f.
Proof.
  pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  pose proof P17 as HP17.
  destruct (X3_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666)
    as (D3 & S3 & Ai3 & Ao3 & Lk3 & E3 & Z3).
  pose proof (X4_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666) as X4F.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D3) as BB3.
  unfold dsafe6h. cbv zeta. rewrite PbY.
  split; [exact (dliveh_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666)|].
  split.
  { intros P. destruct (pend_front ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 P)
      as (D2 & _ & St2 & Ai2 & Ao2 & _ & FP).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as BB2. pose proof (dcore_status_range _ _ _ _ _ _ _ D2) as SR2.
    split; [exact FP|]. split; [lia|]. split; [lia|]. split; [exact St2 | exact Ai2]. }
  split.
  { split.
    - intros G E W.
      destruct (hdr42 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 G E W) as (FP & Pd & St & _).
      split; [lia|]. split; [exact FP|]. split; [exact Pd | exact St].
    - intros G E.
      destruct (hdr57 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 G E) as (FP & Pd & St & _).
      split; [lia|]. split; [exact FP|]. split; [exact Pd | exact St]. }
  do 5 (split; [intros G; destruct (X4F G) as (D4 & _);
                pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D4) as BB4; pose proof (dcore_status_range _ _ _ _ _ _ _ D4) as SR4;
                lia|]).
  split; [intros E; rewrite Ai3; exact (proj2 (F666 E))|].
  split; [rewrite X3_wrap; lia|]. split; [exact (X3_wrap Y f)|].
  split.
  {  
    intros G BC. destruct (X4F (proj1 (proj1 G))) as (D4 & Ai4 & SB4 & Z4). pose proof (Z4 G) as ZB4.
    pose proof (bc_busy ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 (proj1 (proj1 G)) BC) as SB.
    destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f (Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB4 SB
                ltac:(lia)) as (_ & CP).
    rewrite (surjective_pairing (run_compress_func (X4g Y f) f)) in CP. cbv beta iota in CP.
    change (fst (run_compress_func (X4g Y f) f)) with (X5g Y f) in CP.
    change (snd (run_compress_func (X4g Y f) f)) with (BSg Y f) in CP.
    destruct CP as (D5 & SB5 & FL5 & R5).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D5) as BB5.
    split; [exact (CS _ ZB4 SB)|].
    split; [lia|].
    intros EBD. rewrite EBD in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & MA5 & NF4 & NF0).
    assert (ZB5 : ZB ws hs PBL ILEN OCAP tot0 (X5g Y f)) by (split; [exact D5 | split; assumption]).
    destruct (bd_inv _ _ _ _ _ _ HPBL f _ ZB5 SB5 SN5 LK5 MA5) as (BOK & _).
    destruct BOK as (B1 & B2 & _ & _).
    destruct (bd_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ ZB5 SB5 SN5 LK5 MA5) as (FP6 & AO6).
    split; [clear - NF4 NF0; unfold Z_FINISH, Z_NO_FLUSH in *; lia|].    
    split; [intros F1; exact (B1 F1)|].
    split; [intros F1 F5; exact (B2 F1 F5)|].
    split; [exact FP6|]. split; [exact AO6|].
    intros _. rewrite LK5. lia. }
  split.
  {  
    intros (G & CASE). destruct (X4F (proj1 (proj1 G))) as (D4 & Ai4 & SB4 & Z4). pose proof (Z4 G) as ZB4.
    assert (T7 : ZB ws hs PBL ILEN OCAP tot0 (X7g Y f) /\ (f = 4 -> ds_status (X7g Y f) = FINISH_STATE)).
    { unfold X7g. destruct CASE as [[BCf F0] | [BCt EBS]].
      - rewrite BCf. cbv beta iota. split; [exact ZB4|]. intros F4.
        destruct (Z.eq_dec (ds_status (X4g Y f)) FINISH_STATE) as [EF|EF]; [exact EF|].
        exfalso. unfold blocks_cond in BCf. rewrite (proj2 (Z.eqb_neq _ _) EF) in BCf.
        replace (f =? Z_NO_FLUSH) with false in BCf by (rewrite F4; reflexivity).
        cbn [negb andb] in BCf. rewrite Bool.orb_true_r in BCf. discriminate BCf.
      - rewrite BCt. cbv beta iota. pose proof (bc_busy ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666 (proj1 (proj1 G)) BCt) as SB.
        destruct (cfunc_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL f (Hf16 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf) _ ZB4 SB
                    ltac:(lia)) as (_ & CP).
        rewrite (surjective_pairing (run_compress_func (X4g Y f) f)) in CP. cbv beta iota in CP.
        change (fst (run_compress_func (X4g Y f) f)) with (X5g Y f) in CP.
        change (snd (run_compress_func (X4g Y f) f)) with (BSg Y f) in CP.
        destruct CP as (D5 & SB5 & FL5 & R5). rewrite EBS in R5. destruct R5 as (P5 & PO5 & SN5 & LK5 & F4).
        unfold X6g. rewrite EBS. change (Defl6_5_free.bst_st (X5g Y f) finish_done) with (set_status (X5g Y f) 666).
        pose proof (sst_keeps (X5g Y f) 666) as (Qs & Qp & Qpo & _).
        split; [| intros _; exact Qs].
        split; [apply dcore_set_status; [exact D5 | right; split; [reflexivity | split; assumption]]|].
        rewrite Qp, Qpo. split; assumption. }
    destruct T7 as ((D7 & P7 & PO7) & S7).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D7) as BB7.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros F4 W. pose proof (S7 F4) as SF.
    destruct (trl_facts ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf _ (conj D7 (conj P7 PO7)) SF W) as (FP & W8 & P8).
    split; [exact FP|]. split; [exact W8|]. split; [exact P8|]. split; [lia|].
    intros _. split; lia. }
  pose proof (dc_ilen _ _ _ _ CLY) as IL. pose proof (dc_ilen32 _ _ _ _ CLY) as IL32. lia.
Qed.

End B.

Lemma no_hcase0 : forall ws hs PBL ILEN OCAP tot0 Y, dcore ws hs PBL ILEN OCAP tot0 Y -> ~ Defl6x_T0.hcase Y.
Proof.
  intros ws hs PBL ILEN OCAP tot0 Y DY (HS & HG). pose proof DY as [CY IY _ _ _ _].
  pose proof (proj1 (deflateStateCheck_ok Y) (cf_check _ CY)) as S. unfold dstatus_ok in S.
  pose proof (di_live _ _ _ _ IY) as LV. unfold Defl6x_G.hstat in HS.
  assert (E : ds_status Y = GZIP_STATE) by (unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in *; lia).
  exact (HG E (cf_gzhead _ CY)).
Qed.

Section BU.

Variables (ws hs PBL ILEN OCAP tot0 : Z).

Hypothesis HPBL : 512 <= PBL.

Hypothesis HOCAP : OCAP < 2 ^ 31.

Variable f : Z.

Hypothesis Hf : 0 <= f <= 5.

Variable Y : deflate_state.

Hypothesis DY : dcore ws hs PBL ILEN OCAP tot0 Y.

Hypothesis AO : 0 < cs_avail_out (ds_strm Y).

Hypothesis AI : cs_avail_in (ds_strm Y) < 2 ^ 31.

Hypothesis NI : cs_next_in (ds_strm Y) = 0.

Hypothesis F666 : ds_status Y = FINISH_STATE -> f = Z_FINISH /\ cs_avail_in (ds_strm Y) = 0.

End BU.
