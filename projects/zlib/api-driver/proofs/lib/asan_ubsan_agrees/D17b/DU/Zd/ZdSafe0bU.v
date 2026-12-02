(*              (Part D, F0b,           ): the deflate run instance's SAFE at a covered call, part B: the block
   function's SAFE at X4g from the five arm bridges (stored: DeflStored6u_C; fast:        's DeflFast6u_B; slow:
   DeflInst6u; huff / rle: ZdSafeHuffU / ZdSafeRleU), the block_done stage (DeflInvCore.bd_inv), the trailer, and the
   assembly into        's DeflInst6x.SAFEG6x at the run state (safe0_of). Covered calls as in ZdSafe0aU, plus no RANK
   case (       's RANK branch covers it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  RefDeflateTrl1 RefDeflMidOk RefDeflateRel DeflateInv DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflStored6u_C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafeHuffU ZdSafeRleU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdSafe0aU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DWF_of_dcfg : forall s, dcfg s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1_free.DWF s.
Proof.
  intros s C AO. pose proof (dcfg_sizes s C) as (Sw & Sh & Sl & Shl).
  constructor; [exact (cf_wl _ C) | exact (cf_pl _ C) | exact (cf_hl _ C) | exact (cf_bl _ C) | lia | lia | lia | exact AO].
Qed.

(* the stage lemmas take a state X of their own (ZB: dcore with nothing pending, so gzhead 0 by dcfg); every section
   lemma takes every section variable *)
Set Default Proof Using "All".
Section S.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
Hypothesis HPBL : 512 <= PBL.
Hypothesis HOCAP : OCAP < 2 ^ 31.
Variable f : Z.
Hypothesis Hf : 0 <= f <= 5.

Lemma Hf16 : 0 <= f < 16. Proof. lia. Qed.

(** the block function's SAFE, by strategy, from the run invariant *)
Lemma csafe_of : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE ->
  strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x DeflInst6x.RLS6x X f.
Proof.
  intros X (D & P0 & PO0) SB.
  pose proof D as [C I CL Ews Ehs Epbl].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL X D) as BB.
  assert (DW : DeflSlow6_1_free.DWF X) by (apply DWF_of_dcfg; [exact C | lia]).
  assert (W0 : 0 <= ds_wrap X).
  { destruct (Z_lt_le_dec (ds_wrap X) 0) as [L|L]; [| exact L].
    exfalso. pose proof (proj1 (di_negwrap _ _ _ _ I L)) as E. rewrite SB in E. discriminate E. }
  assert (RW : RbWrap6u.rb_wrap (ds_wrap X)) by (unfold RbWrap6u.rb_wrap; lia).
  unfold strat_safe.
  destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv beta iota.
  - split; [exact DW|].
    exact (DeflStored6u_C.stored_safe6u_of_dsr0 _ _ _ _ _ _ X f (dcore_dsr0 _ _ _ _ _ _ X D P0 PO0 SB L0) Hf
             ltac:(lia)).
  - pose proof (dcore_drun _ _ _ _ _ _ X D P0 PO0 SB L0) as DR.
    destruct (Z.eqb_spec (ds_strategy X) Z_HUFFMAN_ONLY) as [SH|SH]; cbv beta iota.
    + split; [exact DW|]. exact (ZdSafeHuffU.huff_safe6u_of_drun _ _ _ _ _ _ HPBL f X DR SH Ews Ehs).
    + destruct (Z.eqb_spec (ds_strategy X) Z_RLE) as [SR|SR]; cbv beta iota.
      * split; [exact DW|]. exact (ZdSafeRleU.rle_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR SR Ews Ehs).
      * assert (LZ : lz_strat X) by (split; assumption).
        destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv beta iota.
        -- split; [exact DW|].
           exact (DeflFast6u_B.fast_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
        -- split; [exact DW|].
           exact (DeflInst6u.slow_safe6u_of_drun _ _ _ _ _ _ HPBL f Hf X DR ltac:(lia) LZ RW Ews Ehs).
Qed.

(** the block_done stage: Defl6h_M.bd_stg is DeflInvCore.bd_inv's state *)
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

(** the trailer: Defl6h_M.trl_stg and the flush after it, at a FINISH_STATE state with nothing pending *)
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
(*         the block function's SAFE is a parameter, so U (csafe_of) and P (ZdSafe0bP) share this proof *)
Variable CSAFE : deflate_state -> Z -> Prop.
Hypothesis CS : forall X, ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> CSAFE X f.

Lemma P17 : PBL <= 2 ^ 17.
Proof. exact (pbl17 ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666). Qed.

(** the front of dsafe6h and the five clauses after it, at the run state (unit-d,            no P0IG; the header and
    X4g clauses are asked past the entry flush, G3) *)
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
  { (* the block function *)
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
    split; [clear - NF4 NF0; unfold Z_FINISH, Z_NO_FLUSH in *; lia|].   (*           (G09 speed,     ): f <> 0 /\ f <> 4 *)
    split; [intros F1; exact (B1 F1)|].
    split; [intros F1 F5; exact (B2 F1 F5)|].
    split; [exact FP6|]. split; [exact AO6|].
    intros _. rewrite LK5. lia. }
  split.
  { (* the trailer *)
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

(** the hcase branch is empty at gzhead 0: no header status but GZIP, and GZIP needs a record for hcase *)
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
Hypothesis RK : rank_err Y f = false.

(**        's SAFEG6x at the run state *)
Theorem safeg_Y : forall gzh, DeflInst6x.SAFEG6x gzh Y f.
Proof.
  intros gzh. pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (dsafe6h_Y ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666
                (strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x DeflInst6x.RLS6x)
                (csafe_of ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf)) as DS.
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  unfold DeflInst6x.SAFEG6x, Defl6x_T.SAFEGx.
  split; [apply DWF_of_dcfg; [exact CY | lia]|].
  split.
  - intros (HS & HG). exfalso. unfold Defl6x_G.hstat in HS.
    pose proof (statusY ws hs PBL ILEN OCAP tot0 HPBL HOCAP f Hf Y DY AO AI NI F666) as ST.
    assert (E : ds_status Y = GZIP_STATE)
      by (unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in *; lia).
    exact (HG E (cf_gzhead _ CY)).
  - intros _. unfold Defl6u_E8M.dsafe6uh. split; [exact DS|]. split; [lia | exact RK].
Qed.

End BU.

(** F0b's SAFE at the call: the run state of a DI state at gzhead 0 and a covered call *)
Theorem safe0_of : forall (s0 : deflate_state) (zc : ZCall) (f : Z) (gzh : GzHeader.gz_header),
  DI s0 -> zcall_ok zc -> DeflInvCore.DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) -> 512 <= ds_lit_bufsize s0 * 4 ->
  0 <= f <= 5 -> 0 < zc_avail_out zc < 2 ^ 31 -> zlength (zc_input zc) < 2 ^ 31 ->
  (ds_status s0 = FINISH_STATE -> f = Z_FINISH /\ zc_input zc = []) ->
  rank_err (set_strm s0 (cstrm_of_call zc)) f = false ->
  DeflInst6x.SAFEG6x gzh (set_strm s0 (cstrm_of_call zc)) f.
Proof.
  intros s0 zc f gzh DI0 ZC AD HP Hf AOc ILc F6 RK.
  pose proof (dcore_entry (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc))
                (zc_avail_out zc) (zs_total_out (zc_strm zc)) s0 zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                eq_refl) as D.
  apply (safeg_Y _ _ _ _ _ _ HP (proj2 AOc) f Hf _ D); unfold cstrm_of_call;
    cbn [ds_strm ds_status ds_pending set_strm cs_avail_out cs_avail_in cs_next_in].
  - lia.
  - exact ILc.
  - reflexivity.
  - intros E. destruct (F6 E) as [F4 EI]. split; [exact F4|]. rewrite EI. reflexivity.
  - exact RK.
Qed.
