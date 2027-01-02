(*              (Part D, F0b,           ): the deflate run instance's SAFE at a covered call, part A, the front of
   Defl6h_M.dsafe6h at the run state Y: dliveh, the entry flush of pending output, the zlib / gzip header and the state
   the block function gets (X4g), from DeflInvCore's run-state invariant dcore of Y. A covered call has flush 0..5,
   0 < avail_out with OCAP < 2^31, input below 2^31, flush = FINISH and no input at FINISH_STATE (the early returns are
          's, RANK        's), and no pending bytes at INIT / GZIP (finding 4,                        ).
   unit-d (finding 4,          ,           ): pending bytes at INIT / GZIP are covered now. The entry flush goes through
   dcore_fp_any (no status premise); the header and X4g steps take G3 (dsafe6h asks them only past the entry flush)
   and get ZB at X3 from X3_facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz
  DeflateBlk Deflate RefFlushPend1 RefDeflateEnd1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5
  DeflateInv DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma slf_keeps : forall s v,
  ds_status (set_last_flush s v) = ds_status s /\ ds_pending (set_last_flush s v) = ds_pending s
  /\ ds_pending_out (set_last_flush s v) = ds_pending_out s /\ ds_strm (set_last_flush s v) = ds_strm s
  /\ ds_wrap (set_last_flush s v) = ds_wrap s /\ ds_sym_next (set_last_flush s v) = ds_sym_next s
  /\ ds_lookahead (set_last_flush s v) = ds_lookahead s /\ ds_level (set_last_flush s v) = ds_level s
  /\ ds_strategy (set_last_flush s v) = ds_strategy s.
Proof. intros s v. destruct s; repeat split; reflexivity. Qed.

Lemma sst_keeps : forall s v,
  ds_status (set_status s v) = v /\ ds_pending (set_status s v) = ds_pending s
  /\ ds_pending_out (set_status s v) = ds_pending_out s /\ ds_strm (set_status s v) = ds_strm s
  /\ ds_wrap (set_status s v) = ds_wrap s /\ ds_lookahead (set_status s v) = ds_lookahead s.
Proof. intros s v. destruct s; repeat split; reflexivity. Qed.

(** the header Defl6g_M writes at status 42 is the model's zlib header *)
Lemma zhdr_nonneg : forall s, 9 <= ds_w_bits s <= 15 -> 0 <= zhdr s.
Proof.
  intros s W. unfold zhdr. pose proof (zhdr0_range s W) as R.
  pose proof (Z.mod_pos_bound (zhdr0 s) 31 ltac:(lia)). lia.
Qed.

Lemma hdr_stg_spec : forall s, 9 <= ds_w_bits s <= 15 -> 0 <= cs_adler (ds_strm s) < 2 ^ 32 ->
  hdr_stg s = zlib_s3_spec s.
Proof.
  intros s W A. unfold hdr_stg. change (zlib_s3_spec s) with (zl_s3_raw s (zhdr s)).
  symmetry. apply zl_s3_raw_eq; [exact (zhdr_nonneg s W) | exact A].
Qed.

(** fp_ok gives Defl6_M's fp_pre6 when the output capacity is below 2^31 and PBL below 2^17 *)
Lemma fp_pre6_of_ok : forall PBL OCAP s, OCAP < 2 ^ 31 -> PBL <= 2 ^ 17 -> fp_ok PBL OCAP s -> fp_pre6 PBL s.
Proof.
  intros PBL OCAP s HO HP FP. unfold fp_ok in FP. unfold fp_pre6. cbv zeta in *.
  destruct FP as (B & Pd & Po & Pop & Ao & Out & To & _).
  pose proof (Zle_0_nat (length (cs_out_rev (ds_strm (tr_flush_bits s))))) as OL.
  split; [exact B|]. repeat split; lia.
Qed.

(* every section lemma takes every section variable, so part B calls them with one argument list *)
Set Default Proof Using "All".
Section A.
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

Lemma statusY : ds_status Y = 42 \/ ds_status Y = 57 \/ ds_status Y = 113 \/ ds_status Y = 666.
Proof.
  pose proof DY as [CY IY _ _ _ _].
  pose proof (proj1 (deflateStateCheck_ok Y) (cf_check _ CY)) as S. unfold dstatus_ok in S.
  pose proof (di_live _ _ _ _ IY) as LV. lia.
Qed.

Lemma pbl17 : PBL <= 2 ^ 17.
Proof. pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB. lia. Qed.

Lemma dliveh_Y : dliveh Y f.
Proof.
  pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (dcore_basics _ _ _ _ _ _ HPBL Y DY) as BB.
  pose proof statusY as ST.
  assert (W0 : ds_status Y <> FINISH_STATE -> 0 <= ds_wrap Y).
  { intros NF. destruct (Z_lt_le_dec (ds_wrap Y) 0) as [L|L]; [| exact L].
    exfalso. exact (NF (proj1 (di_negwrap _ _ _ _ IY L))). }
  unfold dliveh, dstat_liveh, Defl6_1_free.dstat_live.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros E; exact (proj1 (F666 E))|]. split; [intros E; exact (proj2 (F666 E))|].
  split.
  { split.
    - intros E. pose proof (di_initw _ _ _ _ IY E) as W1.
      assert (W2 : 0 <= ds_wrap Y) by (apply W0; rewrite E; unfold FINISH_STATE; lia).
      split; [lia|]. lia.
    - intros E. split; [exact (di_gz _ _ _ _ IY E)|]. exact (cf_gzhead _ CY). }
  split; [lia|]. split; [lia|]. split; [exact (cf_wbits _ CY)|]. split; [lia|].
  split; [lia|]. split; [exact NI|]. lia.
Qed.

Lemma X1_dcore : dcore ws hs PBL ILEN OCAP tot0 (X1 Y f).
Proof. exact (dcore_set_last_flush _ _ _ _ _ _ Y f DY ltac:(lia)). Qed.

(** the entry flush of pending output *)
Lemma pend_front : ds_pending Y <> 0 ->
  dcore ws hs PBL ILEN OCAP tot0 (X2 Y f)
  /\ (cs_avail_out (ds_strm (X2 Y f)) <> 0 -> ds_pending (X2 Y f) = 0 /\ ds_pending_out (X2 Y f) = 0)
  /\ ds_status (X2 Y f) = ds_status Y /\ cs_avail_in (ds_strm (X2 Y f)) = cs_avail_in (ds_strm Y)
  /\ cs_avail_out (ds_strm (X2 Y f)) <= cs_avail_out (ds_strm Y) /\ ds_lookahead (X2 Y f) = ds_lookahead Y
  /\ fp_pre6 PBL (X1 Y f).
Proof.
  intros P. pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (slf_keeps Y f) as (K1s & K1p & K1po & K1st & K1w & K1sn & K1lk & K1lv & K1sg).
  change (set_last_flush Y f) with (X1 Y f) in K1s, K1p, K1po, K1st, K1w, K1sn, K1lk, K1lv, K1sg.
  assert (SN1 : ds_sym_next (X1 Y f) = 0) by (rewrite K1sn; exact (di_pendsym _ _ _ _ IY P)).
  destruct (dcore_fp_any _ _ _ _ _ _ HPBL (X1 Y f) X1_dcore SN1)
    as (D2 & FL2 & PO2 & St2 & Lk2 & Sn2 & W2 & Lv2 & Sg2 & Ma2 & Ai2 & Ao2 & Bv2).
  change (flush_pending (X1 Y f)) with (X2 Y f) in D2, FL2, PO2, St2, Lk2, Sn2, W2, Lv2, Sg2, Ma2, Ai2, Ao2, Bv2.
  split; [exact D2|]. split; [exact FL2|]. split; [rewrite St2, K1s; reflexivity|].
  split; [rewrite Ai2, K1st; reflexivity|]. split; [rewrite K1st in Ao2; exact Ao2|].
  split; [rewrite Lk2, K1lk; reflexivity|].
  exact (fp_pre6_of_ok PBL OCAP (X1 Y f) HOCAP pbl17 (dcore_fp_ok _ _ _ _ _ _ HPBL (X1 Y f) X1_dcore)).
Qed.

Lemma X3_facts :
  dcore ws hs PBL ILEN OCAP tot0 (X3 Y f) /\ ds_status (X3 Y f) = ds_status Y
  /\ cs_avail_in (ds_strm (X3 Y f)) = cs_avail_in (ds_strm Y)
  /\ cs_avail_out (ds_strm (X3 Y f)) <= cs_avail_out (ds_strm Y) /\ ds_lookahead (X3 Y f) = ds_lookahead Y
  /\ (ds_pending Y = 0 -> ds_pending (X3 Y f) = 0 /\ ds_pending_out (X3 Y f) = 0)
  /\ (G3 Y f -> ZB ws hs PBL ILEN OCAP tot0 (X3 Y f)).
Proof.
  pose proof DY as [CY IY CLY WsY HsY PbY].
  pose proof (slf_keeps Y f) as (K1s & K1p & K1po & K1st & K1w & K1sn & K1lk & K1lv & K1sg).
  change (set_last_flush Y f) with (X1 Y f) in K1s, K1p, K1po, K1st, K1w, K1sn, K1lk, K1lv, K1sg.
  unfold G3, X3.
  destruct (Z.eqb_spec (ds_pending Y) 0) as [P0|P0]; cbv beta iota.
  - pose proof (di_po0 _ _ _ _ IY P0) as PO0.
    split; [exact X1_dcore|]. split; [exact K1s|]. split; [rewrite K1st; reflexivity|].
    split; [rewrite K1st; lia|]. split; [exact K1lk|].
    split; [intros _; rewrite K1p, K1po; split; assumption|].
    intros _. split; [exact X1_dcore|]. rewrite K1p, K1po. split; assumption.
  - destruct (pend_front P0) as (D2 & FL2 & St2 & Ai2 & Ao2 & Lk2 & _).
    split; [exact D2|]. split; [exact St2|]. split; [exact Ai2|]. split; [exact Ao2|]. split; [exact Lk2|].
    split; [intros X; exfalso; exact (P0 X)|].
    intros G. split; [exact D2 | exact (FL2 (G P0))].
Qed.

Lemma ZB3_of_P0 : ds_pending Y = 0 -> ZB ws hs PBL ILEN OCAP tot0 (X3 Y f).
Proof.
  intros P0. destruct X3_facts as (D3 & _ & _ & _ & _ & E & _). destruct (E P0) as [P3 PO3].
  split; [exact D3 | split; assumption].
Qed.

(** the zlib header (status 42, wrap <> 0) *)
Lemma hdr42 : G3 Y f -> ds_status Y = 42 -> ds_wrap Y <> 0 ->
  fp_pre6 PBL (hdr_stg (X3 Y f)) /\ 0 <= ds_pending (X4hg Y f) < 2 ^ 63 /\ ds_status (X4hg Y f) = 113
  /\ dcore ws hs PBL ILEN OCAP tot0 (X4hg Y f) /\ (ds_pending (X4hg Y f) = 0 -> ds_pending_out (X4hg Y f) = 0)
  /\ cs_avail_in (ds_strm (X4hg Y f)) = cs_avail_in (ds_strm Y).
Proof.
  intros G E W.
  destruct X3_facts as (D3 & S3 & Ai3 & _ & _ & _ & ZG3).
  pose proof (ZG3 G) as Z3.
  pose proof D3 as [C3 _ _ _ _ _]. pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D3) as BB3.
  assert (HS : hdr_stg (X3 Y f) = zlib_s3_spec (X3 Y f)) by (apply hdr_stg_spec; [exact (cf_wbits _ C3) | lia]).
  destruct (zlib_inv _ _ _ _ _ _ HPBL (X3 Y f) Z3 ltac:(rewrite S3; exact E) ltac:(rewrite X3_wrap; exact W))
    as (ZOK & D4 & St4 & PO4 & FL4 & K4).
  rewrite <- HS in D4, St4, PO4, FL4, K4.
  change (flush_pending (hdr_stg (X3 Y f))) with (X4hg Y f) in D4, St4, PO4, FL4, K4.
  destruct ZOK as [_ ZE]. unfold zlib_emit in ZE. cbv zeta in ZE. rewrite <- HS in ZE.
  destruct ZE as (FP & Pd4 & _). change (flush_pending (hdr_stg (X3 Y f))) with (X4hg Y f) in Pd4.
  split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP pbl17 FP)|].
  split; [exact Pd4|]. split; [exact St4|]. split; [exact D4|]. split; [exact PO4|].
  destruct K4 as (_ & K). rewrite K. exact Ai3.
Qed.

(** the gzip header (status 57, gzhead NULL) *)
Lemma hdr57 : G3 Y f -> ds_status Y = 57 ->
  fp_pre6 PBL (gzip_s3_spec (X3 Y f)) /\ 0 <= ds_pending (X4zg Y f) < 2 ^ 63 /\ ds_status (X4zg Y f) = 113
  /\ dcore ws hs PBL ILEN OCAP tot0 (X4zg Y f) /\ (ds_pending (X4zg Y f) = 0 -> ds_pending_out (X4zg Y f) = 0)
  /\ cs_avail_in (ds_strm (X4zg Y f)) = cs_avail_in (ds_strm Y).
Proof.
  intros G E.
  destruct X3_facts as (D3 & S3 & Ai3 & _ & _ & _ & ZG3).
  pose proof (ZG3 G) as Z3.
  destruct (gzip_inv _ _ _ _ _ _ HPBL (X3 Y f) Z3 ltac:(rewrite S3; exact E)) as (GOK & D4 & St4 & PO4 & FL4 & K4).
  change (flush_pending (gzip_s3_spec (X3 Y f))) with (X4zg Y f) in D4, St4, PO4, FL4, K4.
  destruct GOK as [_ GE]. unfold gzip_emit in GE. cbv zeta in GE.
  destruct GE as (FP & Pd4 & _). change (flush_pending (gzip_s3_spec (X3 Y f))) with (X4zg Y f) in Pd4.
  split; [exact (fp_pre6_of_ok PBL OCAP _ HOCAP pbl17 FP)|].
  split; [exact Pd4|]. split; [exact St4|]. split; [exact D4|]. split; [exact PO4|].
  destruct K4 as (_ & K). rewrite K. exact Ai3.
Qed.

(** the state the block function gets *)
Lemma X4_facts : G3 Y f ->
  dcore ws hs PBL ILEN OCAP tot0 (X4g Y f)
  /\ cs_avail_in (ds_strm (X4g Y f)) = cs_avail_in (ds_strm Y)
  /\ (ds_status (X4g Y f) = BUSY_STATE
      \/ (ds_status (X4g Y f) = FINISH_STATE /\ ds_status Y = FINISH_STATE /\ ds_lookahead (X4g Y f) = 0))
  /\ (G4h Y f -> ZB ws hs PBL ILEN OCAP tot0 (X4g Y f)).
Proof.
  intros HG3. pose proof DY as [CY IY CLY WsY HsY PbY].
  destruct X3_facts as (D3 & S3 & Ai3 & Ao3 & Lk3 & E3 & Z3).
  pose proof statusY as ST.
  unfold G4h, G4g, X4g.
  destruct (Z.eqb_spec (ds_status Y) 42) as [E42|N42]; cbv beta iota.
  - destruct (Z3 HG3) as (_ & P3 & PO3).
    destruct (Z.eqb_spec (ds_wrap Y) 0) as [W0|W0]; cbv beta iota.
    + pose proof (sst_keeps (X3 Y f) 113) as (Qs & Qp & Qpo & Qst & Qw & Qlk).
      assert (W3 : 0 <= ds_wrap (X3 Y f)) by (rewrite X3_wrap; lia).
      pose proof (dcore_set_status _ _ _ _ _ _ (X3 Y f) 113 D3 (or_introl (conj eq_refl W3))) as D4.
      split; [exact D4|]. split; [rewrite Qst; exact Ai3|]. split; [left; exact Qs|].
      intros _. split; [exact D4|]. rewrite Qp, Qpo. split; assumption.
    + destruct (hdr42 HG3 E42 W0) as (_ & _ & St4 & D4 & PO4 & Ai4).
      split; [exact D4|]. split; [exact Ai4|]. split; [left; exact St4|].
      intros ((_ & H42) & _). pose proof (H42 E42 W0) as P4. split; [exact D4|]. split; [exact P4 | exact (PO4 P4)].
  - destruct (Z.eqb_spec (ds_status Y) 57) as [E57|N57]; cbv beta iota.
    + destruct (hdr57 HG3 E57) as (_ & _ & St4 & D4 & PO4 & Ai4).
      split; [exact D4|]. split; [exact Ai4|]. split; [left; exact St4|].
      intros (_ & H57). pose proof (H57 E57) as P4. split; [exact D4|]. split; [exact P4 | exact (PO4 P4)].
    + split; [exact D3|]. split; [exact Ai3|].
      split.
      { destruct (Z.eq_dec (ds_status Y) 113) as [E113|N113]; [left; rewrite S3; exact E113|].
        assert (E666 : ds_status Y = 666) by lia.
        right. split; [rewrite S3; exact E666|]. split; [exact E666|].
        rewrite Lk3. exact (proj1 (di_finlook _ _ _ _ IY E666)). }
      intros ((G & _) & _). exact (Z3 G).
Qed.

(** the block function runs only at BUSY_STATE *)
Lemma bc_busy : G3 Y f -> blocks_cond (X4g Y f) f = true -> ds_status (X4g Y f) = BUSY_STATE.
Proof.
  intros HG3 BC. destruct (X4_facts HG3) as (_ & Ai4 & [S4 | (S4 & SY & Lk4)] & _); [exact S4|].
  exfalso. destruct (F666 SY) as (_ & A0).
  unfold blocks_cond in BC. rewrite Ai4, A0, Lk4, S4, !Z.eqb_refl in BC. cbn [negb orb] in BC.
  rewrite Bool.andb_false_r in BC. discriminate BC.
Qed.

End A.
