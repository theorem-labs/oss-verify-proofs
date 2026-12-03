(*         (Part D, FG,           ): the result facts ZdDeflTopU.dfacts asks for, at gzhead <> 0, from FG's state
   invariant (ZdDeflInvGU.DIG / ZdDeflInvG7U.DIGc):
   - DI of the normalized state [hn s] gives the facts that read neither the status nor the held bits (copies of F0a's
     ZdDeflFacts0U.post_twin_scalars / model_bytes0 / post_m0 at DI, moved to [hn s] field by field, [hn_keep]);
   - the status and the bits come from DIG's own conjuncts, and INIT_STATE is excluded at the result ([ni_core_g]: a
     call that starts outside INIT_STATE never enters it);
   - zpost_ok from the result's in-call record (dcall), the twin's through DREL's dcoreq (as F0a's twin_zpost0);
   - block_start's 64-bit floor from DI (DI_dwf), so FG needs no BSL premise. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore DeflInvMain DeflateHpk DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U ZdDeflInvG5U ZdDeflInvG6U
  ZdDeflInvG7U ZdDeflInvG8U ZdDeflInvG9U ZdDeflInvG10U ZdDeflInvG11U ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU.
Import ListNotations.
Local Open Scope Z_scope.

(** a state that passes deflateStateCheck has one of the eight legal statuses (F0a's status_range_of_check) *)
Lemma st_range_chk : forall s, deflateStateCheck s = false -> 0 <= ds_status s < 2^31.
Proof.
  intros s H. unfold deflateStateCheck in H. cbv zeta in H.
  apply negb_false_iff in H. repeat rewrite orb_true_iff in H.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat destruct H as [H|H]; apply Z.eqb_eq in H; lia.
Qed.

(** the fields [hn] keeps *)
Lemma hn_keep : forall s,
  ds_pending (hn s) = ds_pending s /\ ds_pending_out (hn s) = ds_pending_out s /\ ds_wrap (hn s) = ds_wrap s
  /\ ds_strstart (hn s) = ds_strstart s /\ ds_w_bits (hn s) = ds_w_bits s /\ ds_hash_bits (hn s) = ds_hash_bits s
  /\ ds_level (hn s) = ds_level s /\ ds_pending_buf_size (hn s) = ds_pending_buf_size s
  /\ ds_lookahead (hn s) = ds_lookahead s /\ ds_window_size (hn s) = ds_window_size s
  /\ ds_high_water (hn s) = ds_high_water s /\ ds_insert (hn s) = ds_insert s
  /\ ds_strategy (hn s) = ds_strategy s /\ ds_last_flush (hn s) = ds_last_flush s
  /\ ds_nice_match (hn s) = ds_nice_match s /\ ds_match_available (hn s) = ds_match_available s
  /\ ds_matches (hn s) = ds_matches s /\ ds_block_start (hn s) = ds_block_start s
  /\ ds_sym_next (hn s) = ds_sym_next s /\ ds_lit_bufsize (hn s) = ds_lit_bufsize s
  /\ ds_sym_end (hn s) = ds_sym_end s /\ ds_window (hn s) = ds_window s /\ ds_pending_buf (hn s) = ds_pending_buf s.
Proof. intros s. unfold hn, ZdDeflInvGU.hs. destruct (hz s); unfold zb, sg; destruct s; repeat split. Qed.

(** the scalar result facts at DI (F0a's post_twin_scalars without the twin) *)
Lemma scal_DI : forall s1, DI s1 -> ZdRepU.dsk_ranges s1 /\ ZdDeflPostU.dinv_m s1.
Proof.
  intros s1 [C I].
  assert (E : ds_pending (zin s1) = ds_pending s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_bi_valid (zin s1) = ds_bi_valid s1 /\ ds_bi_buf (zin s1) = ds_bi_buf s1
              /\ ds_strstart (zin s1) = ds_strstart s1 /\ ds_lookahead (zin s1) = ds_lookahead s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_insert (zin s1) = ds_insert s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_w_size (zin s1) = ds_w_size s1
              /\ ds_pending_buf_size (zin s1) = ds_pending_buf_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ep & Epo & Ebv & Ebb & Ess & Ela & Ehw & Ein & Elb & Ews & Epbs).
  pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pop _ _ _ _ I) as POP.
  pose proof (di_bv _ _ _ _ I) as BV. pose proof (di_bb _ _ _ _ I) as BB. pose proof (di_str _ _ _ _ I) as S0.
  pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_hw _ _ _ _ I) as HW.
  pose proof (di_ins _ _ _ _ I) as IN.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in P0.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in PO.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in POP.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in BV.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in BB.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in S0.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in L0.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in SL.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in HW.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews, ?Epbs in IN.
  pose proof (st_range_chk _ (cf_check _ C)) as ST.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS. pose proof (cf_wsz _ C) as WZ.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_pbs _ C) as PBZ.
  pose proof (cf_wrap _ C) as WR. pose proof (cf_level _ C) as LV.
  assert (WS15 : ds_w_size s1 <= 2^15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  assert (LB15 : ds_lit_bufsize s1 <= 2^15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m.
  repeat split; lia.
Qed.

(** ... and at DIG: the status from deflateStateCheck, the bits from DIG's own conjuncts *)
Lemma scal_DIG : forall s, DIG s -> ZdRepU.dsk_ranges s /\ ZdDeflPostU.dinv_m s.
Proof.
  intros s (D & B & BB & _).
  destruct (scal_DI (hn s) D) as (R & M).
  pose proof (hn_keep s) as (Ep & Epo & Ewr & Ess & Ewb & Ehb & Elv & Epbs & Ela & Ewz & Ehw & Ein & _).
  assert (ST : 0 <= ds_status s < 2^31).
  { apply st_range_chk. rewrite <- check_hn. exact (cf_check _ (proj1 D)). }
  unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m in *.
  rewrite ?Ep, ?Epo, ?Ewr, ?Ess, ?Ewb, ?Ehb, ?Elv, ?Epbs, ?Ela, ?Ewz, ?Ehw, ?Ein in R.
  rewrite ?Ep, ?Epo, ?Ewr, ?Ess, ?Ewb, ?Ehb, ?Elv, ?Epbs, ?Ela, ?Ewz, ?Ehw, ?Ein in M.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; lia.
Qed.

(** the twin's scalars are the model state's (DREL's dcoreq) *)
Lemma scal_twin : forall s1 X, DREL s1 X -> ZdRepU.dsk_ranges s1 -> ZdDeflPostU.dinv_m s1 ->
  ZdRepU.dsk_ranges X /\ ZdDeflPostU.dinv_m X.
Proof.
  intros s1 X DR R M. unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m in *.
  pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ?a = _ |- _ => match a with context [X] => (try rewrite H); clear H end end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; lia.
Qed.

(** byte cells in DREL's regions at DI (F0a's model_bytes0) *)
Lemma mbytes_DI : forall s1, DI s1 ->
  (forall i, 0 <= i < ds_high_water s1 -> 0 <= arr_get (ds_window s1) i < 256)
  /\ (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256)
  /\ (forall i, ds_lit_bufsize s1 <= i < ds_lit_bufsize s1 + ds_sym_next s1 -> 0 <= arr_get (ds_pending_buf s1) i < 256).
Proof.
  intros s1 [C I].
  assert (E : ds_window (zin s1) = ds_window s1 /\ ds_pending_buf (zin s1) = ds_pending_buf s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_pending (zin s1) = ds_pending s1 /\ ds_bi_valid (zin s1) = ds_bi_valid s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_sym_next (zin s1) = ds_sym_next s1
              /\ ds_sym_end (zin s1) = ds_sym_end s1 /\ ds_w_size (zin s1) = ds_w_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ew & Ep & Eh & Epo & Epn & Ebv & Elb & Esn & Ese & Ews).
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (ct_win _ CT) as UW. pose proof (ct_pb _ CT) as UP.
  pose proof (di_hw _ _ _ _ I) as HW. pose proof (di_pop _ _ _ _ I) as POP. pose proof (di_bv _ _ _ _ I) as BV.
  pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Ew in UW. rewrite Ep in UP. rewrite Eh, Ews in HW. rewrite Epo, Epn, Ebv, Elb in POP. rewrite Ebv in BV.
  rewrite Epo in PO. rewrite Epn in P0. rewrite Esn, Ese in RM. rewrite Esn in SN.
  pose proof (cf_wl _ C) as WL. pose proof (cf_bl _ C) as BL. pose proof (cf_symend _ C) as SE.
  pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB.
  assert (LB0 : 0 < ds_lit_bufsize s1) by (rewrite LB; apply Z.pow_pos_nonneg; lia).
  split; [intros i Hi; apply UW; lia|].
  split; [intros i Hi; apply UP; lia| intros i Hi; apply UP; lia].
Qed.

Lemma mbytes_DIG : forall s, DIG s ->
  (forall i, 0 <= i < ds_high_water s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, ds_pending_out s <= i < ds_pending_out s + ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256)
  /\ (forall i, ds_lit_bufsize s <= i < ds_lit_bufsize s + ds_sym_next s -> 0 <= arr_get (ds_pending_buf s) i < 256).
Proof.
  intros s (D & _). pose proof (mbytes_DI (hn s) D) as X.
  pose proof (hn_keep s) as (Ep & Epo & _ & _ & _ & _ & _ & _ & _ & _ & Ehw & _ & _ & _ & _ & _ & _ & _ & Esn & Elb & _
                             & Ewin & Epb).
  rewrite Ehw, Ewin, Epo, Ep, Epb, Elb, Esn in X. exact X.
Qed.

(** ranges4 / legal / sym of a DIG state outside INIT_STATE (F0a's post_m0 at r16's dsk_legal) *)
Lemma post_DIG : forall s1, DIG s1 -> ds_status s1 <> INIT_STATE ->
  ZdRepU.dsk_ranges4 s1 /\ ZdRepU.dsk_legal s1 /\ ZdRepU.dsk_sym s1.
Proof.
  intros s1 Hd NI. destruct Hd as (D & B & BB & HH & GZ). pose proof D as (C & I).
  assert (E : ds_matches (zin (hn s1)) = ds_matches (hn s1) /\ ds_last_flush (zin (hn s1)) = ds_last_flush (hn s1)
              /\ ds_match_available (zin (hn s1)) = ds_match_available (hn s1)
              /\ ds_sym_next (zin (hn s1)) = ds_sym_next (hn s1) /\ ds_sym_end (zin (hn s1)) = ds_sym_end (hn s1))
    by (destruct (hn s1); repeat split).
  destruct E as (Em & Elf & Ema & Esn & Ese).
  pose proof (di_matches _ _ _ _ I) as M. pose proof (di_lf _ _ _ _ I) as LF. pose proof (di_ma _ _ _ _ I) as MA.
  pose proof (di_room _ _ _ _ I) as RM.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Em in M. rewrite Elf in LF. rewrite Ema in MA. rewrite Esn, Ese in RM. rewrite Esn in SN.
  pose proof (cf_strategy _ C) as ST. pose proof (cf_table _ C) as TB.
  pose proof (cf_symend _ C) as SE. pose proof (cf_pbs _ C) as PB.
  unfold cfg_ok, cfg_okt in TB. destruct TB as (_ & _ & TN & _).
  pose proof (df_bs _ (DI_dwf _ D)) as BS.
  pose proof (hn_keep s1) as (_ & _ & _ & _ & _ & _ & _ & Epbs & _ & _ & _ & _ & Est & Elf' & Enm & Ema' & Emt & Ebs & Esn'
                              & Elb & Ese' & _ & _).
  rewrite Emt in M. rewrite Elf' in LF. rewrite Ema' in MA. rewrite Esn', Ese' in RM. rewrite Esn' in SN.
  rewrite Est in ST. rewrite Enm in TN. rewrite Ese', Elb in SE. rewrite Epbs, Elb in PB. rewrite Ebs in BS.
  assert (CK : deflateStateCheck s1 = false) by (rewrite <- check_hn; exact (cf_check _ C)).
  unfold ZdRepU.dsk_ranges4, ZdRepU.dsk_legal, ZdRepU.dsk_sym.
  split; [repeat split; destruct MA as [MA|MA]; lia|].
  split.
  - split; [exact CK|]. split; [lia|]. split; [lia|]. split; [lia|].
    intros [X|[X|X]]; [exact (False_ind _ (NI X)) | exact (GZ X) |].
    apply (fun h => proj1 (HH h)). unfold hdr4.
    destruct X as [X|[X|[X|X]]]; rewrite X; reflexivity.
  - split; lia.
Qed.

(** the in-call record of a run state reads only the stream and wrap, which [hn] keeps *)
Lemma dcall_hn : forall IL OC T0 s, dcall IL OC T0 (hn s) -> dcall IL OC T0 s.
Proof.
  intros IL OC T0 s H. pose proof (hn_fields s) as (_ & _ & _ & Fm & Fw & _).
  destruct H; constructor; rewrite <- ?Fm, <- ?Fw; assumption.
Qed.

(** zpost_ok of a run state from its in-call record (as DeflInvCore.deflate_safeG) *)
Lemma zpost_DIGc : forall ws hs PBL zc t rc,
  DIGc ws hs PBL (zlength (zc_input zc)) (zc_avail_out zc) (zs_total_out (zc_strm zc)) t ->
  (rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR) ->
  RefDeflatePost.zpost_ok zc (ds_strm t) rc.
Proof.
  intros ws hs PBL zc t rc (D & _) RC.
  pose proof (dcall_hn _ _ _ t (co_call _ _ _ _ _ _ _ D)) as CL.
  destruct CL as [Eil _ Hni Hai Hin _ Hao Hout Hob _ Hto Hti Had Had1 Had2 Hdt].
  pose proof (wrap64_range (zs_total_out (zc_strm zc) + zlength (cs_out_rev (ds_strm t)))) as W64.
  unfold RefDeflatePost.zpost_ok. rewrite Hto. repeat split; try assumption; try lia.
  all: unfold Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR in RC; lia.
Qed.

(** the twin's zpost_ok: the twin facts across the call give it the model's stream (DREL's dcoreq) and return code
    (zret_of_cs carries it) (F0a's twin_zpost0, any gzhead) *)
Lemma twin_zpost : forall gzh ds ds' zc f,
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f)) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f) ->
  ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f)) ->
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)).
Proof.
  intros gzh ds ds' zc f ZP ER ED.
  unfold deflate_gm in ER, ED. cbv zeta in ER, ED.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) f) as [s1 rc].
  destruct (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f) as [X rcv].
  cbn [fst snd] in ER, ED, ZP |- *.
  unfold zret_of_cs in ER. injection ER as _ _ _ ERC. subst rcv.
  destruct ED as (DR & _). pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ds_strm X = _ |- _ => rewrite H; clear H end.
  exact ZP.
Qed.

(** the model result is the run state's deflate_core_g *)
Lemma gm_fstG : forall gzh s zc f, fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

(** ZdHdrpU's call-entry counter ranges from DIGc *)
Lemma HIN_DIGc : forall ws hs PBL ILEN OCAP tot0 s, 512 <= PBL -> DIGc ws hs PBL ILEN OCAP tot0 s -> ZdHdrpU.HIN s.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s HP (D & B & _).
  pose proof (dcore_basics _ _ _ _ _ _ HP _ D) as (_ & qPB & qPbs & _ & qPp & qPo & qPop & qBv & _ & _ & _ & _ & _ & qAo & _).
  pose proof (hn_fields s) as (Fp & Fo & _ & Fm & _ & Fz).
  rewrite Fp in qPp. rewrite Fo in qPo. rewrite Fp, Fo in qPop. rewrite Fz in qPbs. rewrite Fm in qAo.
  unfold ZdHdrpU.HIN. split; [exact B|]. split; [exact qPp|]. split; [lia|]. split; [exact qAo | lia].
Qed.

(** a run state with FG's wrap premise is not at INIT_STATE (DI's di_initw) *)
Lemma ni_DIGc : forall ws hs PBL ILEN OCAP tot0 s, DIGc ws hs PBL ILEN OCAP tot0 s ->
  (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> ds_status s <> INIT_STATE.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s (D & _) W X.
  assert (S2 : ds_status (hn s) = INIT_STATE) by (rewrite hn_status, X; reflexivity).
  pose proof (di_initw _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as Y.
  pose proof (hn_fields s) as (_ & _ & _ & _ & Fw & _). rewrite Fw in Y.
  rewrite (W ltac:(rewrite X; discriminate)) in Y. lia.
Qed.

(* ===================================================================== *)
(** ** INIT_STATE is never entered by a call that starts outside it *)
(* ===================================================================== *)

Create HintDb fghk.
#[local] Hint Rewrite hpk_flush_pending hpk_tr_align hpk_tr_stored_block hpk_clear_hash ZdHdrpU.hpk_slf ZdHdrpU.hpk_sss
  ZdHdrpU.hpk_sbs ZdHdrpU.hpk_sins : fghk.

(** the compressor and what follows it keep the status, or set FINISH_STATE (ZdHdrpU.blocks_body_st, any predicate) *)
Lemma blocks_body_P : forall (P : Z -> Prop) t flush, P FINISH_STATE -> P (ds_status t) ->
  P (ds_status (fst (blocks_body t flush))).
Proof.
  intros P t flush PF N. unfold blocks_body.
  pose proof (hpk_run_compress_func t flush) as HA.
  destruct (run_compress_func t flush) as [a bs]. cbn [fst] in HA. cbv beta iota zeta.
  match goal with |- context [if ?b then set_status a FINISH_STATE else a] =>
    assert (NX : P (ds_status (if b then set_status a FINISH_STATE else a)))
      by (destruct b; [exact PF | rewrite (ZdHdrpU.hp_st _ _ HA); exact N]);
    set (x := if b then set_status a FINISH_STATE else a) in *
  end.
  assert (K : forall y, hpk y = hpk x -> P (ds_status y)) by (intros y Hy; rewrite (ZdHdrpU.hp_st _ _ Hy); exact NX).
  clearbody x. apply K.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
    cbn [fst];
    (*           (G09 speed,     ): the state transformers OPAQUE while autorewrite matches (tactic-level only): a hint
       whose transformer differs from the node's fails at once instead of unfolding both (13 calls, 74 s u, Ltac profile) *)
    with_strategy opaque [flush_pending tr_align tr_stored_block clear_hash set_last_flush set_strstart set_block_start
                          set_insert] (autorewrite with fghk);
    reflexivity.
Qed.

Lemma tail_ni : forall t f, ds_status t <> INIT_STATE -> ds_status (fst (core_tail t f)) <> INIT_STATE.
Proof.
  intros t f N. unfold core_tail.
  destruct (negb (f =? Z_FINISH)); [exact N |]. destruct (ds_wrap t <=? 0); [exact N |].
  rewrite ZdHdrpU.st_trailer. exact N.
Qed.

Section NI.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation HRH := (HRH ws hs PBL ILEN OCAP tot0).

  Lemma HRH_ni : forall r, HRH r -> ds_status (fst r) <> INIT_STATE.
  Proof.
    intros [t o] (_ & _ & _ & _ & _ & _ & R). cbn [fst].
    destruct o as [rc|].
    - destruct R as (_ & _ & [H | H]).
      + intros E. unfold hdr4 in H. rewrite E in H. discriminate H.
      + rewrite H. discriminate.
    - destruct R as (H & _). rewrite H. discriminate.
  Qed.

  (** the header pass (as ZdDeflInvG9U.DIGc_f3g) *)
  Lemma f3g_ni : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_pending s = 0 -> ds_pending_out s = 0 -> ds_status s <> FINISH_STATE -> ds_gzhead s <> 0 ->
    ds_wrap s = 2 -> ds_status (fst (ZdDeqEarlyU.f3g_spec gzh s)) <> INIT_STATE.
  Proof.
    intros gzh s BY Hs P0 Po0 NF G W. pose proof Hs as (D & B & BB & HH & GZ).
    destruct (status_cases s (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs)) as [St | [St | [St | [St | St]]]].
    - exfalso. exact (ni_DIGc ws hs PBL ILEN OCAP tot0 s Hs (fun _ => W) St).
    - rewrite (f3g_gz gzh s St).
      assert (S2 : ds_status (hn s) = GZIP_STATE) by (rewrite hn_status, St; reflexivity).
      pose proof (hn_fields s) as (_ & _ & Fs & _).
      destruct (di_init _ _ _ _ (co_inv _ _ _ _ _ _ _ D) (or_intror S2)) as (_ & _ & SN). rewrite Fs in SN.
      destruct (gzip_g_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s G St D P0 Po0 SN ltac:(split; [lia | exact (GZ St)]) BB)
        as (R1 & R2 & R3 & R4).
      destruct (deflate_gzip_header_g gzh s) as [t o]. cbn [fst snd] in *. subst o. cbv iota beta.
      apply HRH_ni. exact (from_extra_HRH ws hs PBL ILEN OCAP tot0 HPBL gzh t BY R2 R3).
    - unfold ZdDeqEarlyU.f3g_spec.
      assert (NI : (ds_status s =? INIT_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      assert (NG : (ds_status s =? GZIP_STATE) = false)
        by (apply Z.eqb_neq; intros E; rewrite E in St; discriminate).
      rewrite NI. cbn [andb]. cbv iota beta zeta. rewrite NI. cbv iota beta zeta. rewrite NG. cbv iota beta zeta.
      apply HRH_ni. apply from_extra_HRH; [exact HPBL | exact BY | exact (DIGc_HI ws hs PBL ILEN OCAP tot0 s Hs St) | exact Po0].
    - rewrite (ZdDeqEarlyU.f3g_other gzh s) by (rewrite St; discriminate).
      cbn [fst]. rewrite St. discriminate.
    - exfalso. exact (NF St).
  Qed.

  (** a front return (as ZdDeflInvG10U.DIGc_front) *)
  Lemma front_ni : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> ds_status s <> INIT_STATE ->
    match ZdDeqEarlyU.front_spec_g gzh s f with FrontRet a _ => ds_status a <> INIT_STATE | _ => True end.
  Proof.
    intros gzh s f BY Hs G W NI. unfold ZdDeqEarlyU.front_spec_g, f1_spec.
    pose proof (DIGc_check ws hs PBL ILEN OCAP tot0 s Hs) as CK. rewrite CK. cbn [orb].
    destruct (Z.ltb_spec Z_BLOCK f) as [F5 | F5]; cbn [orb]; [cbv beta iota; exact NI|].
    destruct (Z.ltb_spec f 0) as [F0 | F0]; cbn [orb]; [cbv beta iota; exact NI|].
    destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:FF.
    { unfold err_return. cbv beta iota. destruct s; exact NI. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [A0 | A0].
    { unfold err_return. cbv beta iota. destruct s; exact NI. }
    unfold Z_BLOCK in F5.
    pose proof (DIGc_f2 ws hs PBL ILEN OCAP tot0 HPBL s f Hs ltac:(lia) A0) as R2.
    pose proof (f2_keep s f) as K2. cbv zeta in K2.
    destruct (f2_spec s f) as [a rc | a | a].
    - destruct K2 as (Ks & _). rewrite Ks. exact NI.
    - destruct R2 as (Ha & Pa & Poa & Na). destruct K2 as (Ks & Kw & Kg).
      pose proof (f3g_ni gzh a BY Ha Pa Poa Na ltac:(rewrite Kg; exact G)
                    ltac:(rewrite Kw; apply W; rewrite <- Ks; exact Na)) as R3.
      destruct (ZdDeqEarlyU.f3g_spec gzh a) as [t [rc|]]; cbn [fst] in R3.
      + exact R3.
      + unfold blocks_or_idle. destruct (blocks_cond t f); [exact I|].
        destruct (f =? Z_NO_FLUSH); [exact R3 | exact I].
    - unfold blocks_or_idle. destruct (blocks_cond a f); [exact I|]. destruct (f =? Z_NO_FLUSH); [| exact I].
      destruct K2 as (Ks & _). rewrite Ks. exact NI.
  Qed.

  (** the whole call *)
  Lemma core_g_ni : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    ds_status (fst (deflate_core_g gzh s f)) <> INIT_STATE.
  Proof.
    intros gzh s f BY Hs G W. rewrite ZdDeqEarlyU.deflate_core_g_front.
    pose proof (ni_DIGc ws hs PBL ILEN OCAP tot0 s Hs W) as NI.
    pose proof (front_ni gzh s f BY Hs G W NI) as R.
    pose proof (DIGc_front ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs G W) as R'.
    destruct (ZdDeqEarlyU.front_spec_g gzh s f) as [a rc | t | t]; cbn [FRG] in R'.
    - exact R.
    - destruct R' as (_ & St & _).
      pose proof (blocks_body_P (fun st => st <> INIT_STATE) t f ltac:(cbv beta; discriminate)
                    ltac:(cbv beta; rewrite St; discriminate)) as NB.
      destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in NB |- *; [exact NB | apply tail_ni; exact NB].
    - destruct R' as (_ & St & _). apply tail_ni. rewrite St. discriminate.
  Qed.
End NI.
