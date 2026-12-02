(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                      , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the deflate top, step 2 F0a,           ): ZdDeflTopU.dfacts at gzhead 0 (dfacts0_of), every
   conjunct but the run state's SAFEG (F0b), from
   - MI, the model state's efl invariants: dwf, DI, HWI, PBL >= 2048, DADLER2 of the stream's adler;
   - BSL / IBV, two result-side facts that DI does not hold: block_start's signed 64-bit floor (dsk_legal r14d) and
     "no deflatePrime bits before the header is out" (r14e).
   MI, BSL and IBV are reachable-state facts: RDI's to give (                ). The pieces:
   - deq_deflate_null_any (       ) for the twins; deflate_DI for the result's DI (res_DI0);
   - post_m0: dsk_ranges4 / dsk_legal / dsk_sym / HDRP of the result from DI;
   - post_twin_scalars / twin_zpost0: the twin's scalar facts and zpost_ok through DREL's dcoreq;
   - model_bytes0: the model result's bytes in DREL's regions (ZdNormW's byte-normal twin needs only those).
   r16 rider (          , E15 M3): ZdRepU r16's dsk_legal drops di_live and takes the held-bits clause in all six header
   statuses; post_m0 gives the four later ones from DI's di_live (none of them). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflInvMain DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDeflate2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDeflate3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Local Open Scope Z_scope.

(** a state that passes deflateStateCheck has one of the eight legal statuses *)
Lemma status_range_of_check : forall s, Deflate.deflateStateCheck s = false -> 0 <= ds_status s < 2^31.
Proof.
  intros s H. unfold Deflate.deflateStateCheck in H. cbv zeta in H.
  apply negb_false_iff in H. repeat rewrite orb_true_iff in H.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat destruct H as [H|H]; apply Z.eqb_eq in H; lia.
Qed.

(** gzhead 0, no header state: deflate_gm is deflate_core on the call's stream (ZdDeqDeflate2U), so deflate_DI gives
    the result's DI *)
Lemma res_DI0 : forall gzh ds zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  512 <= ds_lit_bufsize ds * 4 -> dwf ds -> DI ds -> zcall_ok zc -> 0 <= f < 16 ->
  DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  DI (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD.
  rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds zc f G N1 N2 N3 N4), ZdDeqDeflate2U.deflate_m_fst.
  destruct (deflate_DI ds zc f HP DW DI0 ZC HF AD) as (_ & D1 & _). exact D1.
Qed.

(** the twin's zpost_ok: deflate_DI gives the model's (deflate_okG), and the twin facts across the call give the twin
    the same stream (DREL's dcoreq) and the same return code (zret_of_cs carries it) *)
Lemma twin_zpost0 : forall gzh ds ds' zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  512 <= ds_lit_bufsize ds * 4 -> dwf ds -> DI ds -> zcall_ok zc -> 0 <= f < 16 ->
  DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f) ->
  ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f)) ->
  RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                             (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)).
Proof.
  intros gzh ds ds' zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD ER ED.
  destruct (deflate_DI ds zc f HP DW DI0 ZC HF AD) as (OK & _).
  unfold deflate_okG in OK. cbv zeta in OK. destruct OK as (_ & _ & _ & _ & ZP).
  rewrite (ZdDeqDeflate2U.deflate_gm_m gzh ds zc f G N1 N2 N3 N4) in ER, ED.
  unfold Deflate.deflate_m, deflate_gm in ER, ED. cbv zeta in ER, ED.
  destruct (Deflate.deflate_core (set_strm ds (cstrm_of_call zc)) f) as [s1 rc].
  destruct (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f) as [X rcv].
  cbn [fst snd] in ER, ED, ZP |- *.
  unfold zret_of_cs in ER. injection ER as _ _ _ ERC. subst rcv.
  destruct ED as (DR & _). pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ds_strm X = _ |- _ => rewrite H; clear H end.
  exact ZP.
Qed.

(** the scalar result facts of a TWIN: DREL makes every scalar of X the model state's (dcoreq), and DI bounds them *)
Lemma post_twin_scalars : forall s1 X, DREL s1 X -> DI s1 -> ZdRepU.dsk_ranges X /\ ZdDeflPostU.dinv_m X.
Proof.
  intros s1 X DR [C I].
  assert (E : ds_pending (zin s1) = ds_pending s1 /\ ds_pending_out (zin s1) = ds_pending_out s1
              /\ ds_bi_valid (zin s1) = ds_bi_valid s1 /\ ds_bi_buf (zin s1) = ds_bi_buf s1
              /\ ds_strstart (zin s1) = ds_strstart s1 /\ ds_lookahead (zin s1) = ds_lookahead s1
              /\ ds_high_water (zin s1) = ds_high_water s1 /\ ds_insert (zin s1) = ds_insert s1
              /\ ds_lit_bufsize (zin s1) = ds_lit_bufsize s1 /\ ds_w_size (zin s1) = ds_w_size s1)
    by (destruct s1; repeat split).
  destruct E as (Ep & Epo & Ebv & Ebb & Ess & Ela & Ehw & Ein & Elb & Ews).
  pose proof (di_pend _ _ _ _ I) as P0. pose proof (di_pout _ _ _ _ I) as PO. pose proof (di_pop _ _ _ _ I) as POP.
  pose proof (di_bv _ _ _ _ I) as BV. pose proof (di_bb _ _ _ _ I) as BB. pose proof (di_str _ _ _ _ I) as S0.
  pose proof (di_look _ _ _ _ I) as L0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_hw _ _ _ _ I) as HW.
  pose proof (di_ins _ _ _ _ I) as IN.
  rewrite ?Ep, ?Epo, ?Ebv, ?Ebb, ?Ess, ?Ela, ?Ehw, ?Ein, ?Elb, ?Ews in P0, PO, POP, BV, BB, S0, L0, SL, HW, IN.
  pose proof (status_range_of_check _ (cf_check _ C)) as ST.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS. pose proof (cf_wsz _ C) as WZ.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_pbs _ C) as PBZ.
  pose proof (cf_wrap _ C) as WR. pose proof (cf_level _ C) as LV.
  assert (WS15 : ds_w_size s1 <= 2^15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  assert (LB15 : ds_lit_bufsize s1 <= 2^15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  unfold ZdRepU.dsk_ranges, ZdDeflPostU.dinv_m.
  pose proof DR as (CORE & _). unfold dcoreq in CORE. injection CORE; intros.
  repeat match goal with H : ?a = _ |- _ => match a with context [X] => (try rewrite H); clear H end end.
  repeat split; lia.
Qed.

(** a state with DI has byte cells in the regions DREL relates (window below high_water, the pending bytes, the
    symbol buffer): what ZdNormW.DEQs_normw needs of the model result *)
Lemma model_bytes0 : forall s1, DI s1 ->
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

(** the twin's result is the twin's deflate_core_g *)
Lemma gm_fst : forall gzh s zc f, fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

Lemma post_m0 : forall s1, DI s1 -> -2^63 <= ds_block_start s1 ->
  (ds_status s1 = INIT_STATE \/ ds_status s1 = GZIP_STATE -> ds_bi_valid s1 < 8) ->
  ZdRepU.dsk_ranges4 s1 /\ ZdRepU.dsk_legal s1 /\ ZdRepU.dsk_sym s1 /\ (forall gzh, DeflateHdrpDef.HDRP gzh s1).
Proof.
  intros s1 [C I] BS INI.
  assert (E : ds_matches (zin s1) = ds_matches s1 /\ ds_last_flush (zin s1) = ds_last_flush s1
              /\ ds_status (zin s1) = ds_status s1 /\ ds_match_available (zin s1) = ds_match_available s1
              /\ ds_sym_next (zin s1) = ds_sym_next s1 /\ ds_sym_end (zin s1) = ds_sym_end s1
              /\ ds_wrap (zin s1) = ds_wrap s1)
    by (destruct s1; repeat split).
  destruct E as (Em & Elf & Est & Ema & Esn & Ese & Ew).
  pose proof (di_matches _ _ _ _ I) as M. pose proof (di_lf _ _ _ _ I) as LF.
  pose proof (di_live _ _ _ _ I) as (L1 & L2 & L3 & L4). pose proof (di_ma _ _ _ _ I) as MA.
  pose proof (di_room _ _ _ _ I) as RM. pose proof (di_gz _ _ _ _ I) as GZ.
  destruct (di_syms _ _ _ _ I) as (syms & SY & _). pose proof (sy_next _ _ SY) as SN.
  rewrite Em in M. rewrite Elf in LF. rewrite Est in L1, L2, L3, L4, GZ. rewrite Ema in MA.
  rewrite Esn, Ese in RM. rewrite Esn in SN. rewrite Ew in GZ.
  pose proof (cf_check _ C) as CK. pose proof (cf_strategy _ C) as ST. pose proof (cf_table _ C) as TB.
  pose proof (cf_symend _ C) as SE. pose proof (cf_pbs _ C) as PB.
  unfold cfg_ok, cfg_okt in TB. destruct TB as (_ & _ & TN & _).
  assert (HG : forall gzh, DeflateHdrpDef.HDRP gzh s1).
  { intros gzh. unfold DeflateHdrpDef.HDRP.
    unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in *.
    split; [intros [H|[H|[H|[H|H]]]]; [exact (GZ H) | lia | lia | lia | lia]|].
    split; [intros [H|[H|[H|H]]]; lia|].
    split; [intros H; lia|]. split; [intros H; lia| intros H; lia]. }
  unfold ZdRepU.dsk_ranges4, ZdRepU.dsk_legal, ZdRepU.dsk_sym.
  split; [repeat split; destruct MA as [MA|MA]; lia|].
  split.
  { (* r16: dsk_legal's held-bits clause covers the four later header statuses too; di_live excludes them *)
    repeat split; first [exact CK | lia | idtac].
    intros HS. apply INI. unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in *.
    destruct HS as [H|[H|[H|[H|[H|H]]]]]; [left; exact H | right; exact H | lia | lia | lia | lia]. }
  split; [split; lia| exact HG].
Qed.

(** F0a's assembly: every conjunct of ZdDeflTopU.dfacts but SAFEG, at gzhead 0 and no header state, from
    - the model state's efl invariant and call facts (dwf, DI, HWI, PBL >= 2048, zcall_ok, flush, DADLER2);
    - two result-side reachable-state facts (BSL: block_start's 64-bit floor; IBV: no held bits at INIT / GZIP).
    w-r2: the twin's result bytes are no longer needed (the result's twin is byte-normal, ZdNormW); dfacts asks for
    the model result's bytes in DREL's regions instead, which DI gives (model_bytes0). *)
Theorem dfacts0_nosafe : forall gzh ds ds' zc f, ds_gzhead ds = 0 ->
  ds_status ds <> EXTRA_STATE -> ds_status ds <> NAME_STATE -> ds_status ds <> COMMENT_STATE -> ds_status ds <> HCRC_STATE ->
  ZdDeqU.DEQs ds ds' -> dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  zcall_ok zc -> 0 <= f < 16 -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds zc f)) ->
  (ds_status (fst (deflate_gm gzh ds zc f)) = INIT_STATE \/ ds_status (fst (deflate_gm gzh ds zc f)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds zc f)) < 8) ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f)
  /\ ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                                (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_window (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_pending_out (fst (deflate_gm gzh ds zc f)) <= i <
                ds_pending_out (fst (deflate_gm gzh ds zc f)) + ds_pending (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) <= i <
                ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) + ds_sym_next (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ ZdDeflPostU.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges4 (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_legal (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_sym (fst (deflate_gm gzh ds zc f))
  /\ DeflateHdrpDef.HDRP gzh (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds ds' zc f G N1 N2 N3 N4 DQ DW DI0 HW HP ZC HF AD BSL IBV.
  assert (DK : DOK ds zc f) by (split; [exact DW|]; split; [exact ZC|]; split; [lia| exact (conj AD DI0)]).
  destruct (ZdDeqDeflate3U.deq_deflate_null_any gzh ds ds' zc f DQ HW HP DK G N1 N2 N3 N4) as (ER & ED).
  pose proof (res_DI0 gzh ds zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD) as D1.
  pose proof (twin_zpost0 gzh ds ds' zc f G N1 N2 N3 N4 HP DW DI0 ZC HF AD ER ED) as ZP.
  pose proof ED as (DR1 & _). rewrite (gm_fst gzh ds' zc f) in DR1.
  destruct (post_twin_scalars _ _ DR1 D1) as (RG & IV).
  destruct (post_m0 _ D1 BSL IBV) as (R4 & LG & SY & HG).
  destruct (model_bytes0 _ D1) as (BW & BP & BS).
  split; [exact ER|]. split; [exact ED|]. split; [exact ZP|]. split; [exact RG|].
  split; [exact BW|]. split; [exact BP|]. split; [exact BS|].
  split; [exact IV|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY| exact (HG gzh)].
Qed.

(** F0a's bridge: ZdDeflTopU.dfacts at gzhead 0 for a call deflate_stmtU admits, from the twin's representation
    (srep_at: the stream's field ranges), the model state's invariants (MI: dwf, DI, HWI, PBL >= 2048, DADLER2 of
    the stream's adler), the two result-side facts (BSL / IBV) and the run state's SAFEG (F0b). The non-header
    statuses come from HDRP at gzhead 0. *)
Theorem dfacts0_of : forall (SAFEG : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv
    (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 -> 0 <= out_cap < 2^32 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* F0b *)
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  ZdDeflTopU.dfacts SAFEG gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros SAFEG m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV HS.
  destruct HD as (_ & HR & _).
  assert (NS : forall st, (st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE) ->
                 ds_status ds <> st).
  { intros st Hst E. subst st. exact (HR Hst G). }
  destruct SA as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [exact OC|]. split; [exact IL| exact BYR]. }
  unfold ZdDeflTopU.dfacts. split; [exact HS|].
  exact (dfacts0_nosafe gzh ds ds' (mkZCall inb out_cap z) flush G
           (NS _ (or_introl eq_refl)) (NS _ (or_intror (or_introl eq_refl)))
           (NS _ (or_intror (or_intror (or_introl eq_refl)))) (NS _ (or_intror (or_intror (or_intror eq_refl))))
           DQ DW DI0 HW HP ZC ltac:(unfold Z_NO_FLUSH, Z_TREES in FL; lia) AD BSL IBV).
Qed.
