(*              (the RDI text's deflate() row, item (b),           ): deflate() with a header record (gzhead <> 0)
   keeps HWI and "a stream not yet finished is a gzip stream" (wrap 2 unless FINISH). One run of        's
   ZdDeflDeqG2U.deq_deflate_gz with the twin taken equal to the state (DREL from dinv's hash fact):
   - the front keeps the window fields (wk_front) and the wrap (wr_front), and leaves a FINISH state FINISH;
   - the blocks run        's blocks_body_rel_any on the record-free copy (bb_gz0), which gives HWI, and keep the wrap;
   - the tail keeps SF6 and the status, and changes the wrap only at Z_FINISH, where efl's blocks_inv (or the idle
     front) puts the state at FINISH.
   DIG of the result is ZdDeflInvG12U.DIG_deflate_gm. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep
  DeflateInv RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqAny.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdDeqDeflateU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG10U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG11U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflDeqG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifsE := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => let B := fresh "B" in destruct b eqn:B end end).

(** DREL is reflexive on a state with dinv (the hash-chain part from di_hash), as ZcHwlU.DREL_refl_DI *)
Lemma DREL_refl_dinv : forall s, dinv s -> DREL s s.
Proof.
  intros s I. unfold DREL, DRELh.
  repeat split; try reflexivity; try (intros; reflexivity); try apply agree_refl.
  intros Hl. destruct (di_hash _ _ _ _ I Hl) as [Ins H]. exists Ins. split.
  - exact H.
  - intros p _ _. reflexivity.
Qed.

(** HWI across a step that keeps the window fields, with window_size = 2 w_size on both sides *)
Lemma hwi_frame2 : forall s t, HWI s -> wproj t = wproj s ->
  ds_window_size s = 2 * ds_w_size s -> ds_window_size t = 2 * ds_w_size t -> HWI t.
Proof.
  intros s t H W Es Et. apply (ZdDeflDeqG2U.hwi_frame s t H W).
  unfold wproj in W. injection W as _ _ _ _ _ _ _ _ _ Ew _ _. rewrite Et, Es, Ew. reflexivity.
Qed.

Lemma ws_DIG : forall s, ZdDeflInvGU.DIG s -> ds_window_size s = 2 * ds_w_size s.
Proof.
  intros s ((C & _) & _). pose proof (cf_wsz _ C) as X.
  pose proof (ZdDeflDeqG2U.hn_geom s) as (Gws & Gw & _). rewrite Gws, Gw in X. exact X.
Qed.

Lemma ws_DIGc : forall ws hs PBL ILEN OCAP tot0 s, ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s ->
  ds_window_size s = 2 * ds_w_size s.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s (D & _).
  pose proof (cf_wsz _ (co_cfg _ _ _ _ _ _ _ D)) as X.
  pose proof (ZdDeflDeqG2U.hn_geom s) as (Gws & Gw & _). rewrite Gws, Gw in X. exact X.
Qed.

(** the tail keeps SF6; off Z_FINISH it is the identity *)
Lemma sf6_puts : forall cs s, SF6 (puts s cs) = SF6 s.
Proof.
  induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH.
  apply SF6_kp. apply kp_put_byte.
Qed.

Lemma sf6_tail : forall s f, SF6 (fst (core_tail s f)) = SF6 s.
Proof.
  intros s f. unfold core_tail.
  destruct (negb (f =? Z_FINISH)); [reflexivity|]. destruct (ds_wrap s <=? 0); [reflexivity|].
  rewrite trailer_puts. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end;
  cbn [fst]; rewrite ?SF6_set_wrap, ?SF6_flush_pending, ?sf6_puts; reflexivity.
Qed.

Lemma tail_nofin : forall t f, f <> Z_FINISH -> fst (core_tail t f) = t.
Proof. intros t f N. unfold core_tail. rewrite (proj2 (Z.eqb_neq f Z_FINISH) N). reflexivity. Qed.

(** the front leaves a FINISH state FINISH: f1 and f2 keep the status, and f2 hands a FINISH state to the blocks or
    the idle tail, never to the header states *)
Lemma f2_hdr_nf : forall s f a, f2_spec s f = F2Hdr a -> ds_status a <> FINISH_STATE.
Proof.
  intros s f a. unfold f2_spec, err_return. cbv zeta. ifsE; intros E; try discriminate E.
  all: injection E as <-; apply Z.eqb_neq; assumption.
Qed.

Lemma front_fin : forall gzh s f, ds_status s = FINISH_STATE ->
  ds_status (fo_st (front_spec_g gzh s f)) = FINISH_STATE.
Proof.
  intros gzh s f F. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|] eqn:F1.
  - cbn [fo_st]. rewrite (ZdHdrpU.hp_st _ _ (ZdHdrpApiU.hpk_f1 s f a c F1)). exact F.
  - destruct (f2_spec s f) as [a c | a | a] eqn:F2;
      pose proof (ZdHdrpApiU.hpk_f2 s f) as W2; rewrite F2 in W2; cbn [ZdHdrpApiU.f2_st'] in W2.
    + cbn [fo_st]. rewrite (ZdHdrpU.hp_st _ _ W2). exact F.
    + exfalso. apply (f2_hdr_nf s f a F2). rewrite (ZdHdrpU.hp_st _ _ W2). exact F.
    + unfold blocks_or_idle. destruct (blocks_cond a f); [| destruct (f =? Z_NO_FLUSH)]; cbn [fo_st];
        rewrite (ZdHdrpU.hp_st _ _ W2); exact F.
Qed.

(** deflate() with a header record keeps HWI and the wrap fact *)
Theorem gz_post : forall gzh ds zc f,
  HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> ZdDeflInvGU.DIG ds -> ds_gzhead ds <> 0 ->
  (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> zcall_ok zc -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  0 <= f < 16 -> ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  HWI (fst (deflate_gm gzh ds zc f))
  /\ (ds_status (fst (deflate_gm gzh ds zc f)) <> FINISH_STATE -> ds_wrap (fst (deflate_gm gzh ds zc f)) = 2).
Proof.
  intros gzh ds zc f HW HP DG G W ZC AD HF BY.
  pose proof (ws_DIG ds DG) as WSd.
  pose proof (ZdDeflInvG12U.DIG_entry ds zc DG ZC AD) as Hc.
  rewrite (ZdDeflResGU.gm_fstG gzh ds zc f).
  set (st := cstrm_of_call zc) in *.
  pose proof (wp_strm ds st) as WS1.
  assert (E1 : ds_wrap (set_strm ds st) = ds_wrap ds /\ ds_status (set_strm ds st) = ds_status ds)
    by (destruct ds; split; reflexivity).
  destruct E1 as (Ew1 & Es1).
  assert (Gc : ds_gzhead (set_strm ds st) <> 0) by (destruct ds; exact G).
  assert (Wc : ds_status (set_strm ds st) <> FINISH_STATE -> ds_wrap (set_strm ds st) = 2) by (destruct ds; exact W).
  set (s1 := set_strm ds st) in *.
  rewrite deflate_core_g_front.
  pose proof (wk_front gzh s1 f) as WF1.
  pose proof (ZdHdrpApiU.wr_front gzh s1 f) as WRF.
  pose proof (front_fin gzh s1 f) as FF.
  pose proof (ZdDeflInvG10U.DIGc_front _ _ _ _ _ _ HP gzh s1 f BY Hc Gc Wc) as FR1.
  destruct (front_spec_g gzh s1 f) as [a1 c1 | a1 | a1];
    cbn [fo_st ZdHdrpApiU.fo_st' ZdDeflInvG10U.FRG] in WF1, WRF, FF, FR1; cbv beta iota.
  - (* a return before the blocks *)
    destruct FR1 as (Ha1 & _). cbn [fst].
    split.
    + apply (hwi_frame2 ds a1 HW); [congruence | exact WSd | exact (ws_DIGc _ _ _ _ _ _ a1 Ha1)].
    + intros NF. rewrite WRF, Ew1. apply W. intros FD. apply NF. apply FF. rewrite Es1. exact FD.
  - (* the blocks, on the record-free copy *)
    destruct FR1 as (Ha1 & St1 & P1 & Po1 & F5 & BC1).
    assert (NFd : ds_status ds <> FINISH_STATE).
    { intros FD. rewrite <- Es1 in FD. rewrite (FF FD) in St1. discriminate St1. }
    assert (Wa1 : ds_wrap a1 = 2) by (rewrite WRF, Ew1; exact (W NFd)).
    assert (qH41 : ZdDeflInvGU.hdr4 (ds_status a1) = false) by (rewrite St1; reflexivity).
    pose proof Ha1 as (Dh1 & _). rewrite (ZdDeflInvG11U.hn_gz0 a1 P1 qH41) in Dh1.
    assert (qWa1 : HWI a1).
    { apply (hwi_frame2 ds a1 HW); [congruence | exact WSd | exact (ws_DIGc _ _ _ _ _ _ a1 Ha1)]. }
    set (c1 := set_gzhead a1 0) in *.
    assert (qSt : ds_status c1 = BUSY_STATE) by (unfold c1; destruct a1; exact St1).
    pose proof (conj Dh1 (conj (eq_trans (eq_refl (ds_pending c1)) ltac:(unfold c1; destruct a1; exact P1))
                               ltac:(unfold c1; destruct a1; exact Po1))) as qZB.
    assert (qHW : HWI c1) by (unfold c1; apply ZdDeflDeqG2U.hwi_gz; exact qWa1).
    pose proof (DeflateDeqAny.blocks_body_rel_any _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f HF smatch_mid_holds
                  slit_mid_holds stail_mid_holds c1 c1 (DREL_refl_dinv c1 (co_inv _ _ _ _ _ _ _ Dh1)) qHW qZB qSt
                  ltac:(lia)) as qR.
    destruct (blocks_inv _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f HF c1 qZB qSt ltac:(lia)) as (_ & qBP).
    unfold c1 in qR, qBP.
    rewrite (ZdDeflInvG11U.bb_gz0 a1 f BC1) in qR, qBP.
    pose proof (ZdHdrpApiU.wr_blocks a1 f) as qWb.
    destruct (blocks_body a1 f) as [b1 o1]; cbn [fst snd] in qR, qBP, qWb |- *.
    destruct qR as (_ & _ & qRh). cbn [fst] in qRh. apply ZdDeflDeqG2U.hwi_gz in qRh.
    destruct o1 as [rc|]; cbv beta iota.
    + cbn [fst]. split; [exact qRh | intros _; rewrite qWb; exact Wa1].
    + destruct qBP as (qD1 & qP & qPo & qSN & qSF & qSB & _).
      pose proof (tail_status b1 f) as qTS. pose proof (sf6_tail b1 f) as qS6.
      split.
      * exact (DeflateDeqAny.HWI_by _ _ qRh qS6).
      * intros NF. destruct (Z.eq_dec f Z_FINISH) as [FE | FN].
        -- exfalso. apply NF. rewrite qTS. exact (qSF FE).
        -- rewrite (tail_nofin b1 f FN), qWb. exact Wa1.
  - (* the idle tail: a FINISH state *)
    destruct FR1 as (Ha1 & St1 & _).
    pose proof (tail_status a1 f) as qTS. pose proof (sf6_tail a1 f) as qS6.
    split.
    + apply (DeflateDeqAny.HWI_by a1).
      * apply (hwi_frame2 ds a1 HW); [congruence | exact WSd | exact (ws_DIGc _ _ _ _ _ _ a1 Ha1)].
      * exact qS6.
    + intros NF. exfalso. apply NF. rewrite qTS. exact St1.
Qed.
