(*         (Part D, FG,           ): DEQ_DEFLATE at gzhead <> 0, part 2: the twins across one deflate() call with a
   header record. The front twin is ZdDeflDeqGU.front_twin_w (       's over LFw); the blocks twin is        's
   DeflateDeqAny.blocks_body_rel_any, run on the record-free copies (it needs DeflInvCore's dcore, whose dcfg reads
   gzhead 0) and brought back by             's GZH_BLIND (ZdDeflInvG11U.bb_gz0); the tail is        's tail_twin;
   HZ as ZdDeqDeflate3U (HZK_core0); the result's DEQs conjuncts from FG's DIGc_core_g. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateGz DeflateInvKeep
  DeflateInv RefDeflateRel DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqApi DeflInvMain DeflateDeqHarness
  DeflateDeqAny RefDeflateHdr5 DeflInvCore DeflInvStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU ZdLvKeepU ZdDeqEarlyU ZdDeqDeflate2U ZdDeqDeflateU
  ZdDeflDeqGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG11U ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdPhDeflU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hwi_frame : forall s t, HWI s -> wproj t = wproj s -> ds_window_size t = ds_window_size s -> HWI t.
Proof.
  intros s t H W Ws. unfold wproj in W.
  injection W as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins.
  unfold HWI in *. rewrite Wss, Wlk, Whw, Wlv, Ws. exact H.
Qed.

Lemma hwi_gz : forall s g, HWI (set_gzhead s g) <-> HWI s.
Proof. intros [] g; reflexivity. Qed.

Lemma gz_back : forall b g, set_gzhead (set_gzhead b 0) g = set_gzhead b g.
Proof. intros [] g; reflexivity. Qed.

Lemma gz_same : forall b, set_gzhead b (ds_gzhead b) = b.
Proof. intros []; reflexivity. Qed.

Lemma DEQs_mk : forall t1 t2, DREL t1 t2 -> HZ14 t1 t2 -> (ds_pending t1 = 0 -> ds_pending_out t1 = 0) ->
  ds_block_start t1 <= ds_strstart t1 -> 0 <= ds_lookahead t1 -> dcells t1 -> ds_strstart t1 <= ds_high_water t1 ->
  deq_gze t1 t2 -> DEQs t1 t2.
Proof.
  intros t1 t2 A B C D E F G H. unfold DEQs. split; [exact A|]. split; [exact B|]. split; [exact C|].
  split; [exact D|]. split; [exact E|]. split; [exact F|]. split; [exact G | exact H].
Qed.

(** a record-free copy's dcore, read on the state *)
Lemma dc_gz_facts : forall ws hs PBL ILEN OCAP tot0 b, dcore ws hs PBL ILEN OCAP tot0 (set_gzhead b 0) ->
  (ds_pending b = 0 -> ds_pending_out b = 0) /\ ds_block_start b <= ds_strstart b /\ 0 <= ds_lookahead b /\ dcells b.
Proof.
  intros ws hs PBL ILEN OCAP tot0 b D. pose proof (co_cfg _ _ _ _ _ _ _ D) as C. pose proof (co_inv _ _ _ _ _ _ _ D) as I.
  pose proof (di_po0 _ _ _ _ I) as P. pose proof (di_bs _ _ _ _ I) as B. pose proof (di_look _ _ _ _ I) as L.
  pose proof (di_cty _ _ _ _ I) as CT. pose proof (cf_wl _ C) as Wl. pose proof (cf_pl _ C) as Pl. pose proof (cf_hl _ C) as Hl.
  destruct CT as [_ _ _ _ _ _ _ _ _ Cw Cp Ch _].
  destruct b; cbn in *. split; [exact P|]. split; [exact B|]. split; [exact L|].
  unfold dcells. split; [| split].
  - intros i Hi. apply Cw. rewrite Wl. exact Hi.
  - intros i Hi. apply Cp. rewrite Pl. exact Hi.
  - intros i Hi. apply Ch. rewrite Hl. exact Hi.
Qed.

(** the blocks keep the record pointer *)
Lemma bb_gzhead : forall a f, blocks_cond a f = true -> ds_gzhead (fst (blocks_body a f)) = ds_gzhead a.
Proof.
  intros a f BC. pose proof (ZdDeflInvG11U.bb_gz0 a f BC) as E.
  pose proof (DeflateGzSw3.gzsw_deflate_blocks (set_gzhead a 0) f (ds_gzhead a)) as E2.
  rewrite gz_back, gz_same in E2. pose proof (deflate_blocks_eq a f) as E3. rewrite BC in E3. rewrite <- E3, E2.
  unfold DeflateGzSw0.gzP. cbn [fst]. destruct (fst (deflate_blocks (set_gzhead a 0) f)); reflexivity.
Qed.

(** hn keeps the window geometry *)
Lemma hn_geom : forall s, ds_window_size (ZdDeflInvGU.hn s) = ds_window_size s /\ ds_w_size (ZdDeflInvGU.hn s) = ds_w_size s
  /\ ds_hash_size (ZdDeflInvGU.hn s) = ds_hash_size s /\ ds_lit_bufsize (ZdDeflInvGU.hn s) = ds_lit_bufsize s
  /\ ds_matches (ZdDeflInvGU.hn s) = ds_matches s /\ arr_len (ds_head (ZdDeflInvGU.hn s)) = arr_len (ds_head s).
Proof.
  intros s. unfold ZdDeflInvGU.hn, ZdDeflInvGU.hs. destruct (ZdDeflInvGU.hz s); unfold ZdDeflInvGU.zb, ZdDeflInvGU.sg;
    destruct s; repeat split.
Qed.

(** blocks_cond reads only fields the twins share *)
Lemma bc_dcoreq : forall a1 a2 f, dcoreq a2 = dcoreq a1 -> blocks_cond a2 f = blocks_cond a1 f.
Proof.
  intros a1 a2 f E. unfold dcoreq in E. unfold blocks_cond.
  destruct a1, a2; cbn in *. injection E; intros. subst. reflexivity.
Qed.

Theorem deq_deflate_gz : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> HWI ds1 -> 512 <= ds_lit_bufsize ds1 * 4 -> ZdDeflInvGU.DIG ds1 -> ds_gzhead ds1 <> 0 ->
  (ds_status ds1 <> FINISH_STATE -> ds_wrap ds1 = 2) -> zcall_ok zc -> DADLER2 (ds_wrap ds1) (zs_adler (zc_strm zc)) ->
  0 <= f < 16 -> ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  LFw (set_strm ds1 (cstrm_of_call zc)) -> gzp gzh ds1 ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ HW HP DG G W ZC AD HF BY L GP.
  pose proof DQ as (DR & HZ0 & _ & _ & _ & _ & _ & GZ0).
  pose proof (proj1 DR) as CORE. unfold dcoreq in CORE. injection CORE; intros.
  pose proof DG as (DI0 & _). pose proof DI0 as (C0 & I0).
  pose proof (hn_geom ds1) as (Gws & Gw & Gh & Gl & Gm & Ghl).
  (* zlib 1.4 (the HZ restatement): the pair of the results is ZdPhDeflU's row (every level); what is left is every
     other conjunct, proved below with the pair as a premise *)
  pose proof (ZdPhDeflU.hz14_deflate_gz gzh ds1 ds2 zc f DR HZ0 HP DG G W ZC AD BY) as HZR.
  enough (GOAL : snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
                 /\ (HZ14 (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)) ->
                     DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f))))
    by (destruct GOAL as [GE GD]; exact (conj GE (GD HZR))).
  clear HZR.
  (* the in-call invariant of the first twin's run *)
  pose proof (ZdDeflInvG12U.DIG_entry ds1 zc DG ZC AD) as Hc.
  pose proof (ZdDeflInvG11U.DIGc_core_g _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f gzh (set_strm ds1 (cstrm_of_call zc))
                BY Hc ltac:(destruct ds1; exact G) ltac:(destruct ds1; exact W)) as (RI & _).
  unfold deflate_gm in *. cbv zeta in *.
  set (st := cstrm_of_call zc) in *.
  assert (DS : DREL (set_strm ds1 st) (set_strm ds2 st)) by (apply set_strm_relh; exact DR).
  pose proof (wp_strm ds1 st) as WS1. pose proof (wp_strm ds2 st) as WS2.
  assert (G1 : gzp gzh (set_strm ds1 st)) by (apply gzp_strm; exact GP).
  assert (GZ1 : DeflateDeqGz.GZE (set_strm ds1 st) (set_strm ds2 st)) by (apply gze_strm; apply gze_deq_gze; exact GZ0).
  set (s1 := set_strm ds1 st) in *. set (s2 := set_strm ds2 st) in *.
  rewrite !deflate_core_g_front in *.
  pose proof (front_twin_w gzh 0 s1 s2 f DS GZ1 G1 L) as T.
  pose proof (wk_front gzh s1 f) as WF1. pose proof (wk_front gzh s2 f) as WF2.
  pose proof (ZdDeflInvG10U.DIGc_front _ _ _ _ _ _ HP gzh s1 f BY Hc ltac:(unfold s1; destruct ds1; exact G)
                ltac:(unfold s1; destruct ds1; exact W)) as FR1.
  destruct (front_spec_g gzh s1 f) as [a1 c1 | a1 | a1] eqn:F1;
    destruct (front_spec_g gzh s2 f) as [a2 c2 | a2 | a2]; cbn [FR fo_st] in T, WF1, WF2; try contradiction.
  - (* a return before the blocks: the window fields as they were *)
    destruct T as (-> & DA & PA & GA). cbn [fst snd].
    pose proof (dr_ctl _ _ _ DA) as (_ & _ & _ & _ & _ & Em & _). rewrite Em. split; [reflexivity|]. intros _.
    apply (deqs_frame ds1 ds2 a1 a2 DQ DA); [congruence | congruence | exact PA | exact GA].
  - (* the blocks, on the record-free copies *)
    destruct T as (DA & FA). cbn [ZdDeflInvG10U.FRG] in FR1. destruct FR1 as (Ha1 & St1 & P1 & Po1 & F5 & BC1).
    pose proof (dr_ctl _ _ _ DA) as (Es & Ep & Epo & _ & _ & Em & _).
    assert (qH41 : ZdDeflInvGU.hdr4 (ds_status a1) = false) by (rewrite St1; reflexivity).
    pose proof Ha1 as (Dh1 & _). rewrite (ZdDeflInvG11U.hn_gz0 a1 P1 qH41) in Dh1.
    assert (BC2 : blocks_cond a2 f = true).
    { rewrite (bc_dcoreq a1 a2 f (proj1 DA)). exact BC1. }
    set (c1 := set_gzhead a1 0) in *. set (c2 := set_gzhead a2 0).
    assert (DC : DREL c1 c2) by (apply set_gzhead_relh; exact DA).
    assert (qSt : ds_status c1 = BUSY_STATE) by (unfold c1; destruct a1; exact St1).
    pose proof (conj Dh1 (conj (eq_trans (eq_refl (ds_pending c1)) ltac:(unfold c1; destruct a1; exact P1))
                               ltac:(unfold c1; destruct a1; exact Po1))) as qZB.
    assert (qWa : wproj a1 = wproj ds1) by congruence.
    assert (qWs : ds_window_size a1 = ds_window_size ds1).
    { pose proof (cf_wsz _ (co_cfg _ _ _ _ _ _ _ Dh1)) as X1. pose proof (cf_wsz _ C0) as X0.
      rewrite Gws, Gw in X0. replace (ds_window_size c1) with (ds_window_size a1) in X1 by (unfold c1; destruct a1; reflexivity).
      replace (ds_w_size c1) with (ds_w_size a1) in X1 by (unfold c1; destruct a1; reflexivity).
      unfold wproj in qWa. injection qWa as _ _ _ _ _ _ _ _ _ Ew _ _. rewrite X1, X0, Ew. reflexivity. }
    assert (qHW : HWI c1) by (unfold c1; apply hwi_gz; exact (hwi_frame ds1 a1 HW qWa qWs)).
    pose proof (blocks_body_rel_any _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f HF smatch_mid_holds slit_mid_holds
                  stail_mid_holds c1 c2 DC qHW qZB qSt ltac:(lia)) as qR.
    destruct (blocks_inv _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f HF c1 qZB qSt ltac:(lia)) as (_ & qBP).
    unfold c1, c2 in qR, qBP.
    rewrite (ZdDeflInvG11U.bb_gz0 a1 f BC1) in qR, qBP. rewrite (ZdDeflInvG11U.bb_gz0 a2 f BC2) in qR.
    pose proof (bb_gzhead a1 f BC1) as qG1. pose proof (bb_gzhead a2 f BC2) as qG2.
    assert (qGa : ds_gzhead a2 = ds_gzhead a1).
    { pose proof (proj1 DA) as X. unfold dcoreq in X. clear - X. destruct a1, a2; cbn in X |- *. injection X; intros. congruence. }
    pose proof (ZdHdrpU.blocks_body_st a1 f ltac:(rewrite St1; exact ZdHdrpU.nhdr_busy)) as qNB.
    assert (qLv : ds_level (fst (blocks_body a1 f)) = ds_level a1).
    { pose proof (lvk_deflate_blocks a1 f) as X. rewrite (deflate_blocks_eq a1 f), BC1 in X. unfold lvk in X.
      injection X; intros; assumption. }
    assert (qLa : ds_level a1 = ds_level ds1) by (unfold wproj in qWa; injection qWa; intros; assumption).
    destruct (blocks_body a1 f) as [b1 o1]; destruct (blocks_body a2 f) as [b2 o2]; cbn [fst snd] in *.
    destruct qR as (qRo & qRd & qRh). cbn [fst snd] in qRo, qRd, qRh.
    assert (qDB : DREL b1 b2).
    { pose proof (set_gzhead_relh 0 _ _ (ds_gzhead a1) qRd) as X. rewrite !gz_back in X.
      replace (ds_gzhead a1) with (ds_gzhead b1) in X by congruence. rewrite (gz_same b1) in X.
      replace (ds_gzhead b1) with (ds_gzhead b2) in X by congruence. rewrite (gz_same b2) in X. exact X. }
    apply hwi_gz in qRh.
    assert (qGz : forall t1 t2, ds_status t1 = ds_status b1 -> deq_gze t1 t2).
    { intros t1 t2 E. unfold deq_gze. rewrite E. destruct qNB as (_ & N1 & N2 & N3 & _).
      intros [X|[X|X]]; contradiction. }
    subst o2. destruct o1 as [rc|].
    + (* the blocks return *)
      cbn [fst snd]. pose proof (dr_ctl _ _ _ qDB) as (_ & _ & _ & _ & _ & qEm & _). rewrite qEm.
      split; [reflexivity|]. intros HZR. destruct qBP as (qD1 & _).
      destruct (dc_gz_facts _ _ _ _ _ _ b1 qD1) as (qPo & qBs & qLk & qDc).
      apply DEQs_mk; [exact qDB | exact HZR | exact qPo | exact qBs | exact qLk | exact qDc | | exact (qGz b1 b2 eq_refl)].
      destruct qRh as (X & _). lia.
    + (* the tail after the blocks *)
      destruct qBP as (qD1 & qP & qPo & qSN & qSF & qSB & _).
      pose proof (dcore_basics _ _ _ _ _ _ HP _ qD1) as (_ & qPB & qPbs & qLb & _ & _ & _ & qBv & _).
      pose proof (co_call _ _ _ _ _ _ _ qD1) as qCL.
      assert (qFO : FO b1).
      { unfold FO. destruct qCL. destruct b1; cbn in *. split; [exact qP|]. split; [exact qPo|]. split; [exact qBv|].
        split; [congruence|]. split; [lia|]. split; [assumption|].
        destruct (Z.eq_dec f Z_FINISH) as [E|E]; [right; exact (qSF E) | left; exact (qSB E)]. }
      pose proof (tail_twin 0 b1 b2 f qDB qFO) as (qE & qDT & qPT).
      pose proof (wk_tail b1 f) as qWT. unfold wkeep in qWT. pose proof (tail_status b1 f) as qTS.
      destruct (dc_gz_facts _ _ _ _ _ _ b1 qD1) as (_ & qBs & qLk & qDc).
      destruct (core_tail b1 f) as [t1 r1]; destruct (core_tail b2 f) as [t2 r2]; cbn [fst snd] in *.
      pose proof (dr_ctl _ _ _ qDT) as (_ & _ & _ & _ & _ & qEm2 & _). rewrite qEm2, qE. split; [reflexivity|].
      intros HZR.
      unfold wproj in qWT. injection qWT as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins.
      apply DEQs_mk; [exact qDT | exact HZR | exact qPT | rewrite Wbs, Wss; exact qBs | rewrite Wlk; exact qLk
        | unfold dcells in *; rewrite Wwin, Wprev, Whead, Wws, Whs; exact qDc | | exact (qGz t1 t2 qTS)].
      rewrite Wss, Whw. destruct qRh as (X & _). lia.
  - (* the tail only: the window fields as they were *)
    destruct T as (DA & FA). pose proof (tail_twin 0 a1 a2 f DA FA) as (E & DT & PT).
    pose proof (wk_tail a1 f) as WT1. pose proof (wk_tail a2 f) as WT2. unfold wkeep in WT1, WT2.
    pose proof (tail_status a1 f) as TS1. pose proof FA as (_ & _ & _ & _ & _ & _ & FS).
    destruct (core_tail a1 f) as [b1 r1]; destruct (core_tail a2 f) as [b2 r2]; cbn [fst snd] in *.
    pose proof (dr_ctl _ _ _ DT) as (_ & _ & _ & _ & _ & Em & _). rewrite Em, E. split; [reflexivity|]. intros _.
    apply (deqs_frame ds1 ds2 b1 b2 DQ DT); [congruence | congruence | exact PT | apply gze_of_busy; rewrite TS1; exact FS].
Qed.

(** LFw of a call's run state, from FG's in-call invariant *)
Lemma LFw_of_DIGc : forall ws hs PBL ILEN OCAP tot0 s, 512 <= PBL -> ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s ->
  (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> LFw s.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s HP Hs W. pose proof Hs as (D & B & BB & HH & GZ).
  pose proof (dcore_basics _ _ _ _ _ _ HP _ D) as (_ & qPB & qPbs & qLb & qPp & qPo & qPop & qBv & _ & _ & _ & _ & _ & qAo & _).
  pose proof (ZdDeflInvG7U.hn_fields s) as (Fp & Fo & _ & Fm & Fw & Fz).
  assert (Eb : ds_pending_buf (ZdDeflInvGU.hn s) = ds_pending_buf s)
    by (unfold ZdDeflInvGU.hn, ZdDeflInvGU.hs; destruct (ZdDeflInvGU.hz s); unfold ZdDeflInvGU.zb, ZdDeflInvGU.sg; destruct s; reflexivity).
  rewrite Fp in qPp. rewrite Fo in qPo. rewrite Fp, Fo in qPop. rewrite Fz in qPbs. rewrite Eb in qLb. rewrite Fm in qAo.
  pose proof (di_po0 _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as P0. rewrite Fp, Fo in P0.
  pose proof (di_pobv _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as PB. rewrite Fo in PB.
  assert (BITS : (ZdDeflInvGU.hz s = true /\ ds_bi_valid s < 8)
                 \/ (ZdDeflInvGU.hz s = false /\ ds_bi_valid (ZdDeflInvGU.hn s) = ds_bi_valid s)).
  { destruct (ZdDeflInvGU.hz s) eqn:Z.
    - left. split; [reflexivity | exact (ZdDeflInvG7U.hz_bits _ _ _ _ _ _ s Hs Z)].
    - right. split; [reflexivity|]. unfold ZdDeflInvGU.hn. rewrite Z. unfold ZdDeflInvGU.hs, ZdDeflInvGU.sg. destruct s; reflexivity. }
  unfold LFw. split; [exact qPo|]. split; [exact qPp|]. split; [rewrite qPbs; lia|]. split; [rewrite qPbs, qLb; reflexivity|].
  split; [rewrite qPbs; lia|]. split; [rewrite qPbs; lia|]. split; [exact B|].
  split; [destruct BITS as [(_ & X) | (_ & X)]; [right; exact X | left; rewrite X in qPop; rewrite qPbs; exact qPop]|].
  split; [intros X; destruct BITS as [(_ & Y) | (_ & Y)]; [exact Y | rewrite <- Y; exact (PB X)]|].
  split; [exact P0|]. split; [exact qAo|].
  intros X. destruct (ZdDeflInvGU.hdr4 (ds_status s)) eqn:H4; [exact (proj1 (HH eq_refl))|].
  destruct X as [X | [X | X]].
  - exfalso. assert (S2 : ds_status (ZdDeflInvGU.hn s) = INIT_STATE) by (rewrite ZdDeflInvGU.hn_status, X; reflexivity).
    pose proof (di_initw _ _ _ _ (co_inv _ _ _ _ _ _ _ D) S2) as Y. rewrite Fw in Y.
    rewrite (W ltac:(rewrite X; discriminate)) in Y. lia.
  - exact (GZ X).
  - exfalso. unfold ZdDeflInvGU.hdr4 in H4. destruct X as [X | [X | [X | X]]]; rewrite X in H4; discriminate H4.
Qed.
