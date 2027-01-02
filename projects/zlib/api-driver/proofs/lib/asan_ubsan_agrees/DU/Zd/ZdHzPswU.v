(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 4 on the RDI side): deflateParams' switch keeps the
   RDI text, from the NEW level-0 clause. The twin of                           / rdi_params_switch, which take
   ZdRdiStmtU.HZ1 = the first half of the OLD HZ (hc_inv on the raw arrays at strstart + matches * w_size).
   HZ1 cannot be had from the new pair (ZdHzNewU.HZ14): with one slide pending the new clause reads the arrays
   through the pending slide and says nothing of the entries the slide kills. So:
   - [HZ1v]: the first clause of ZdHzNewU.HZn (hc_inv over the views at strstart); [hz1v_of_hz14];
   - [hc_inv_view_slide16]: ZdHzSwitchU.hc_inv_view_slide from the u16 range of the cells (DI's di_cty) in place
     of strstart <= 65536, which DI does not carry;
   - [DI_switch14]: DI_switch with HZ1v; from level 0 with one slide pending the slid arrays carry the SAME
     inserted set (hc_inv_view_slide16; the old proof moved the set down with DeflateInvHash.hc_inv_slide);
   - [RDI_PARAMS_SWITCH14] and its proof [rdi_params_switch14]: ZdRdiStmtU.RDI_PARAMS_SWITCH with HZ1v for HZ1.
   AT THE FLIP ZdRdiStmtU.HZ1 takes HZ1v's body (a statement change of RDI_PARAMS_SWITCH; citers ZdParamsU,
   ZdParamsP, and s3's DUA/Zd/ZdParamsA9, which states its own copy HZ1A). A LEAF; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateParams DeflateInv DeflateInvKeep DeflateInvHash
     RefDeflateRel DeflateDeqLz DeflInvTally FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdHzNewU ZdHzDefl0U ZdHzSwitchU.
Import ListNotations.
Local Open Scope Z_scope.

(** the level-0 hash on one state, through the pending slide: HZn's first clause *)
Definition HZ1v (ds : deflate_state) : Prop :=
  ds_level ds = 0 -> 0 <= ds_matches ds < 2 ->
  exists Ins, DeflateInvHash.hc_inv Ins (ds_strstart ds) (ds_w_size ds)
                (pend_view (ds_matches ds) (ds_w_size ds) (ds_hash_size ds) (ds_head ds))
                (pend_view (ds_matches ds) (ds_w_size ds) (ds_w_size ds) (ds_prev ds)) (ds_hash_size ds).

Lemma hz1v_of_hz14 : forall X Y, HZ14 X Y -> HZ1v X.
Proof. intros X Y [HN _] L M. destruct (HN L M) as (Ins & HC & _). exists Ins. exact HC. Qed.

(** hc_inv over the views gives hc_inv over the slid arrays, from the u16 range of the cells *)
Lemma hc_inv_view_slide16 : forall (Ins : Z -> Prop) str ws head prev hs,
  DeflateInvHash.hc_inv Ins str ws (pend_view 1 ws hs head) (pend_view 1 ws ws prev) hs ->
  0 < ws -> 0 <= hs <= arr_len head -> ws <= arr_len prev ->
  (forall j, 0 <= j < hs -> 0 <= arr_get head j < 65536) ->
  (forall j, 0 <= j < ws -> 0 <= arr_get prev j < 65536) ->
  DeflateInvHash.hc_inv Ins str ws (slide_hash_loop (Z.to_nat hs) head hs ws)
    (slide_hash_loop (Z.to_nat ws) prev ws ws) hs.
Proof.
  intros Ins str ws head prev hs (H1 & H2 & H3) Wp Hs Lp UH UP.
  assert (WV : forall v, 0 <= v < 65536 ->
            wrap16 (if ws <=? v then v - ws else 0) = (if ws <=? v then v - ws else 0)).
  { intros v Hv. apply wrap16_small. destruct (Z.leb_spec ws v); lia. }
  split; [exact H1 | split].
  - intros h Hh. rewrite (slide_cell_in head hs ws h Hs Hh), pend_view_1_get, (WV _ (UH h Hh)).
    pose proof (H2 h Hh) as Q. rewrite pend_view_1_get in Q. exact Q.
  - intros p Ip Win.
    assert (Mi : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia).
    rewrite (slide_cell_in prev ws ws (p mod ws) ltac:(lia) Mi), pend_view_1_get, (WV _ (UP _ Mi)).
    pose proof (H3 p Ip Win) as Q. rewrite pend_view_1_get in Q. exact Q.
Qed.

(** DI through the switch (ZdRdiPswU.DI_switch with HZ1v) *)
Lemma DI_switch14 : forall ds l st, DeflateInv.DI ds -> HZ1v ds -> ZdRdiDefU.r_lz0s ds ->
  0 <= l <= 9 -> 0 <= st <= Z_FIXED -> swcc ds l st ->
  DeflateInv.DI (DeflateParams.deflateParams_switch ds l st).
Proof.
  intros ds l st DI0 HZ LZ LR SR CC. pose proof DI0 as [C D].
  pose proof (DeflateInv.cf_hl _ C) as HL. pose proof (DeflateInv.cf_pl _ C) as PL.
  pose proof (DeflateInv.cf_hsize _ C) as HS. pose proof (DeflateInv.cf_wsize _ C) as WS.
  pose proof (DeflateInv.cf_hbits _ C) as HB. pose proof (DeflateInv.cf_wbits _ C) as WB.
  pose proof (DeflateInv.cf_table _ C) as TB.
  pose proof (DeflateInv.di_cty _ _ _ _ D) as CT.
  pose proof (DeflateInvKeep.ct_head _ CT) as CTH. pose proof (DeflateInvKeep.ct_prev _ CT) as CTP.
  pose proof (DeflateInv.di_hash _ _ _ _ D) as HH. pose proof (DeflateInv.di_matches _ _ _ _ D) as MT.
  pose proof (DeflateInv.di_str _ _ _ _ D) as STR.
  unfold DeflateInv.zin in CTH, CTP, HH, MT, STR. ZdDeqBaseU.pj_in CTH. ZdDeqBaseU.pj_in CTP.
  ZdDeqBaseU.pj_in MT. ZdDeqBaseU.pj_in STR.
  assert (HSP : 0 < ds_hash_size ds) by (rewrite HS; apply Z.pow_pos_nonneg; lia).
  assert (WSP : 0 < ds_w_size ds) by (rewrite WS; apply Z.pow_pos_nonneg; lia).
  assert (SR4 : 0 <= st <= 4) by (unfold Z_FIXED in SR; lia).
  rewrite sw_form.
  destruct (Z.eqb_spec (ds_level ds) l) as [EL|NEL].
  - (* the level kept: only the strategy changes *)
    split.
    + apply dcfg_swU; [exact C | exact HL | exact PL | | exact LR | exact SR4]. rewrite <- EL. exact TB.
    + apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
      intros Hl. rewrite <- EL in Hl. exact (HH Hl).
  - destruct (configuration_table l) as [[[g lz] n] c] eqn:ECT.
    pose proof (DeflateInv.cfg_table_ok l LR) as TOK. rewrite ECT in TOK.
    assert (OK : DeflateInv.cfg_okt g lz n c l) by exact TOK.
    destruct ((ds_level ds =? 0) && negb (ds_matches ds =? 0)) eqn:EZ.
    + apply andb_true_iff in EZ as [L0 M0]. apply Z.eqb_eq in L0. apply negb_true_iff, Z.eqb_neq in M0.
      destruct (Z.eqb_spec (ds_matches ds) 1) as [M1|M1].
      * (* from level 0 with one slide pending: slide_hash; the slid arrays carry the views' set *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite slh_len; exact HL | rewrite slp_len; exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | apply slh_u16; [exact HL| lia| exact CTH]
             | apply slp_u16; [exact PL| lia| exact CTP] |].
           intros Hl. destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M1 in HC.
           exists Ins. rewrite Z.add_0_r. unfold slh, slp.
           apply hc_inv_view_slide16;
             [ exact HC | exact WSP | lia | lia | intros j Hj; apply CTH; lia | intros j Hj; apply CTP; lia ].
      * (* from level 0 with two matches: clear_hash *)
        apply DI_set_slid. split.
        -- apply dcfg_swU; [exact C | rewrite clrh_len; exact HL | exact PL | exact OK | exact LR | exact SR4].
        -- apply dinv_sw_gen;
             [ exact DI0 | exact LZ | exact LR | exact CC | lia | exact (clrh_u16 ds HL) | exact CTP |].
           intros Hl. exists (fun _ => False). apply DeflateInvHash.hc_inv_empty.
           intros j Hj. exact (clrh_get ds j HL Hj).
    + (* the tables kept *)
      split.
      * apply dcfg_swU; [exact C | exact HL | exact PL | exact OK | exact LR | exact SR4].
      * apply dinv_sw_gen; [exact DI0 | exact LZ | exact LR | exact CC | exact MT | exact CTH | exact CTP |].
        intros Hl. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0].
        -- assert (M0 : ds_matches ds = 0).
           { rewrite L0 in EZ. cbn [Z.eqb andb] in EZ. apply negb_false_iff, Z.eqb_eq in EZ. exact EZ. }
           destruct (HZ L0 ltac:(lia)) as (Ins & HC). rewrite M0, !pend_view_0 in HC.
           exists Ins. rewrite Z.add_0_r. exact HC.
        -- exact (HH L0).
Qed.

(** ZdRdiStmtU.RDI_PARAMS_SWITCH with HZ1v for HZ1 *)
Definition RDI_PARAMS_SWITCH14 : Prop :=
  forall (ds : deflate_state) (z : zstrm) (level strategy : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> HZ1v ds -> 0 <= level <= 9 -> 0 <= strategy <= Z_FIXED ->
    ((negb (strategy =? ds_strategy ds) || negb (DeflateParams.cfg_func level =? DeflateParams.cfg_func (ds_level ds)))
       = true -> ds_strstart ds = ds_block_start ds /\ ds_lookahead ds = 0 /\ (level = 0 -> ds_sym_next ds = 0)) ->
    ZdRdiDefU.dsk_rdi (DeflateParams.deflateParams_switch ds level strategy) z.

Theorem rdi_params_switch14 : RDI_PARAMS_SWITCH14.
Proof.
  intros ds z level strategy R4 RD HZ LR SR CC.
  change (swcc ds level strategy) in CC.
  destruct RD as (DW & DI0 & DG & HW & DA & LZ).
  pose proof (sw_keep ds level strategy)
    as (KL & KS & KG & KW & KST & KSS & KBS & KLA & KHW & KWS & KML & KPL & KMA & KP & KBV & KBB & KSN).
  (* the old level's range, from DI or from the header's DI *)
  assert (LvR : 0 <= ds_level ds <= 9).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G|G].
    - exact (DeflateInv.cf_level _ (proj1 (DI0 G))).
    - destruct (DG G) as ((DIG & _) & _). pose proof (DeflateInv.cf_level _ (proj1 DIG)) as X.
      pose proof (rhn_keep ds) as (E & _). rewrite E in X. exact X. }
  split; [| split; [| split; [| split; [| split]]]].
  - (* dwf *) intros G. rewrite KG in G. exact (dwf_switch ds level strategy (DW G) LR SR).
  - (* DI *) intros G. rewrite KG in G. exact (DI_switch14 ds level strategy (DI0 G) HZ LZ LR SR CC).
  - (* a header record: DIG through r_hn, the wrap facts kept *)
    intros G. rewrite KG in G. destruct (DG G) as ((DIG & BV & BB & H4 & GZ) & FW & W2).
    rewrite KST, KW. split; [| split; [exact FW| exact W2]].
    pose proof (rhn_keep ds) as (EL & EM & ES & ESS & EBS & ELA & ESN & EWS & EH & EP & EHS & EML & EPL & EMA).
    unfold ZdRdiDefU.r_DIG. rewrite rhn_sw, KBV, KBB, KST, KSN, KW.
    split; [| split; [exact BV| split; [exact BB| split; [exact H4| exact GZ]]]].
    apply DI_switch14; [exact DIG | | | exact LR | exact SR |].
    + unfold HZ1v. rewrite EL, EM, ESS, EWS, EH, EP, EHS. exact HZ.
    + unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite EML, EPL, ELA, EL, ES, EMA, EBS, ESS. exact LZ.
    + unfold swcc. rewrite ES, EL, ESS, EBS, ELA, ESN. exact CC.
  - (* HWI *)
    unfold DeflateDeqLz.HWI. rewrite KSS, KLA, KHW, KWS, KL. destruct HW as (HW1 & HW2). split; [exact HW1|].
    intros Hl Hla. destruct (Z.eq_dec (ds_level ds) 0) as [L0|L0]; [| exact (HW2 L0 Hla)].
    exfalso.
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & LA & _)|(_ & E0 & _)]; [unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in Hla; lia|].
    exact (Hl (proj2 E0 L0)).
  - (* the stream's adler: the wrap is kept *) rewrite KW. exact DA.
  - (* LZ0s: the lengths and the pending match are kept; the slow class may change only with no lookahead *)
    unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat. rewrite KML, KPL, KLA, KMA, KBS, KSS, KL, KS.
    pose proof LZ as (LZ1 & LZ2 & LZ3 & LZ4 & LZ5). unfold ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in LZ3.
    split; [exact LZ1|]. split; [exact LZ2|]. split; [| split; [exact LZ4| exact LZ5]].
    intros [LA|NS]; [exact (LZ3 (or_introl LA))|].
    destruct (sw_cases ds level strategy LvR LZ LR CC) as [(_ & _ & _ & ML & PL & _)|(EST & _ & _ & E2)].
    + split; [exact ML|]. unfold MIN_MATCH in *. lia.
    + apply LZ3. right. intros (L4 & LS). apply NS. split; [exact (proj2 E2 L4)| rewrite EST; exact LS].
Qed.
