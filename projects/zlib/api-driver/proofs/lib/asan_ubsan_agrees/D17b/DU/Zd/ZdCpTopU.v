(*              (C', the budget through deflate_gm,           ): one deflate() call raises strstart - block_start +
   lookahead by at most the call's input, above a floor of one window:
     span' + lookahead' <= max (span + lookahead) 2^16 + zlength inb.
   At a nonzero level, phi = span + lookahead + avail_in does not rise (ZdCpCoreU) and the result's avail_in is
   nonnegative (DeflInvCore's dcore of the result). At level 0 the result's span and lookahead sit inside the window:
   its DI (or DIG's normalized copy) has 0 <= block_start and strstart + lookahead <= 2 w_size <= 2^16. The premises are
   RDI_DEFLATE's, word for word, so a deflate() arm holding one holds the other. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvMain DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdCpPrimU ZdCpFrontU ZdCpCoreU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDeflStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG11U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflGzU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdLvKeepU.
Import ListNotations.
Local Open Scope Z_scope.

Definition CPRIME_DEFLATE : Prop :=
  forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (inb : list Z) (out_cap flush : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false -> DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    ds_strstart (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
      - ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
      + ds_lookahead (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    <= Z.max (ds_strstart ds - ds_block_start ds + ds_lookahead ds) (2^16) + zlength inb.

(** the front hands the blocks a state they run on *)
Lemma front_blocks_cond : forall gzh s f t, front_spec_g gzh s f = FrontBlocks t -> blocks_cond t f = true.
Proof.
  intros gzh s f t. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|]; [discriminate |].
  destruct (f2_spec s f) as [a c | a | a]; [discriminate | |].
  - destruct (f3g_spec gzh a) as [b [rc|]]; [discriminate |]. unfold blocks_or_idle.
    destruct (blocks_cond b f) eqn:BC; [intros E; injection E as <-; exact BC |].
    destruct (f =? Z_NO_FLUSH); discriminate.
  - unfold blocks_or_idle. destruct (blocks_cond a f) eqn:BC; [intros E; injection E as <-; exact BC |].
    destruct (f =? Z_NO_FLUSH); discriminate.
Qed.

(** deflate_core_g keeps the level: the front and the tail by pf5, the blocks by ZdLvKeepU's lvk *)
Lemma level_core_g : forall gzh s f, ds_level (fst (deflate_core_g gzh s f)) = ds_level s.
Proof.
  intros gzh s f. rewrite deflate_core_g_front. pose proof (p5_front_g f gzh s) as QF.
  pose proof (front_blocks_cond gzh s f) as FB.
  destruct (front_spec_g gzh s f) as [a rc | t | t]; destruct (pf5_phi _ _ QF) as (_ & _ & L).
  - exact L.
  - pose proof (FB t eq_refl) as BC.
    pose proof (ZdLvKeepU.lvk_deflate_blocks t f) as K. rewrite deflate_blocks_eq, BC in K.
    unfold ZdLvKeepU.lvk in K.
    destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in K |- *; injection K as _ _ _ _ _ _ _ _ K; [congruence |].
    destruct (pf5_phi _ _ (p5_tail s2 f)) as (_ & _ & T). congruence.
  - destruct (pf5_phi _ _ (p5_tail t f)) as (_ & _ & T). congruence.
Qed.

(** at level 0, DI keeps the span and the lookahead inside the window *)
Lemma win_DI : forall s, DI s -> ds_level s = 0 -> ds_strstart s - ds_block_start s + ds_lookahead s <= 2^16.
Proof.
  intros s [C I] L0.
  pose proof (di_bs0 _ _ _ _ I) as BS0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_look _ _ _ _ I) as LK.
  assert (E : ds_strstart (zin s) = ds_strstart s /\ ds_block_start (zin s) = ds_block_start s
              /\ ds_level (zin s) = ds_level s /\ ds_lookahead (zin s) = ds_lookahead s /\ ds_w_size (zin s) = ds_w_size s)
    by (destruct s; repeat split).
  destruct E as (E1 & E2 & E3 & E4 & E5). rewrite ?E1, ?E2, ?E3, ?E4, ?E5 in *.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS.
  assert (W15 : ds_w_size s <= 2 ^ 15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  specialize (BS0 L0). lia.
Qed.

(** a deflate() result at level 0: its dsk_rdi gives DI, or DIG's normalized copy with the same three fields *)
Lemma win_rdi : forall r z, ZdRdiDefU.dsk_rdi r z -> ds_level r = 0 ->
  ds_strstart r - ds_block_start r + ds_lookahead r <= 2^16.
Proof.
  intros r z (_ & D0 & DG & _) L0.
  destruct (Z.eq_dec (ds_gzhead r) 0) as [G | G]; [exact (win_DI r (D0 G) L0) |].
  destruct (DG G) as ((DI1 & _) & _).
  assert (E : ds_strstart (ZdRdiDefU.r_hn r) = ds_strstart r /\ ds_block_start (ZdRdiDefU.r_hn r) = ds_block_start r
              /\ ds_lookahead (ZdRdiDefU.r_hn r) = ds_lookahead r /\ ds_level (ZdRdiDefU.r_hn r) = ds_level r)
    by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
        destruct (ZdRdiDefU.r_hz r); destruct r; repeat split).
  destruct E as (E1 & E2 & E3 & E4). pose proof (win_DI _ DI1 ltac:(rewrite E4; exact L0)) as W. lia.
Qed.

Theorem cprime_deflate_ok : CPRIME_DEFLATE.
Proof.
  intros gzh ds z inb out_cap f R4 RD TI TO DT BYR IL OC FL BAD HP NUL BYX.
  assert (ZM : 0 <= zlength inb) by apply zlength_nonneg.
  destruct (Z.eq_dec (ds_level ds) 0) as [L0 | L0].
  { (* level 0: the result sits in the window *)
    pose proof (ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap f R4 RD TI TO DT BYR IL OC FL BAD HP NUL BYX) as RR.
    assert (LR : ds_level (fst (deflate_gm gzh ds (mkZCall inb out_cap z) f)) = 0)
      by (rewrite ZdDeflResGU.gm_fstG, level_core_g; destruct ds; exact L0).
    pose proof (win_rdi _ _ RR LR). lia. }
  (* a nonzero level: phi does not rise from the call state *)
  rewrite !ZdDeflResGU.gm_fstG.
  set (zc := mkZCall inb out_cap z) in *.
  set (s0 := set_strm ds (cstrm_of_call zc)).
  assert (PH0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi s0 = ds_strstart ds - ds_block_start ds + ds_lookahead ds + zlength inb)
    by (unfold s0, zc; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi, span, ain; destruct ds; reflexivity).
  assert (L0' : ds_level s0 <> 0) by (unfold s0; destruct ds; exact L0).
  assert (HF : 0 <= f < 16) by (unfold Z_NO_FLUSH, Z_TREES in FL; lia).
  destruct RD as (DW & D0 & DG & HW & AD & _).
  assert (ZC : zcall_ok zc).
  { unfold zc. unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. destruct AD as (A0 & _).
    split; [repeat split; lia |]. split; [lia |]. split; [lia | exact BYR]. }
  assert (GOAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi (fst (deflate_core_g gzh s0 f)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi s0
                 /\ 0 <= cs_avail_in (ds_strm (fst (deflate_core_g gzh s0 f)))).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G | G].
    - (* no record: deflate_core from dcore *)
      pose proof (D0 G) as DI0. pose proof DI0 as (C0 & I0).
      pose proof (di_live _ _ _ _ I0) as (N1 & N2 & N3 & N4).
      assert (Ez : ds_status (zin ds) = ds_status ds) by (destruct ds; reflexivity). rewrite Ez in N1, N2, N3, N4.
      pose proof (DeflInvCore.dcore_entry (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds * 4) (zlength inb)
                    out_cap (zs_total_out z) ds zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
      fold s0 in D.
      assert (G0 : ds_gzhead s0 = 0) by (unfold s0; destruct ds; exact G).
      assert (Ns : ds_status s0 = ds_status ds) by (unfold s0; destruct ds; reflexivity).
      rewrite (ZdDeflGzU.deflate_core_g_null gzh s0 f G0); try (rewrite Ns; unfold EXTRA_STATE, NAME_STATE,
        COMMENT_STATE, HCRC_STATE; assumption).
      pose proof (ZdRdiDefl0U.pbl_DI ds DI0) as HP0.
      split; [exact (core_cp0 _ _ _ _ _ _ HP0 f HF s0 D L0') |].
      destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HP0 f HF s0 D)
        as (_ & D1 & _).
      exact (dc_ai _ _ _ _ (DeflInvCore.co_call _ _ _ _ _ _ _ D1)).
    - (* a record: deflate_core_g from DIGc *)
      destruct (DG G) as (DIG0 & W2 & _).
      pose proof (ZdDeflInvG12U.DIG_entry ds zc DIG0 ZC AD) as Hc. fold s0 in Hc.
      assert (G0 : ds_gzhead s0 <> 0) by (unfold s0; destruct ds; exact G).
      assert (W0 : ds_status s0 <> FINISH_STATE -> ds_wrap s0 = 2) by (unfold s0; destruct ds; exact W2).
      assert (HP0 : 512 <= ds_lit_bufsize ds * 4).
      { destruct DIG0 as (DIh & _). pose proof (ZdRdiDefl0U.pbl_DI _ DIh) as P. rewrite ZdRdiDeflU.lbs_hn in P. exact P. }
      pose proof (BYX G) as BY.
      split; [exact (core_cpG _ _ _ _ _ _ HP0 f HF gzh s0 BY Hc G0 W0 L0') |].
      destruct (ZdDeflInvG11U.DIGc_core_g _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HP0 f gzh s0
                  BY Hc G0 W0) as ((D1 & _) & _).
      pose proof (dc_ai _ _ _ _ (DeflInvCore.co_call _ _ _ _ _ _ _ D1)) as A1.
      rewrite ZdDeflInvGU.hn_strm in A1. exact A1. }
  destruct GOAL as (P1 & P2). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi, span, ain in P1, PH0. lia.
Qed.

(** ---------------- the core-level forms (                one lemma for the push arm and deflateParams' inner
    Z_BLOCK call, with avail_in in the measure) ---------------- *)

(** a dcore state at level 0 has its span and lookahead inside the window *)
Lemma win_dc : forall ws hs PBL ILEN OCAP tot0 s, dcore ws hs PBL ILEN OCAP tot0 s -> ds_level s = 0 ->
  span s + ds_lookahead s <= 2^16.
Proof.
  intros ws hs PBL ILEN OCAP tot0 s D L0.
  pose proof (co_cfg _ _ _ _ _ _ _ D) as C. pose proof (co_inv _ _ _ _ _ _ _ D) as I.
  pose proof (di_bs0 _ _ _ _ I L0) as BS0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_look _ _ _ _ I) as LK.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS.
  assert (W15 : ds_w_size s <= 2 ^ 15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  unfold span. lia.
Qed.

(** gzhead 0: deflate_core from a dcore state *)
Theorem cprime_core0 : forall ws hs PBL ILEN OCAP tot0 f s, 512 <= PBL -> 0 <= f < 16 ->
  dcore ws hs PBL ILEN OCAP tot0 s ->
  (ds_level s <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi (fst (deflate_core s f)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi s)
  /\ (ds_level s = 0 -> span (fst (deflate_core s f)) + ds_lookahead (fst (deflate_core s f)) <= 2^16)
  /\ 0 <= ain (fst (deflate_core s f)).
Proof.
  intros ws hs PBL ILEN OCAP tot0 f s HP HF D.
  destruct (DeflInvCore.core_inv _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HP f HF s D)
    as (_ & D1 & _).
  split; [intros L0; exact (core_cp0 _ _ _ _ _ _ HP f HF s D L0) |].
  split; [intros L0; apply (win_dc _ _ _ _ _ _ _ D1); rewrite ZdLvKeepU.level_deflate_core; exact L0 |].
  exact (dc_ai _ _ _ _ (co_call _ _ _ _ _ _ _ D1)).
Qed.

(** a header record: deflate_core_g from a DIGc state *)
Theorem cprime_coreG : forall ws hs PBL ILEN OCAP tot0 f gzh s, 512 <= PBL -> 0 <= f < 16 ->
  ZdDeflInvG3U.bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0 s -> ds_gzhead s <> 0 -> (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
  (ds_level s <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi (fst (deflate_core_g gzh s f)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdCpPrimU.phi s)
  /\ (ds_level s = 0 -> span (fst (deflate_core_g gzh s f)) + ds_lookahead (fst (deflate_core_g gzh s f)) <= 2^16)
  /\ 0 <= ain (fst (deflate_core_g gzh s f)).
Proof.
  intros ws hs PBL ILEN OCAP tot0 f gzh s HP HF BY Hs G W.
  destruct (ZdDeflInvG11U.DIGc_core_g _ _ _ _ _ _ DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HP f gzh s
              BY Hs G W) as ((D1 & _) & _).
  set (r := fst (deflate_core_g gzh s f)) in *.
  assert (E : ds_strstart (ZdDeflInvGU.hn r) = ds_strstart r /\ ds_block_start (ZdDeflInvGU.hn r) = ds_block_start r
              /\ ds_lookahead (ZdDeflInvGU.hn r) = ds_lookahead r /\ ds_level (ZdDeflInvGU.hn r) = ds_level r)
    by (unfold ZdDeflInvGU.hn, ZdDeflInvGU.zb, ZdDeflInvGU.hs, ZdDeflInvGU.sg;
        destruct (ZdDeflInvGU.hz r); destruct r; repeat split).
  destruct E as (E1 & E2 & E3 & E4).
  split; [intros L0; exact (core_cpG _ _ _ _ _ _ HP f HF gzh s BY Hs G W L0) |].
  split.
  - intros L0. assert (LR : ds_level r = 0) by (unfold r; rewrite level_core_g; exact L0).
    pose proof (win_dc _ _ _ _ _ _ _ D1 ltac:(rewrite E4; exact LR)) as WN. unfold span in *. lia.
  - pose proof (dc_ai _ _ _ _ (co_call _ _ _ _ _ _ _ D1)) as A1. rewrite ZdDeflInvGU.hn_strm in A1. exact A1.
Qed.
