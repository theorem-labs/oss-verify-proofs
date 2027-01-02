(*              (the RDI text's projections, item (c),           ): BSLIBV0, the UBSan top's last result-side binder
   at gzhead 0 (ZdDeflUnionU.bslibv0_stmtU, D2U_BSLIBV0; ZdC1U.bslibv0_stmtZc, C1U_BSLIBV0): after deflate() from a
   represented stream with no header record,
   - block_start >= -2^63: the result has DI (ZdRdiDefl0U.rdi0_deflate), whose coverage clause bounds
     strstart - block_start, and strstart >= 0 (bsfloor_DI);
   - at INIT / GZIP the result holds fewer than 8 bits: such a result came out of the front's early returns with the
     input's status and no more bits (ZdRdiIbvU.ibv_core_g), and the input's dsk_legal bounds them there.
   Also BS_ROOM_SD (ZdLib3DU / ZdLib3DUok's Hypothesis, U only: P has none), bsroom_U: strstart - block_start <= 2^61
   for every represented state, from DI's coverage at gzhead 0 and from DIG's normalized twin (same strstart and
   block_start) otherwise.
   bsfloor_DI and bsroom_DI open di_syms:        's A1 (      ) writes its bound with `zcovS syms = zcov syms + 2^30`
   in place of `zcov syms`; cov_norm unfolds that head once, so the proofs build against both forms. Model facts
   through srep_def r17. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInv DeflateGz
  RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFbo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiIbvU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU.
Local Open Scope Z_scope.

(** di_syms' bound `level <> 0 -> ss - bs <= c + ma`: today c is `zcov syms`; under A1 it is `zcovS syms`, whose one
    unfolding is `zcov syms + 2^30`. Unfold any other head once so lia sees zcov *)
Ltac cov_norm COV syms :=
  lazymatch type of COV with
  | _ -> _ <= ?c + _ =>
      lazymatch c with
      | zcov syms => idtac
      | _ => let c' := eval red in c in change c with c' in COV
      end
  end.

(** DI bounds block_start from below: by 0 at level 0, by one sym buffer's coverage under strstart otherwise *)
Lemma bsfloor_DI : forall s, DI s -> -2^62 <= ds_block_start s.
Proof.
  intros s [C I].
  pose proof (di_bs0 _ _ _ _ I) as BS0. pose proof (di_str _ _ _ _ I) as STR.
  pose proof (di_room _ _ _ _ I) as RM. pose proof (di_ma _ _ _ _ I) as MA.
  destruct (di_syms _ _ _ _ I) as (syms & DS & COV). cov_norm COV syms.
  pose proof (sy_next _ _ DS) as SN. pose proof (DeflInvFbo.zcov_le syms (sy_valid _ _ DS)) as ZL.
  assert (E : ds_strstart (zin s) = ds_strstart s /\ ds_block_start (zin s) = ds_block_start s
              /\ ds_level (zin s) = ds_level s /\ ds_sym_next (zin s) = ds_sym_next s /\ ds_sym_end (zin s) = ds_sym_end s
              /\ ds_match_available (zin s) = ds_match_available s)
    by (destruct s; repeat split).
  destruct E as (E1 & E2 & E3 & E4 & E5 & E6). rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6 in *.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_symend _ C) as SE.
  assert (L15 : ds_lit_bufsize s <= 2 ^ 15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  destruct (Z.eq_dec (ds_level s) 0) as [L0 | L0].
  - specialize (BS0 L0). lia.
  - specialize (COV L0). lia.
Qed.

(** DI bounds strstart - block_start from above: by the window at level 0, by one sym buffer's coverage otherwise.
    2^60 (not tighter) so that a wider ghost D (the ResetKeep-count road, D < 2^40) leaves the statement as it is *)
Lemma bsroom_DI : forall s, DI s -> ds_strstart s - ds_block_start s <= 2^60.
Proof.
  intros s [C I].
  pose proof (di_bs0 _ _ _ _ I) as BS0. pose proof (di_sl _ _ _ _ I) as SL. pose proof (di_look _ _ _ _ I) as LK.
  pose proof (di_room _ _ _ _ I) as RM. pose proof (di_ma _ _ _ _ I) as MA.
  destruct (di_syms _ _ _ _ I) as (syms & DS & COV). cov_norm COV syms.
  pose proof (sy_next _ _ DS) as SN. pose proof (DeflInvFbo.zcov_le syms (sy_valid _ _ DS)) as ZL.
  assert (E : ds_strstart (zin s) = ds_strstart s /\ ds_block_start (zin s) = ds_block_start s
              /\ ds_level (zin s) = ds_level s /\ ds_sym_next (zin s) = ds_sym_next s /\ ds_sym_end (zin s) = ds_sym_end s
              /\ ds_match_available (zin s) = ds_match_available s /\ ds_lookahead (zin s) = ds_lookahead s
              /\ ds_w_size (zin s) = ds_w_size s)
    by (destruct s; repeat split).
  destruct E as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8). rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8 in *.
  pose proof (cf_hbits _ C) as HB. pose proof (cf_lbs _ C) as LB. pose proof (cf_symend _ C) as SE.
  pose proof (cf_wbits _ C) as WB. pose proof (cf_wsize _ C) as WS.
  assert (L15 : ds_lit_bufsize s <= 2 ^ 15) by (rewrite LB; apply Z.pow_le_mono_r; lia).
  assert (W15 : ds_w_size s <= 2 ^ 15) by (rewrite WS; apply Z.pow_le_mono_r; lia).
  destruct (Z.eq_dec (ds_level s) 0) as [L0 | L0].
  - specialize (BS0 L0). lia.
  - specialize (COV L0). lia.
Qed.

(** BS_ROOM_SD (ZdLib3DU's Hypothesis) at the model: the coverage of DI, or of DIG's normalized twin with a header *)
Lemma bsroom_rdi : forall ds z, ZdRdiDefU.dsk_rdi ds z -> ds_strstart ds - ds_block_start ds <= 2^61.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G | G].
  - pose proof (bsroom_DI _ (D0 G)). lia.
  - destruct (DG G) as ((DI1 & _) & _).
    pose proof (bsroom_DI _ DI1) as B.
    assert (E : ds_strstart (ZdRdiDefU.r_hn ds) = ds_strstart ds /\ ds_block_start (ZdRdiDefU.r_hn ds) = ds_block_start ds)
      by (unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz ds); destruct ds; split; reflexivity).
    destruct E as (E1 & E2). rewrite E1, E2 in B. lia.
Qed.

Lemma bsroom_U : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Proof. intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD). exact (bsroom_rdi ds z RD). Qed.

(** BSLIBV0 at the model: srep_def's dsk_rdi and dsk_legal, the twin's stream counters *)
Lemma bslibv0_model : forall gzh ds z (inb : list Z) out_cap flush,
  ZdRdiDefU.dsk_rdi ds z -> (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE -> ds_bi_valid ds < 8) ->
  0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
  ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
  /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
      \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
        ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Proof.
  intros gzh ds z inb out_cap f RD IBV TI TO DT G BYR IL OC FL.
  destruct RD as (DW & D0 & _ & HW & AD & _).
  pose proof (D0 G) as DI0. pose proof DI0 as (C0 & I0).
  pose proof (di_live _ _ _ _ I0) as (L1 & L2 & L3 & L4).
  pose proof (di_bv _ _ _ _ I0) as BV.
  assert (Ez : ds_status (zin ds) = ds_status ds /\ ds_bi_valid (zin ds) = ds_bi_valid ds) by (destruct ds; split; reflexivity).
  destruct Ez as (Es & Eb). rewrite Es in L1, L2, L3, L4. rewrite Eb in BV.
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. destruct AD as (A0 & _).
    split; [repeat split; lia |]. split; [lia |]. split; [lia | exact BYR]. }
  assert (HF : 0 <= f < 16) by (unfold Z_NO_FLUSH, Z_TREES in FL; lia).
  destruct (ZdRdiDefl0U.rdi0_deflate gzh ds (mkZCall inb out_cap z) f G
              ltac:(unfold EXTRA_STATE; exact L1) ltac:(unfold NAME_STATE; exact L2)
              ltac:(unfold COMMENT_STATE; exact L3) ltac:(unfold HCRC_STATE; exact L4)
              (DW G) DI0 HW ZC HF AD) as (_ & DI1 & _).
  split; [pose proof (bsfloor_DI _ DI1); lia |].
  intros ST. rewrite ZdDeflResGU.gm_fstG in ST |- *.
  destruct (ZdRdiIbvU.ibv_core_g gzh (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) f
              ltac:(destruct ds; cbn in BV |- *; lia) ST) as (LE & ST0).
  assert (E0 : ds_status (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) = ds_status ds
               /\ ds_bi_valid (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) = ds_bi_valid ds)
    by (destruct ds; split; reflexivity).
  destruct E0 as (E1 & E2). rewrite E1 in ST0. rewrite E2 in LE. pose proof (IBV ST0). lia.
Qed.

(** the two binders' statements, word for word *)
Lemma bslibv0_U : forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
  /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
      \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
        ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Proof.
  intros m L HA pv z ds gzh inb out_cap flush (ds' & _ & (S & p & gh & SA) & _ & LG & _ & RD) G.
  destruct SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  destruct LG as (_ & _ & _ & _ & HB).
  apply (bslibv0_model gzh ds z inb out_cap flush RD); [| exact TI | exact TO | exact DT | exact G].
  intros [X|X]; apply HB; [left | right; left]; exact X.
Qed.

Lemma bslibv0_zc : forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepU.srep_def_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds -> ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
  /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
      \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
        ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Proof.
  intros m L HA pv z ds gzh inb out_cap flush (ds' & _ & (S & p & gh & SA) & _ & LG & _ & RD) G.
  destruct SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  destruct LG as (_ & _ & _ & _ & HB).
  apply (bslibv0_model gzh ds z inb out_cap flush RD); [| exact TI | exact TO | exact DT | exact G].
  intros [X|X]; apply HB; [left | right; left]; exact X.
Qed.
