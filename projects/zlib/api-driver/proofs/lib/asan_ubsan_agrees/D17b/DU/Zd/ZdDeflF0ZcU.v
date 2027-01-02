(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                  , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the deflate top, F0 = F0a + F0b,           ): ZdLib2DU's DFACTS at gzhead 0 for a covered call,
   in W r3's exists form. The twin the run uses is the normal twin ZdNormT.normT ds' (                        ): its
   DEQs and srep_at come from ZdNormT, its DI from the model state's (ZdTwinDI.DI_twin), F0a's ZdDeflFacts0ZcU.dfacts0_of
   gives every dfacts conjunct but SAFEG, and F0b's ZdSafe0bU.safe0_of gives SAFEG6x at the twin's run state.
   Premises left named: the model state's MI (dwf, DI, HWI, PBL >= 2048, DADLER2) and F0a's BSL / IBV (RDI's to give),
   and the covered call (flush <= Z_BLOCK, out_cap <> 0, FINISH with flush = FINISH and no input, no RANK case): the
   rest is the early-return split and        's RANK branch. unit-d (         ,           ): finding 4's INIT / GZIP
   clause is gone (pending bytes there are covered). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFacts0ZcU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinDI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSafe0bU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormTZcU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma set_gzhead_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

Lemma core_fields : forall s1 s2, dcoreq s2 = dcoreq s1 ->
  ds_status s2 = ds_status s1 /\ ds_wrap s2 = ds_wrap s1 /\ ds_pending s2 = ds_pending s1
  /\ ds_lit_bufsize s2 = ds_lit_bufsize s1 /\ ds_gzhead s2 = ds_gzhead s1.
Proof. intros s1 s2 E. unfold dcoreq in E. injection E. intros. repeat split; congruence. Qed.

(** RANK's test reads only scalars and the call's stream *)
Lemma rank_err_core : forall s1 s2 st f, dcoreq s2 = dcoreq s1 ->
  Defl6h_M.rank_err (set_strm s2 st) f = Defl6h_M.rank_err (set_strm s1 st) f.
Proof.
  intros s1 s2 st f E. unfold dcoreq in E.
  injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27
    E28 E29 E30 E31 E32 E33 E34 E35 E36 E37 E38 E39 E40 E41 E42 E43 E44 E45.
  unfold Defl6h_M.rank_err. destruct s1, s2. cbn in *. rewrite E4, E8. reflexivity.
Qed.

(** the model state's own cells in DREL's regions are in range (DI's cty) *)
Lemma DI_fc_ranges : forall s, DI s ->
  0 < ds_w_size s
  /\ (forall i, 0 <= i < L_CODES -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536)
  /\ (forall i, 0 <= i < D_CODES -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536)
  /\ (forall i, 0 <= i < BL_CODES -> 0 <= arr_get (ds_bl_tree_fc s) i < 65536)
  /\ 0 <= ds_match_start s < 2 ^ 32 /\ 0 <= ds_prev_match s < 2 ^ 32.
Proof.
  intros s [C I]. pose proof (dcfg_sizes s C) as (Sw & _ & _ & _).
  pose proof (cf_tl _ C) as TL. unfold OverlayFBS.fbs_tree_lens in TL. destruct TL as (L1 & _ & L3 & _ & L5 & _).
  pose proof (di_cty _ _ _ _ I) as T.
  destruct (ZdNormT.zin_arrays s) as (E1 & _ & E3 & _ & E5 & _).
  pose proof (ct_lfc _ T) as U1. pose proof (ct_dfc _ T) as U3. pose proof (ct_bfc _ T) as U5.
  rewrite E1 in U1. rewrite E3 in U3. rewrite E5 in U5.
  pose proof (di_ms _ _ _ _ I) as MS. pose proof (di_pm _ _ _ _ I) as PM.
  rewrite ZdTwinDI.zin_ms in MS. rewrite ZdTwinDI.zin_pm in PM.
  split; [lia|].
  split; [intros i Hi; apply U1; unfold L_CODES in Hi; lia|].
  split; [intros i Hi; apply U3; unfold D_CODES in Hi; lia|].
  split; [intros i Hi; apply U5; unfold BL_CODES in Hi; lia|].
  split; assumption.
Qed.

Theorem dfacts0_cov : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* the covered call *)
  flush <= Z_BLOCK -> out_cap <> 0 -> (ds_status ds = FINISH_STATE -> flush = Z_FINISH /\ inb = []) ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts DeflInst6x.SAFEG6x gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV
         FB OA F6 RK.
  destruct (DI_fc_ranges ds DI0) as (WS & RL & RD & RB & RMS & RPM).
  pose proof (ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormTZcU.srep_at_normT m L HA pv z ds' S p gh SA) as SA2.
  set (ds2 := ZdNormT.normT ds') in DQ2, SA2 |- *.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  pose proof (ZdTwinU.DEQs_core ds ds2 DQ2) as CORE. pose proof CORE as CORE0.
  apply (ZdDeflFacts0ZcU.dfacts0_of DeflInst6x.SAFEG6x m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DW DI0 HW HP AD BSL IBV).
  (* SAFEG6x at the twin's run state, from F0b *)
  destruct (core_fields ds ds2 CORE) as (Est & Ewr & Epd & Elb & Egz).
  assert (G2 : ds_gzhead ds2 = 0) by (rewrite Egz; exact G).
  assert (GH : gh = 0).
  { pose proof SA2 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepU.gzh_addr in GZ.
    rewrite G2 in GZ. cbn in GZ. exact GZ. }
  replace (set_gzhead ds2 gh) with ds2 by (rewrite GH, <- G2; symmetry; apply set_gzhead_same).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { pose proof SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
    unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  apply ZdSafe0bU.safe0_of.
  - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
    + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (ZdNormT.cty_normT ds' BY).
    + exact (ZdNormT.normT_ms_range ds').
    + exact (ZdNormT.normT_pm_range ds').
  - exact ZC.
  - rewrite Ewr. exact AD.
  - rewrite Elb. exact HP.
  - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
  - cbn [zc_avail_out]. lia.
  - cbn [zc_input]. exact IL.
  - cbn [zc_input]. rewrite Est. exact F6.
  - rewrite (rank_err_core ds ds2 _ flush CORE0). exact RK.
Qed.
