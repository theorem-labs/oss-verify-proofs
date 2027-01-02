(*              (Part D, the RANK split,           ): ZdLib2DU's DFACTS for the calls        's DeflRank6u covers
   (      ): RANK's Z_BUF_ERROR (rank_case) and FINISH with input (finin_case). The run is        's
   deflate_run6uge_rank_U6 at SAFER = DWF /\ (rank_case \/ finin_case); every dfacts conjunct but SAFEG is F0a's
   (gzhead 0, ZdDeflFacts0U.dfacts0_of) or FG's (gzhead <> 0, ZdDeflFactsGU.dfactsG_of_s), which exclude neither class.
   SAFER at the normal twin's run state is SAFER_run: its run-state invariant DIGc from the model state's DIG (       's
   DIG_twin / DIG_gz / DIG_entry; at gzhead 0 DIG is DI_DIG of DI and dsk_legal r16's held-bits clause), and
   finin_case's entry flush from DIGc (front_X, unit-d's NH_core front step). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflateDeq DeflInvCore Deflate RefDeflateEnd1 SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflEarly6u DeflRank6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdSafe0aU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFacts0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflSplitGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflNhU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section F.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Hypothesis HOCAP : OCAP < 2 ^ 31.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** the entry flush at a non-header status with bytes pending, through hn (unit-d's NH_core front step) *)
  Lemma front_X : forall s f, DIGc s -> -2 <= f <= 5 -> hdr4 (ds_status s) = false -> 0 <= ds_status s < 2 ^ 31 ->
    ds_pending s <> 0 ->
    fp_pre6 PBL (X1 s f) /\ 0 <= cs_avail_out (ds_strm (X2 s f)) < 2 ^ 31 /\ 0 <= ds_status (X2 s f) < 2 ^ 31
    /\ ds_status (X2 s f) = ds_status s /\ cs_avail_in (ds_strm (X2 s f)) = cs_avail_in (ds_strm s).
  Proof.
    intros s f Hs F H4 SR P.
    pose proof Hs as (D0 & _). pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D0) as BB0.
    pose proof (X1_keeps s f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
    fold (X1 s f) in H1.
    assert (P1 : ds_pending (X1 s f) <> 0) by (rewrite K1p; exact P).
    assert (H41 : hdr4 (ds_status (X1 s f)) = false) by (rewrite K1s; exact H4).
    destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (X1 s f) H1 P1) as (H2 & _ & _ & S2 & A2 & O2).
    fold (X2 s f) in H2, S2, A2, O2.
    assert (FP : fp_pre6 PBL (X1 s f)).
    { pose proof H1 as (D1 & B1 & BB1 & _). rewrite (ZdDeflNhU.hn_nh _ H41) in D1.
      assert (FPh : forall Y, dc Y -> fp_pre6 PBL Y)
        by (intros Y DYc; exact (ZdSafe0aU.fp_pre6_of_ok PBL OCAP Y HOCAP ltac:(lia) (dcore_fp_ok _ _ _ _ _ _ HPBL Y DYc))).
      destruct (hz (X1 s f)) eqn:Z1.
      - pose proof (hz_bits ws hs PBL ILEN OCAP tot0 _ H1 Z1) as B8.
        apply (ZdDeflNhU.fp_pre6_unzb PBL (X1 s f) ltac:(lia) BB1).
        apply (ZdDeflNhU.fp_pre6_gz PBL (zb (X1 s f)) 0). rewrite <- ZdDeflNhU.zb_gz. exact (FPh _ D1).
      - exact (ZdDeflNhU.fp_pre6_gz PBL (X1 s f) 0 (FPh _ D1)). }
    pose proof H2 as (D2 & _).
    assert (H42 : hdr4 (ds_status (X2 s f)) = false) by (rewrite S2; exact H41).
    pose proof (ZdDeflNhU.hn_get (X2 s f) H42) as (_ & _ & _ & G2m & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D2) as B2. rewrite G2m in B2.
    rewrite K1st in A2, O2. rewrite K1s in S2.
    split; [exact FP|]. split; [lia|]. split; [rewrite S2; exact SR|]. split; [exact S2 | exact A2].
  Qed.
End F.

(** SAFER at the twin's run state, for a call of the RANK / FINISH-with-input class *)
Theorem SAFER_run : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds2 S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds2 -> ZdRepU.srep_at m L HA pv z ds2 S p gh ->
  cty (zin ds2) -> 0 <= ds_match_start ds2 < 2 ^ 32 -> 0 <= ds_prev_match ds2 < 2 ^ 32 ->
  DIG ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) -> ZdRepU.dsk_legal ds ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < out_cap < 2^31 -> 0 <= flush <= Z_BLOCK ->
  (ds_status ds <> FINISH_STATE /\ flush <> Z_FINISH
     /\ Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = true)
  \/ (ds_status ds = FINISH_STATE /\ flush = Z_FINISH /\ inb <> []) ->
  DeflRank6u.SAFER gzh (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush.
Proof.
  intros m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL OC FL CL.
  pose proof DQ2 as (DR2 & _).
  pose proof DR2 as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds2 = ds_status ds) by (injection CORE; intros; congruence).
  assert (Ewr : ds_wrap ds2 = ds_wrap ds) by (injection CORE; intros; congruence).
  assert (Elb : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by (injection CORE; intros; congruence).
  assert (Elf : ds_last_flush ds2 = ds_last_flush ds) by (injection CORE; intros; congruence).
  pose proof SA2 as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  pose proof (DIG_gz ds2 gh (DIG_twin ds ds2 DG DR2 CT2 MS2 PM2)) as DG2.
  assert (AD2 : DADLER2 (ds_wrap (set_gzhead ds2 gh)) (zs_adler (zc_strm (mkZCall inb out_cap z)))).
  { change (ds_wrap (set_gzhead ds2 gh)) with (ds_wrap ds2). rewrite Ewr. exact AD. }
  pose proof (DIG_entry (set_gzhead ds2 gh) (mkZCall inb out_cap z) DG2 ZC AD2) as Hc.
  assert (HP2 : 512 <= ds_lit_bufsize (set_gzhead ds2 gh) * 4).
  { change (ds_lit_bufsize (set_gzhead ds2 gh)) with (ds_lit_bufsize ds2). rewrite Elb. exact HP. }
  assert (OC31 : zc_avail_out (mkZCall inb out_cap z) < 2 ^ 31) by (cbn [zc_avail_out]; lia).
  set (X := set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) in Hc |- *.
  pose proof (ZdDeflSafeG2U.run_facts _ _ _ _ _ _ HP2 X Hc)
    as (EP & qPp & qPo & qPop & qLv & qSt & qWb & qWr & qLf & qAd & qTo & qIl & qAo & _ & _ & _ & _ & qLb & _).
  assert (Xs : ds_status X = ds_status ds) by (unfold X; rewrite <- Es; destruct ds2; reflexivity).
  assert (Xlf : ds_last_flush X = ds_last_flush ds) by (unfold X; rewrite <- Elf; destruct ds2; reflexivity).
  assert (Xai : cs_avail_in (ds_strm X) = zlength inb) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xao : cs_avail_out (ds_strm X) = out_cap) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xni : cs_next_in (ds_strm X) = 0) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xil : 0 <= arr_len (cs_input (ds_strm X)))
    by (unfold X, cstrm_of_call; destruct ds2; cbn; rewrite arr_len_of_list; unfold zlength in *; lia).
  pose proof LG as (CK & _ & LFR & _).
  pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) CK) as SO. unfold RefDeflateEnd1.dstatus_ok in SO.
  assert (L0 : 0 <= zlength inb) by (unfold zlength; lia).
  split.
  { (* DWF *)
    pose proof (ZdDeflSafeG2U.DWF_DIGc _ _ _ _ _ _ HP2 X Hc) as W. exact W. }
  destruct CL as [(NF & F4 & RK) | (EF & F4 & NE)].
  - (* RANK's Z_BUF_ERROR *)
    left. unfold DeflRank6u.rank_case.
    split; [unfold DeflEarly6u.dstat_any; rewrite Xs; exact SO|].
    split; [rewrite Xs; exact NF|].
    split; [unfold Z_BLOCK in FL; lia|]. split; [exact F4|].
    split; [rewrite Xao; lia|]. split; [rewrite Xai; lia|].
    split; [lia|]. split; [exact Xni|]. split; [exact Xil|].
    split; [rewrite Xlf; lia|].
    unfold X. rewrite (ZdDeflFactsG2U.rank_twin ds ds2 gh _ flush DR2). exact RK.
  - (* FINISH with input *)
    right. unfold DeflRank6u.finin_case.
    split; [rewrite Xs; exact EF|]. split; [exact F4|].
    split; [rewrite Xao; lia|].
    split; [rewrite Xai; destruct inb as [|b inb']; [exfalso; exact (NE eq_refl)|];
            unfold zlength in *; cbn [length] in *; lia|].
    split; [lia|]. split; [exact Xni|]. split; [exact Xil|].
    split; [rewrite Xlf; lia|].
    intros P. rewrite <- EP.
    assert (H4 : hdr4 (ds_status X) = false) by (rewrite Xs, EF; reflexivity).
    exact (front_X _ _ _ _ _ _ HP2 OC31 X flush Hc ltac:(unfold Z_FINISH in F4; lia) H4
             ltac:(rewrite Xs, EF; unfold FINISH_STATE; lia) P).
Qed.

(** the call class        's run covers: RANK's Z_BUF_ERROR, or FINISH_STATE with input *)
Definition rcls (ds : deflate_state) (inb : list Z) (out_cap : Z) (z : zstrm) (flush : Z) : Prop :=
  (ds_status ds <> FINISH_STATE /\ flush <> Z_FINISH
     /\ Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = true)
  \/ (ds_status ds = FINISH_STATE /\ flush = Z_FINISH /\ inb <> []).

(** RANK's test is false at Z_FINISH *)
Lemma rank_err_fin : forall s, Defl6h_M.rank_err s Z_FINISH = false.
Proof. intros s. unfold Defl6h_M.rank_err. replace (negb (Z_FINISH =? 4)) with false by reflexivity. apply andb_false_r. Qed.

(** ZdLib2DU's DFACTS at SAFER for a call of the class at gzhead 0: F0a's facts at the normal twin, SAFER_run with DIG
    from DI and dsk_legal's held-bits clause *)
Theorem dfactsR_cov0 : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* a non-early call of the class *)
  flush <= Z_BLOCK -> out_cap <> 0 -> rcls ds inb out_cap z flush ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts DeflRank6u.SAFER gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV FB OA CL.
  destruct (ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RD & RB & RMS & RPM).
  pose proof (ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormT.srep_at_normT m L HA pv z ds' S p gh SA) as SA2.
  assert (CT2 : cty (zin (ZdNormT.normT ds'))).
  { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (ZdNormT.cty_normT ds' BYs). }
  pose proof (ZdNormT.normT_ms_range ds') as MS2. pose proof (ZdNormT.normT_pm_range ds') as PM2.
  revert DQ2 SA2 CT2 MS2 PM2. generalize (ZdNormT.normT ds'). intros ds2 DQ2 SA2 CT2 MS2 PM2.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  apply (ZdDeflFacts0U.dfacts0_of DeflRank6u.SAFER m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DW DI0 HW HP AD BSL IBV).
  pose proof SR as (ds0 & _ & _ & _ & LG & _).
  assert (DG : DIG ds).
  { apply (DI_DIG ds G DI0). intros EG. pose proof LG as (_ & _ & _ & _ & HB). apply HB. right; left; exact EG. }
  exact (SAFER_run m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL
           ltac:(lia) ltac:(unfold Z_NO_FLUSH in FL; lia) CL).
Qed.

(** the same at gzhead <> 0: FG's facts at the normal twin (ZdDeflFactsGU.dfactsG_of_s), SAFER_run *)
Theorem dfactsR_covG : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* a non-early call of the class *)
  flush <= Z_BLOCK -> out_cap <> 0 -> rcls ds inb out_cap z flush ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts DeflRank6u.SAFER gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG W HW HP AD BY FB OA CL.
  pose proof DG as (DIh & _).
  destruct (ZdDeflF0U.DI_fc_ranges (hn ds) DIh) as (WS & RL & RD & RB & RMS & RPM).
  destruct (ZdDeflSplitGU.hn_fields ds) as (Ew & El & Ed & Eb & Em & Ep).
  rewrite Ew in WS. rewrite El in RL. rewrite Ed in RD. rewrite Eb in RB. rewrite Em in RMS. rewrite Ep in RPM.
  pose proof (ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormT.srep_at_normT m L HA pv z ds' S p gh SA) as SA2.
  assert (CT2 : cty (zin (ZdNormT.normT ds'))).
  { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (ZdNormT.cty_normT ds' BYs). }
  pose proof (ZdNormT.normT_ms_range ds') as MS2. pose proof (ZdNormT.normT_pm_range ds') as PM2.
  revert DQ2 SA2 CT2 MS2 PM2. generalize (ZdNormT.normT ds'). intros ds2 DQ2 SA2 CT2 MS2 PM2.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  apply (ZdDeflFactsGU.dfactsG_of_s DeflRank6u.SAFER m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DG W HW HP AD BY).
  pose proof SR as (ds0 & _ & _ & _ & LG & _).
  exact (SAFER_run m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL
           ltac:(lia) ltac:(unfold Z_NO_FLUSH in FL; lia) CL).
Qed.
