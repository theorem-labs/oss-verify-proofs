(*              (Part D, Z1b's third class,           ;           option C): ZdLib2DU's DFACTS for the calls the entry
   flush stops at GZIP_STATE with a gzip record (pending bytes, less output room than them), the class finding 4's GZIP
   clause excluded: deflate() flushes and returns Z_OK at the front. The run is        's DeflFront6u at
   SAFEF = DWF /\ front_case. SAFEF at the normal twin's run state is SAFEF_run (its entry flush from
   ZdDeflRankU.front_X; the flush fills the output because the held bits are fewer than 8 at GZIP_STATE, DIGc's).
   Every dfacts conjunct but SAFEG is FG's (ZdDeflFactsGU.dfactsG_of_s). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflateDeq DeflInvCore Deflate RefDeflateEnd1 SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflEarly6u DeflFront6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflSplitGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflRankU.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** the call class: at GZIP_STATE, pending bytes the call's output cannot take *)
Definition fcls (ds : deflate_state) (out_cap : Z) : Prop :=
  ds_status ds = GZIP_STATE /\ ds_pending ds <> 0 /\ out_cap <= ds_pending ds.

(** SAFEF at the twin's run state, for a call of the class *)
Theorem SAFEF_run : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds2 S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds2 -> ZdRepU.srep_at m L HA pv z ds2 S p gh ->
  cty (zin ds2) -> 0 <= ds_match_start ds2 < 2 ^ 32 -> 0 <= ds_prev_match ds2 < 2 ^ 32 ->
  DIG ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) -> ZdRepU.dsk_legal ds ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < out_cap < 2^31 -> 0 <= flush <= Z_BLOCK ->
  fcls ds out_cap ->
  DeflFront6u.SAFEF gzh (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush.
Proof.
  intros m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL OC FL FC.
  destruct FC as (EG & PN & RM).
  pose proof DQ2 as (DR2 & _).
  pose proof DR2 as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds2 = ds_status ds) by (injection CORE; intros; congruence).
  assert (Ewr : ds_wrap ds2 = ds_wrap ds) by (injection CORE; intros; congruence).
  assert (Elb : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by (injection CORE; intros; congruence).
  assert (Elf : ds_last_flush ds2 = ds_last_flush ds) by (injection CORE; intros; congruence).
  assert (Epd : ds_pending ds2 = ds_pending ds) by (injection CORE; intros; congruence).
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
  pose proof Hc as (_ & qBv & _ & _ & GZ).
  assert (Xs : ds_status X = ds_status ds) by (unfold X; rewrite <- Es; destruct ds2; reflexivity).
  assert (Xp : ds_pending X = ds_pending ds) by (unfold X; rewrite <- Epd; destruct ds2; reflexivity).
  assert (Xlf : ds_last_flush X = ds_last_flush ds) by (unfold X; rewrite <- Elf; destruct ds2; reflexivity).
  assert (Xai : cs_avail_in (ds_strm X) = zlength inb) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xao : cs_avail_out (ds_strm X) = out_cap) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xni : cs_next_in (ds_strm X) = 0) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xil : 0 <= arr_len (cs_input (ds_strm X)))
    by (unfold X, cstrm_of_call; destruct ds2; cbn; rewrite arr_len_of_list; unfold zlength in *; lia).
  pose proof LG as (CK & _ & LFR & _).
  pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) CK) as SO. unfold RefDeflateEnd1.dstatus_ok in SO.
  assert (L0 : 0 <= zlength inb) by (unfold zlength; lia).
  assert (XG : ds_status X = GZIP_STATE) by (rewrite Xs; exact EG).
  assert (B8 : ds_bi_valid X < 8) by exact (GZ XG).
  split.
  { (* DWF *)
    exact (ZdDeflSafeG2U.DWF_DIGc _ _ _ _ _ _ HP2 X Hc). }
  unfold DeflFront6u.front_case.
  split; [unfold DeflEarly6u.dstat_any; rewrite Xs; exact SO|].
  split; [rewrite XG; intros E; unfold GZIP_STATE, FINISH_STATE in E; lia|].
  split; [unfold Z_BLOCK in FL; lia|].
  split; [rewrite Xao; lia|]. split; [rewrite Xai; lia|].
  split; [rewrite Xp; lia|]. split; [exact Xni|]. split; [exact Xil|].
  split; [rewrite Xlf; lia|].
  assert (H4 : hdr4 (ds_status X) = false) by (rewrite XG; reflexivity).
  destruct (ZdDeflRankU.front_X _ _ _ _ _ _ HP2 OC31 X flush Hc ltac:(unfold Z_BLOCK in FL; lia) H4
              ltac:(rewrite XG; unfold GZIP_STATE; lia) ltac:(rewrite Xp; exact PN)) as (FP & _ & ST2 & _ & _).
  rewrite <- EP. split; [exact FP|]. split; [exact ST2|].
  (* the flush fills the output: fewer than 8 held bits, so it writes min(room, pending) = room bytes *)
  unfold X2, X1.
  assert (E1 : ds_pending (set_last_flush X flush) = ds_pending X
               /\ ds_bi_valid (set_last_flush X flush) = ds_bi_valid X
               /\ ds_strm (set_last_flush X flush) = ds_strm X) by (destruct X; repeat split).
  destruct E1 as (E1p & E1b & E1m).
  pose proof (ZdDeqEarlyU.flush_pending_counts (set_last_flush X flush) ltac:(rewrite E1b; lia) ltac:(rewrite E1p; lia)
                ltac:(rewrite E1m; lia) ltac:(rewrite E1p; lia)) as (_ & F2 & _).
  assert (BB0 : ZArmsD.dslp_bit_bytes (ds_bi_valid (set_last_flush X flush)) = 0).
  { rewrite E1b. unfold ZArmsD.dslp_bit_bytes.
    destruct (Z.leb_spec 16 (ds_bi_valid X)); [lia|].
    destruct (Z.leb_spec 8 (ds_bi_valid X)); [lia | reflexivity]. }
  rewrite BB0, E1p, E1m, Xao, Xp in F2. lia.
Qed.

(** ZdLib2DU's DFACTS at SAFEF for a call of the class (gzhead <> 0: at gzhead 0 GZIP_STATE is no header case) *)
Theorem dfactsF_covG : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* a non-early call of the class *)
  flush <= Z_BLOCK -> out_cap <> 0 -> fcls ds out_cap ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts DeflFront6u.SAFEF gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG W HW HP AD BY FB OA FC.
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
  apply (ZdDeflFactsGU.dfactsG_of_s DeflFront6u.SAFEF m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DG W HW HP AD BY).
  pose proof SR as (ds0 & _ & _ & _ & LG & _).
  assert (OC' : 0 < out_cap < 2 ^ 31) by lia.
  assert (FL' : 0 <= flush <= Z_BLOCK) by (unfold Z_NO_FLUSH in FL; lia).
  exact (SAFEF_run m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL OC' FL' FC).
Qed.
