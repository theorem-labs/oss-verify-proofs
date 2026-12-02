(*         (Part D, FG,           ): dfactsG_of, the agreed statement (                        ): ZdDeflTopU.dfacts
   DeflInst6x.SAFEG6x at gzhead <> 0, from ZdDeflFactsGU.dfactsG_of_s and SAFEG6x at the twin's run state
   (ZdDeflSafeG7U.SAFEG6x_of_bse over the twin's DIG: ZdDeflSafeGU.DIG_twin, then the record's address, then the call).
   The twin premises are             's F0b finding 3 (cty, and DI_twin's match pointer ranges: normT gives both).
   Still premises here (named): the call facts the D6U walk's precondition excludes (flush <= Z_BLOCK, avail_out <> 0,
   no RANK error: the early returns and RANK), finding 4's `status 57 -> pending 0`, and at the twin's run state the
   block part's precondition at every block entry FG's invariant reaches (BSE) and the non-header case (NH). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG7U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

(** HDRP reads the status, wrap, "record pointer <> 0" and, in EXTRA / NAME / COMMENT, gzindex: a twin's run state
    with the record's address has it *)
Lemma HDRP_twin : forall gzh s1 s2 g st, ZdDeqU.DEQs s1 s2 -> DeflateHdrpDef.HDRP gzh s1 -> g <> 0 ->
  DeflateHdrpDef.HDRP gzh (set_strm (set_gzhead s2 g) st).
Proof.
  intros gzh s1 s2 g st (DR & _ & _ & _ & _ & _ & _ & GE) (HA & HB & HC & HD & HE) G.
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status s2 = ds_status s1) by (injection CORE; intros; congruence).
  assert (Ew : ds_wrap s2 = ds_wrap s1) by (injection CORE; intros; congruence).
  assert (Ts : ds_status (set_strm (set_gzhead s2 g) st) = ds_status s1) by (rewrite <- Es; destruct s2; reflexivity).
  assert (Tw : ds_wrap (set_strm (set_gzhead s2 g) st) = ds_wrap s1) by (rewrite <- Ew; destruct s2; reflexivity).
  assert (Tg : ds_gzhead (set_strm (set_gzhead s2 g) st) = g) by (destruct s2; reflexivity).
  assert (Ti : ds_gzindex (set_strm (set_gzhead s2 g) st) = ds_gzindex s2) by (destruct s2; reflexivity).
  unfold DeflateHdrpDef.HDRP. rewrite Ts, Tw, Tg, Ti.
  split; [exact HA|]. split; [intros _; exact G|].
  split; [intros E; rewrite (GE (or_introl E)); exact (HC E)|].
  split; [intros E; rewrite (GE (or_intror (or_introl E))); exact (HD E)|].
  intros E; rewrite (GE (or_intror (or_intror E))); exact (HE E).
Qed.

(** RANK reads the pending count, the input left and the last flush *)
Lemma rank_twin : forall s1 s2 g st f, DREL s1 s2 ->
  Defl6h_M.rank_err (set_strm (set_gzhead s2 g) st) f = Defl6h_M.rank_err (set_strm s1 st) f.
Proof.
  intros s1 s2 g st f DR. pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Ep : ds_pending s2 = ds_pending s1) by (injection CORE; intros; congruence).
  assert (El : ds_last_flush s2 = ds_last_flush s1) by (injection CORE; intros; congruence).
  assert (Xp : ds_pending (set_strm (set_gzhead s2 g) st) = ds_pending (set_strm s1 st))
    by (transitivity (ds_pending s2); [destruct s2; reflexivity | rewrite Ep; destruct s1; reflexivity]).
  assert (Xl : ds_last_flush (set_strm (set_gzhead s2 g) st) = ds_last_flush (set_strm s1 st))
    by (transitivity (ds_last_flush s2); [destruct s2; reflexivity | rewrite El; destruct s1; reflexivity]).
  assert (Xm : ds_strm (set_strm (set_gzhead s2 g) st) = ds_strm (set_strm s1 st)) by (destruct s1, s2; reflexivity).
  unfold Defl6h_M.rank_err. rewrite Xp, Xl, Xm. reflexivity.
Qed.

(** the agreed statement *)
Theorem dfactsG_of : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  (* the twin (F0b finding 3; normT gives these) *)
  cty (zin ds') -> 0 <= ds_match_start ds' < 2 ^ 32 -> 0 <= ds_prev_match ds' < 2 ^ 32 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* the D6U walk's call exclusions (early returns, RANK) and finding 4 *)
  flush <= Z_BLOCK -> out_cap <> 0 ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  (ds_status ds = GZIP_STATE -> ds_pending ds = 0) ->
  (* BSE / NH at the twin's run state *)
  ZdDeflSafeG7U.BSE (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  (~ Defl6x_T0.hcase (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
     Defl6u_E8M.dsafe6uh CS6x (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush) ->
  ZdDeflTopU.dfacts DeflInst6x.SAFEG6x gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA CT MS PM BYR IL OC FL HD G DG W HW HP AD BY
    F5 O0 RK NP BS NH.
  apply (dfactsG_of_s _ m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR ltac:(lia) ltac:(lia) FL HD G
           DG W HW HP AD BY).
  pose proof DQ as (DR & _).
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds' = ds_status ds) by (injection CORE; intros; congruence).
  assert (Ew : ds_wrap ds' = ds_wrap ds) by (injection CORE; intros; congruence).
  assert (Ep : ds_pending ds' = ds_pending ds) by (injection CORE; intros; congruence).
  assert (Eg : ds_gzhead ds' = ds_gzhead ds) by (injection CORE; intros; congruence).
  assert (El : ds_lit_bufsize ds' = ds_lit_bufsize ds) by (injection CORE; intros; congruence).
  pose proof SA as (ZS & _ & _ & _ & _ & GA & _).
  assert (Ggh : gh <> 0).
  { unfold gzh_addr in GA. rewrite Eg in GA. rewrite (proj2 (Z.eqb_neq _ _) G) in GA. lia. }
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  pose proof (DIG_gz ds' gh (DIG_twin ds ds' DG DR CT MS PM)) as DG2.
  assert (AD2 : DADLER2 (ds_wrap (set_gzhead ds' gh)) (zs_adler (zc_strm (mkZCall inb out_cap z)))).
  { change (ds_wrap (set_gzhead ds' gh)) with (ds_wrap ds'). rewrite Ew. exact AD. }
  pose proof (DIG_entry (set_gzhead ds' gh) (mkZCall inb out_cap z) DG2 ZC AD2) as Hc.
  assert (HP2 : 512 <= ds_lit_bufsize (set_gzhead ds' gh) * 4).
  { change (ds_lit_bufsize (set_gzhead ds' gh)) with (ds_lit_bufsize ds'). rewrite El. exact HP. }
  apply (ZdDeflSafeG7U.SAFEG6x_of_bse _ _ _ _ _ _ HP2 gzh _ flush BY Hc).
  - unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK in FL, F5. lia.
  - cbn [zc_input]. exact IL.
  - cbn [zc_avail_out]. lia.
  - cbn. lia.
  - cbn. unfold zlength in *. lia.
  - change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds').
    change (ds_wrap (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_wrap ds').
    rewrite Es, Ew. exact W.
  - change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds').
    change (ds_pending (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_pending ds').
    rewrite Es, Ep. exact NP.
  - reflexivity.
  - rewrite (rank_twin ds ds' gh _ flush DR). exact RK.
  - exact (HDRP_twin gzh ds ds' gh _ DQ HD Ggh).
  - exact BS.
  - exact NH.
Qed.
