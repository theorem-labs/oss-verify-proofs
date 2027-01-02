(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                      , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, the deflate top, step 2 F0a, P side,           ): ZdDeflTopP.dfacts at gzhead 0, the P twin of
   DU/Zd/ZdDeflFacts0U.dfacts0_of. The model half is shared: ZdDeflFacts0U.dfacts0_nosafe is model-level, and
   ZdRepP's dsk_ranges / dsk_ranges4 / dsk_legal / dsk_sym and ZdDeflPostP.dinv_m have ZdRepU's / ZdDeflPostU's bodies,
   so its conclusion converts. Only the stream's field ranges come from P's srep_at (ZRepP.zsrep_hz). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInv DeflateGz
  RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFacts0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflTopP.
Local Open Scope Z_scope.

Theorem dfacts0_ofP : forall (SAFEG : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv
    (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds' S p gh ->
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
  ZdDeflTopP.dfacts SAFEG gzh ds ds' gh (mkZCall inb out_cap z) flush.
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
  unfold ZdDeflTopP.dfacts. split; [exact HS|].
  exact (ZdDeflFacts0U.dfacts0_nosafe gzh ds ds' (mkZCall inb out_cap z) flush G
           (NS _ (or_introl eq_refl)) (NS _ (or_intror (or_introl eq_refl)))
           (NS _ (or_intror (or_intror (or_introl eq_refl)))) (NS _ (or_intror (or_intror (or_intror eq_refl))))
           DQ DW DI0 HW HP ZC ltac:(unfold Z_NO_FLUSH, Z_TREES in FL; lia) AD BSL IBV).
Qed.
