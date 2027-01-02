(*              (Part D, C1p,           ): C1p = ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True),
   compress2's and compress's DEF on P in             's        form (P's zc hooks and a Z_NULL gzhead), the P twin of
   DU/Zd/ZdC1U: ZdDeflTop0ZcP.deflate_stmtP_of0zc at        's DRGP3 (ZdLib3DP) and DFACTS0 = the gzhead-0 union at zc
   (ZdDeflSplitR0ZcP.dfacts_g0RP and the DEQ_PBL_SMALL row at zc). Named premises, as Section hypotheses: RDI's MI0 /
   BSLIBV0 at P's zc hooks and the gzhead-0 DEQ_PBL_SMALL row there. NEW.
   r17 (          , the RDI text): deflate_stmtP_of0zc takes ZdRdiDeflU.rdi_deflate_ok; c1p_rdi binds MI0 / BSLIBV0. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflTopP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLib3DP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflSplitR0ZcP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflTop0ZcP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiProjP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRdiBsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcRep0P.
Local Open Scope Z_scope.

(** RDI's facts at the zc hooks, and the gzhead-0 DEQ_PBL_SMALL row at zc, named *)
Definition mi0_stmtZcP : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds ->
    ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition bslibv0_stmtZcP : Prop :=
  forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
    ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds -> ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
        \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
          ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Definition pbl_small0_stmtZcP : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
  ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

Section C1P.
  Context {rc : runConstT}.
  Hypothesis MI0 : mi0_stmtZcP.
  Hypothesis BSLIBV0 : bslibv0_stmtZcP.
  Hypothesis PBLS0 : pbl_small0_stmtZcP.

  (** DFACTS0 at zc: the gzhead-0 half of ZdDeflUnionU at the zc hooks *)
  Lemma dfacts0_zcP : forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (t : DslZlib.zt)
      (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
    ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
    ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds' S p gh ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
    DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
    exists ds'' : deflate_state, ZdDeqU.DEQs ds ds''
      /\ ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds'' S p gh
      /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh
           (mkZCall inb out_cap z) flush.
  Proof.
    intros m L HA t pv z ds ds' S p gh inb out_cap flush SR DQ SA BYR IL OC FL _ HD G0.
    destruct (MI0 m L HA pv z ds SR G0) as (DW & DI0 & HW & AD).
    destruct (BSLIBV0 m L HA pv z ds (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) inb out_cap flush SR G0
                BYR IL OC FL) as (BSL & IBV).
    destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
    - exact (ZdDeflSplitR0ZcP.dfacts_g0RP m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0
               DW DI0 HW HP AD BSL IBV).
    - assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
      exact (PBLS0 m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW HS' AD BSL IBV).
  Qed.

  Theorem c1p_ok : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
  Proof. exact (ZdDeflTop0ZcP.deflate_stmtP_of0zc ZdLib3DP.SAFEP3 ZdLib3DP.DRGP3 dfacts0_zcP ZdRdiDeflU.rdi_deflate_ok). Qed.
End C1P.

(** r17 (          , the RDI text): C1p with RDI's two zc facts PROVED (ZdRdiProjP.mi0_zcP, ZdRdiBsP.bslibv0_zcP);
    only the DEQ_PBL_SMALL row at zc is left *)
Theorem c1p_rdi : forall (rc : runConstT), pbl_small0_stmtZcP ->
  @ZdStmt2DP.deflate_stmtP rc ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
Proof. intros rc P. exact (@c1p_ok rc ZdRdiProjP.mi0_zcP ZdRdiBsP.bslibv0_zcP P). Qed.
