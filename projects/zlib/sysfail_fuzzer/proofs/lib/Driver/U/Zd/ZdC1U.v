(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLib3DU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflSplitR0ZcU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflTop0ZcU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiProjU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcRep0U.
Local Open Scope Z_scope.

 
Definition mi0_stmtZc : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds ->
    ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition bslibv0_stmtZc : Prop :=
  forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
    ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds -> ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
        \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
          ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Definition pbl_small0_stmtZc : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
  ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

Section C1.
  Context {rc : runConstT}.
  Hypothesis MI0 : mi0_stmtZc.
  Hypothesis BSLIBV0 : bslibv0_stmtZc.
  Hypothesis PBLS0 : pbl_small0_stmtZc.

   
  Lemma dfacts0_zc : forall (m : word -> option byte) (L : N -> option block) (HA : Z -> option Z) (t : DslZlibS.zt)
      (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
    ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
    ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds' S p gh ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
    DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
    exists ds'' : deflate_state, ZdDeqU.DEQs ds ds''
      /\ ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds'' S p gh
      /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) ds ds'' gh
           (mkZCall inb out_cap z) flush.
  Proof.
    intros m L HA t pv z ds ds' S p gh inb out_cap flush SR DQ SA BYR IL OC FL _ HD G0.
    destruct (MI0 m L HA pv z ds SR G0) as (DW & DI0 & HW & AD).
    destruct (BSLIBV0 m L HA pv z ds (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) inb out_cap flush SR G0
                BYR IL OC FL) as (BSL & IBV).
    destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
    - exact (ZdDeflSplitR0ZcU.dfacts_g0R m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0
               DW DI0 HW HP AD BSL IBV).
    - assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
      exact (PBLS0 m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW HS' AD BSL IBV).
  Qed.

  Theorem c1_ok : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).
  Proof. exact (ZdDeflTop0ZcU.deflate_stmtU_of0zc ZdLib3DU.SAFEU3 ZdLib3DU.DRGU3 dfacts0_zc ZdRdiDeflU.rdi_deflate_ok). Qed.
End C1.



Theorem c1_rdi : forall (rc : runConstT), pbl_small0_stmtZc ->
  @ZdStmt2DU.deflate_stmtU rc ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).
Proof. intros rc P. exact (@c1_ok rc ZdRdiProjU.mi0_zc ZdRdiBsU.bslibv0_zc P). Qed.
