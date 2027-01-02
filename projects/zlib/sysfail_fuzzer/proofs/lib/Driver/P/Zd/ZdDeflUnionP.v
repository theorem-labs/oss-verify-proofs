(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdDeflTopP ZdLib2DP ZdLib3DP ZdDeflSplitRP.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition pbl_small0_stmtP : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

 
Definition pbl_smallG_stmtP : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib3DP.SAFEP3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

 
Definition mi0_stmtP : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
    dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition bslibv0_stmtP : Prop :=
  forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
    ZdRepP.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
        \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
          ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Definition mig_stmtP : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds -> ds_gzhead ds <> 0 ->
    DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition byx_stmtP : Prop :=
  forall (m : word -> option byte) (t : DslZlibS.zt) (LA : list block) HA g, ZtRepP.trep m t LA HA ->
    bytes (match gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).

Section Union.
  Hypothesis MI0 : mi0_stmtP.
  Hypothesis BSLIBV0 : bslibv0_stmtP.
  Hypothesis MIG : mig_stmtP.
  Hypothesis BYX : byx_stmtP.
  Hypothesis PBLS0 : pbl_small0_stmtP.
  Hypothesis PBLSG : pbl_smallG_stmtP.

  Theorem dfacts_union3P : ZdLib2DP.dfacts_stmtP ZdLib3DP.SAFEP3.
  Proof.
    intros m L HA LA t pv z ds ds' S p gh inb out_cap flush SR DQ SA TR BYR IL OC FL _ HD _.
    destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G1].
    - destruct (MI0 m L HA pv z ds SR G0) as (DW & DI0 & HW & AD).
      destruct (BSLIBV0 m L HA pv z ds (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds)) inb out_cap flush SR G0
                  BYR IL OC FL) as (BSL & IBV).
      destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
      + exact (ZdDeflSplitRP.dfacts_g0RP m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0
                 DW DI0 HW HP AD BSL IBV).
      + assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
        exact (PBLS0 m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW HS' AD BSL IBV).
    - destruct (MIG m L HA pv z ds SR G1) as (DG & W & HW & AD).
      pose proof (BYX m t LA HA (ds_gzhead ds) TR) as BY.
      destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
      + exact (ZdDeflSplitRP.dfacts_gnRP m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G1
                 DG W HW HP AD BY).
      + assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
        exact (PBLSG m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G1 DG W HW HS' AD BY).
  Qed.
End Union.
