(*              (Part D, Z1c,           ): ZdLib3DU's DFACTS6x3 (dfacts_stmt SAFEU3) as the union of ZdDeflSplitRU's
   dfacts_g0R (gzhead 0) and dfacts_gnR (gzhead <> 0) at PBL >= 2048 and the DEQ_PBL_SMALL rows at PBL < 2048 (        /
          's,                    item 2: their statements are pbl_small0_stmtU / pbl_smallG_stmtU below). The rest is
   named, as Section hypotheses of the union: RDI's facts of a represented state, MI0 (gzhead 0: dwf, DI, HWI, DADLER2),
   BSLIBV0 (F0a's two result-side facts) and MIG (gzhead <> 0: DIG, the wrap premise, HWI, DADLER2), and BYX (the
   record's extra field is bytes, trep's). No call class is named: the front's Z_OK return at GZIP_STATE (finding 4) is
   SAFEF's (       's       ). ZD2_U is ZdLib3DU.zd_lib3DU_of dfacts_union3 with BS_ROOM_SD, SETDICT and COPY. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLib2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLib3DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSplitRU.
Import ListNotations.
Local Open Scope Z_scope.

(** DEQ_PBL_SMALL at gzhead 0: dfacts_g0R's premises with PBL < 2048 *)
Definition pbl_small0_stmtU : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

(** DEQ_PBL_SMALL at gzhead <> 0: dfacts_gnR's premises with PBL < 2048 *)
Definition pbl_smallG_stmtU : Prop :=
  forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header) (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> ds_lit_bufsize ds * 4 < 2048 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib3DU.SAFEU3 gzh ds ds'' gh (mkZCall inb out_cap z) flush.

(** RDI's facts the union reads, named for the composition *)
Definition mi0_stmtU : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
    dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition bslibv0_stmtU : Prop :=
  forall (m : word -> option byte) L HA pv z ds (gzh : gz_header) (inb : list Z) out_cap flush,
    ZdRepU.srep_def m L HA pv z ds -> ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    /\ (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
        \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
          ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8).
Definition mig_stmtU : Prop :=
  forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds -> ds_gzhead ds <> 0 ->
    DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Definition byx_stmtU : Prop :=
  forall (m : word -> option byte) (t : DslZlib.zt) (LA : list block) HA g, ZtRepU.trep m t LA HA ->
    bytes (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).

Section Union.
  Hypothesis MI0 : mi0_stmtU.
  Hypothesis BSLIBV0 : bslibv0_stmtU.
  Hypothesis MIG : mig_stmtU.
  Hypothesis BYX : byx_stmtU.
  Hypothesis PBLS0 : pbl_small0_stmtU.
  Hypothesis PBLSG : pbl_smallG_stmtU.

  Theorem dfacts_union3 : ZdLib2DU.dfacts_stmt ZdLib3DU.SAFEU3.
  Proof.
    intros m L HA LA t pv z ds ds' S p gh inb out_cap flush SR DQ SA TR BYR IL OC FL _ HD _.
    destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G1].
    - destruct (MI0 m L HA pv z ds SR G0) as (DW & DI0 & HW & AD).
      destruct (BSLIBV0 m L HA pv z ds (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) inb out_cap flush SR G0
                  BYR IL OC FL) as (BSL & IBV).
      destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
      + exact (ZdDeflSplitRU.dfacts_g0R m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0
                 DW DI0 HW HP AD BSL IBV).
      + assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
        exact (PBLS0 m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G0 DW DI0 HW HS' AD BSL IBV).
    - destruct (MIG m L HA pv z ds SR G1) as (DG & W & HW & AD).
      pose proof (BYX m t LA HA (ds_gzhead ds) TR) as BY.
      destruct (Z_le_gt_dec 512 (ds_lit_bufsize ds * 4)) as [HP|HS].
      + exact (ZdDeflSplitRU.dfacts_gnR m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G1
                 DG W HW HP AD BY).
      + assert (HS' : ds_lit_bufsize ds * 4 < 2048) by lia.
        exact (PBLSG m L HA pv z ds ds' S p gh _ inb out_cap flush SR DQ SA BYR IL OC FL HD G1 DG W HW HS' AD BY).
  Qed.
End Union.
