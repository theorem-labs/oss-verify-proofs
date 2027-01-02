(*                               (                              ; the split agreed with           and                 ;
              /     ):                               = the UBSan twin of          's                              
   (8c83e55b; itself the 11-15 w2 D17b/DP/Sp/A_ihdrO_stmt.v over the r2 vocabulary; 11-15 has no UBSan text). ONLY its
   imports moved to the DU vocabulary (D17b/DP AddrP, DPImg, RMalloc*, StdioFiles, RDriver_iface -> D17b/DU; D17b/DP/Tr2
   PSpFrame, ArmStmtP, LibRepP -> D17b/DU/Tr2; D17b/DP/Tr2/Sp ZtRepP ->       's D17b/DU/Tr2/Sp/ZtRepU, also in the
   qualified names); statements and names unchanged. Tool                      Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_ihdrO_stmt. Proofs: D17b/DU/Tr2/Sp/A_ihdrO.v. *)
(*                          , a trial text in my tree F/trial/tre: THE STATEMENTS OF ARM 18's TWO TABLE SITES on the
   ORIGINAL (no-patch) plain image, the steps of ZArmsGen.op_inf_header that run no machine code beside       's
   header-node site (A_hdnewO_stmt.hd_new_site_stmtO): the driver view filed for the new header (ZArmsGen.ib_put) and
   the ihdr record (zt_set_ihdr after an accepted inflateGetHeader).
   STATEMENTS ONLY: Definitions and no proof; an arm takes each as ONE named Section hypothesis until its proof stands.
   ITS FORM. Callee level, as hd_new_site_stmtO: no row of target_run, no register, no sp. Over the abstract stream
   representations (srep_def, srep_inf) at the CONCRETE tables (ZtRepU.trep / ZtRepU.tfp): the ihdr record is
   ZtRepU.ihdr_rep's.
   - ib_put_site_stmtO: the library relation at a fixed memory survives filing, under a header id that has no view yet,
     a view that is the header's own three buffers. The law under it: ZtLawsU.TREP_IBUF_PUT (trep), LibRepP.
     ztinv_ibuf_put (the model invariants); the footprint: the new view clears no buffer (ZtRepU.view_ranges is empty).
   - set_ihdr_site_stmtO: the library relation moves across the arm's write of the 48-byte record at PDSL_STATICS + 40
     to the table naming the header in ihdr. The law under it: ZtLawsU.TREP_SET_IHDR, LibRepP.ztinv_set_ihdr; the
     streams and the payloads lie in the heap, apart from the statics (RHEAP, LibRepP.rheap_not_statics).
   r0. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section IhdrSitesO.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  #[local] Abbreviation LIBPX := (librepPx srep_def srep_inf ZtRepU.trep ZtRepU.tfp).

  (** THE VIEW SITE (ZArmsGen.ib_put hid b, right after hd_new): [hid] is a header of [d]'s table with no view yet, not
      the one ihdr names, named by no deflate stream; [b] is the header's own three buffers. One memory [m]. *)
  Definition ib_put_site_stmtO : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) (HA : Z -> option Z) (hid : Z) (b : ibufs),
      LIBPX m d ps LA LBL HA ->
      In hid (map fst (zt_heads (d_t d))) -> ~ In hid (map fst (zt_ibufs (d_t d))) -> zt_ihdr (d_t d) <> hid ->
      (forall e z ds, In e (d_h d) -> h_p e = Some (ZO_def z ds) -> ds_gzhead ds <> hid) ->
      ib_extra b = gzh_extra (hd_lookup (zt_heads (d_t d)) hid) ->
      ib_name b = gzh_name (hd_lookup (zt_heads (d_t d)) hid) ->
      ib_comm b = gzh_comment (hd_lookup (zt_heads (d_t d)) hid) ->
      LIBPX m (sd_t d (zt_set_ibufs (d_t d) (ib_update (zt_ibufs (d_t d)) hid b))) ps LA LBL HA.

  (** THE IHDR SITE (zt_set_ihdr t hid after inflateGetHeader returned Z_OK): [hid] has a view; the arm's write of the
      48-byte record at PDSL_STATICS + 40 leaves [m'] with ZtRepU.ihdr_rep at the table naming [hid]; nothing else moved.
      RHEAP over the arm's blocks places every stream and payload in the heap. *)
  Definition set_ihdr_site_stmtO : Prop :=
    forall (st : PState) (m m' : mem) (d : DS) (ps : list Z) (LB LA LBL : list block) (HA : Z -> option Z) (hid : Z),
      LIBPX m d ps LA LBL HA -> RHEAP st (LB ++ LA ++ LBL) m ->
      hid <> 0 -> In hid (map fst (zt_ibufs (d_t d))) ->
      ZtRepU.ihdr_rep m' (zt_set_ihdr (d_t d) hid) HA ->
      munch [(PDSL_STATICS + 40, PDSL_STATICS + 88)] m m' -> wmono psegs m m' ->
      LIBPX m' (sd_t d (zt_set_ihdr (d_t d) hid)) ps LA LBL HA.
End IhdrSitesO.
