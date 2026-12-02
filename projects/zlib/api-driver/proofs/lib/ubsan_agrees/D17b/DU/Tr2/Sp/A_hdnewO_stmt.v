(*                               (                              ; the split agreed with           /                 ;       
       /     /     ):                                = the UBSan twin of          's                                (        ;
   itself the 11-15 w2 D17b/DP/Sp/A_hdnewO_stmt.v over the r2 vocabulary; 11-15 has no UBSan text). ONLY its imports moved to
   the DU vocabulary (D17b/DP AddrP, DPImg, RMalloc*, StdioFiles, RDriver_iface -> D17b/DU; D17b/DP/Tr2 PSpFrame, ArmStmtP,
   LibRepP -> D17b/DU/Tr2; the vocabulary hdr_cellsO / hdr_fitsO / hbufO from sites/du/HdNew_r2 (module
   D17b.DU.Tr2.Sites.HdNew_r2, the file du/igethdr_siteO_r2 states its header premises with;     one copy)); statement and
   names unchanged. Tool                      Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.A_hdnewO_stmt. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Export HdNew_r2.   (* hdr_cellsO, hdr_fitsO, hbufO *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section HdNewSiteO.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIBPX := (librepPx srep_def srep_inf trep tfp).

  (** THE SITE: [d]'s table gains the record [g] under the fresh id; the library's relation, held over the arena list
      [LA0] before the arm's grants, stands over [pre ++ LA0] at the new table; the struct's address is filed under
      the new id. One memory [m]: the model step moves nothing. [hb] = the struct's block (dsl_zalloc(80): 96 bytes),
      [eb] / [nb] / [cb] = the buffers' blocks where the record has the buffer. *)
  Definition hd_new_site_stmtO : Prop :=
    forall (F : actxP) (st : PState) (m : mem) (d : DS) (ps : list Z) (LA0 LBL pre : list block) (HA : Z -> option Z)
           (g : gz_header) (hb eb nb cb : block) (pe pn pc : Z),
      LIBPX m d ps LA0 LBL HA ->
      RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
      In hb pre -> blk_size hb = 96 -> hdr_cellsO m (blk_addr hb + 16) g pe pn pc -> hdr_fitsO g ->
      hbufO m pre (gzh_extra g) eb pe -> hbufO m pre (gzh_name g) nb pn -> hbufO m pre (gzh_comment g) cb pc ->
      (gzh_extra g <> None -> eb <> hb) ->
      (gzh_name g <> None -> nb <> hb /\ (gzh_extra g <> None -> nb <> eb)) ->
      (gzh_comment g <> None -> cb <> hb /\ (gzh_extra g <> None -> cb <> eb) /\ (gzh_name g <> None -> cb <> nb)) ->
      let hid := zt_next_hid (d_t d) in
      let t' := snd (zt_new_head (d_t d) g) in
      exists HA' : Z -> option Z,
        HA' hid = Some (blk_addr hb + 16) /\ 0 < hid
        /\ LIBPX m (sd_t d t') ps (pre ++ LA0) LBL HA'
        /\ In hid (map fst (zt_heads t')) /\ hd_lookup (zt_heads t') hid = g
        /\ ~ In hid (map fst (zt_ibufs t')).
End HdNewSiteO.
