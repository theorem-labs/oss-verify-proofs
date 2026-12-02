(*                      (           ,    ,    ,    ,    ; claim             , split agreed with           /            
         ): r2 port of 11-15 w2 D17b/DP/Sp/A_hdnewO_stmt.v to D17b/DP/Tr2/Sp/A_hdnewO_stmt.v (RULING      same module and
   names). CHANGES ONLY: the imports (Tr2/PSpFrame, Tr2/ArmStmtP, Tr2/LibRepP); and the three vocabulary Definitions of the
   11-15 text (hdr_cellsO l.52, hdr_fitsO l.68, hbufO l.76) are NOT restated: they are IMPORTED from          's shared
   vocabulary file sites/HdNew_r2.v, which holds them word for word (RULING      one copy; the combined sites dsethdr_siteO_r2
   and infhdr_siteO_r2 state their header premises with the same file). [hd_new_site_stmtO] is the 11-15 text word for word
   (l.84-113). STATEMENT ONLY. The 11-15 comment follows.
   (11-15) THE STATEMENT OF THE HEADER-NODE SITE on the ORIGINAL (no-patch) plain image, for plain arms 8 (def_header) and
   18 (inf_header). WHAT IT IS. The model's [ZArmsGen.hd_new g] files a gz_header record under the fresh id zt_next_hid: no
   machine instruction runs. The arm has, by then, a fresh 96-byte arena block holding the 80-byte struct and, for each of
   the three optional buffers, a fresh arena block holding its bytes; the library's relation still stands over the arena
   list [LA0] it had before those grants (the new blocks [pre] are no one's yet). The site turns that into the library's
   relation over the whole arena [pre ++ LA0] at the table with the new record, and names the struct's address under the
   new id in the header map, which is what ZdStmt2DP.deflateSetHeader_stmtP (arm 8) and the inflateGetHeader statement
   (arm 18) ask ([HA hid = Some hp], [0 < hid]). ITS FORM. Callee level: no row of target_run, no register, no sp. Over the
   abstract representations (srep_def, srep_inf, trep, tfp); at the concrete tables (ZtRepP.trep / tfp) it is the content
   of LuNewHeadP.lu_new_head with the packaging of A_hdnewO.hd_new_siteO. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Export HdNew_r2.   (* hdr_cellsO, hdr_fitsO, hbufO *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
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
