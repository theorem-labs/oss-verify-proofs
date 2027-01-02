(*                        (           ,    ,     b,     step 2; claim                                   , for       ): the PROOF of the
   UBSan (DU) site                                 (         's statement         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2_proof (       ): zib_libDP_r2_stmt = ZiBackStmtDU's record
   zib_libDU at the concrete inflateBack state representation brep_infU.
   ROUTE: the DU relabel of         's plain proof                                    (        ), whose field zib_laws is the 11-15
   D17b/DP/Zi/ZiBackRepP.v:59 brep_laws_P. The DU statement restates the same bstate_cells / bstate_cells_size / brep_infU /
   inf_blks_back with the UBSan names (           the 11-15 UBSan D17b/DU/Zi/ZiBackRepU.v l.34-66 holds stored replay lines and was
   not read; its proof there is the same [repeat split] / unfold form). Relabel: the plain vocabulary -> the DU one (DUImg,
   DU RMalloc*, D17b/DU/Tr2/LibRepP for fp_blks); ZRepP.HOOK_HDR -> HookU.HOOK_HDR (ZRepU.grant_at = grant_at_hz HookU.HOOK_HDR).
   The three call fields zib_init / zib_back / zib_end are the zlib inflateBack contracts: they stay Section premises (    b) with
   the record's own field types (11-15 UBSan arm: ZIB : ZiBackStmtDU.zib_libDU ZiBackRepU.brep_infU, D17b/DU/Sp/A24.v l.136). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zib_libDP_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ZibProofU.
  Context {rc : runConstT}.
  (** the zlib inflateBack contracts (11-15 UBSan A24.v:136, the call fields of ZIB; RULING     b) *)
  Hypothesis ZIB_INIT : inflateBackInit_stmtU brep_infU.
  Hypothesis ZIB_BACK : inflateBack_stmtU brep_infU.
  Hypothesis ZIB_END : inflateBackEnd_stmtU.

  (** (11-15 D17b/DP/Zi/ZiBackRepP.v:59 brep_laws_P, relabelled to the UBSan statement) *)
  Theorem brep_laws_U_r2 : brep_laws brep_infU.
  Proof.
    split.
    - intros m m' L S w ist (G & WB & j0 & j1 & jp & j3 & j3' & j4 & C & LN) AG.
      split; [exact G|]. split; [exact WB|]. exists j0, j1, jp, j3, j3', j4. split; [| exact LN].
      eapply rw_cells_agree; [exact C|]. intros x Hx. apply AG.
      destruct G as (blk & HL & ES & ROOM). unfold ISTATE_SIZE, SIZEOF_inflate_state in ROOM.
      rewrite bstate_cells_size in Hx.
      exists (is_self_blk ist), blk. split; [rewrite inf_blks_back by exact WB; left; reflexivity|]. split; [exact HL|].
      unfold HookU.HOOK_HDR in ES. lia.
    - intros m L L' S w ist (G & WB & C) AG.
      split; [| split; [exact WB| exact C]].
      destruct G as (blk & HL & ES & ROOM). exists blk. split; [| split; [exact ES| exact ROOM]].
      rewrite AG; [exact HL|]. rewrite inf_blks_back by exact WB. left. reflexivity.
  Qed.

  Theorem zib_libDP_r2_proof : zib_libDP_r2_stmt.
  Proof.
    unfold zib_libDP_r2_stmt.
    constructor; [exact brep_laws_U_r2| exact ZIB_INIT| exact ZIB_BACK| exact ZIB_END].
  Qed.
End ZibProofU.
