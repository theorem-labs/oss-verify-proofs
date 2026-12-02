(*                              SITE THEME FILE LibRepWin_r2 (        R3,    ; the     's answer       ): the laws of the FREE
   library representation [librep] (Tr2/ArmStmtP's binder) that arm 24 (OP_INF_BACK) took from the concrete LibRepP.librepP in
   11-15 and that are not fields of Tr2/ArmStmtP.arm_machP. Stated generically over librep, named after their role;        proves
   each at the concrete librepP; the composition takes them as hypotheses and discharges them at the instance.
   11-15 sources (D17b/DP/Sp/P_ibackO.v, w2 copy = the 15 Nov package's text):
   - LR_LBL_REL : l.307 [LibRepP.lux_lbl_rel LRX3] (LibRepP.v l.753), the premise lbl_rel (d_blocks d) LBL of inflateBackInit_'s
     contract (ZiBackStmtDP.inflateBackInit_stmtP l.124);
   - LR_WIN_GET : l.476-479 [WIN_GET (Section hypothesis l.99 = ZtLawsP.TREP_WIN_GET, ZtLawsP.v l.35) at LibRepP.lux_trep, with
     ZtRepP.sc_win_blk_appP / zbytes_winP] and l.541 [ZtInvProjU.zt_win_bytes_of at LibRepP.lux_ztinv]: sc_win's 32 KiB payload
     holds the table's window, which is 32 KiB of bytes;
   - LR_WIN_SET : l.700-708 [LRX_WIN_UPDATE_O l.107 = P_ibackO_aux.lrx_win_updateP l.350 (from WIN_SET l.100 = ZtLawsP.TREP_WIN_SET
     l.38) with LIB_FP_HOOK_PRES_O l.118 = P_ibackO_aux.lib_fp_hook_presP l.422]: after the window's payload is rewritten and
     nothing else of the library's blocks, the non-scratch arena and dsl.c's 88 statics bytes moved, the representation is that
     of the D-state with the new window (the model's zput (zt_set_win t w)). The frame class is lr_frame_s's (arm_machP), minus
     the window's payload.
   [lbl_rel] is D17b/DP/Tr2/LibRepP's (     , md5         ; = 11-15 LibRepP.v l.65).
                               REPUBLISHED (old md5         , in sites/attic): the restated [lbl_rel] replaced by the import of
   Tr2/LibRepP.lbl_rel (RULING      one constant); the three statements are otherwise unchanged.
   Use as Section Hypotheses  LR_LBL_REL : LR_LBL_REL_stmt librep,  LR_WIN_GET : LR_WIN_GET_stmt librep,
   LR_WIN_SET : LR_WIN_SET_stmt librep. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (* LAST; qualified: LibRepP.lbl_rel *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibRepWin.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** the library's block list follows the D-state's block table *)
  Definition LR_LBL_REL_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block), librep m d ps LA LBL -> LibRepP.lbl_rel (d_blocks d) LBL.

  (** the window: sc_win (the fourth-oldest arena block, [scratch_ok]'s (p4, A4, 32784)) holds the table's window in its
      32 KiB payload; the window is 32 KiB of bytes *)
  Definition LR_WIN_GET_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL LA0 : list block) (p4 : bptr) (A4 : Z) (b3 b2 b1 : block),
      librep m d ps LA LBL -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WIN)) (to_bytes (arr_slice (zt_win (d_t d)) 0 (Z.of_N SC_WIN)))]
      /\ arr_len (zt_win (d_t d)) = Z.of_N SC_WIN /\ (forall j, 0 <= arr_get (zt_win (d_t d)) j < 256).

  (** the window update: the new window's bytes in sc_win's payload, the rest of lr_frame_s's class unchanged *)
  Definition LR_WIN_SET_stmt : Prop :=
    forall (stH : PState) (LB : list block) (m m' : mem) (d : DS) (ps : list Z) (LA LBL LA0 : list block) (p4 : bptr) (A4 : Z)
           (b3 b2 b1 : block) (w : arr),
      librep m d ps LA LBL -> RHEAP stH (LB ++ LA ++ LBL) m -> LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> arena_blocks_of d LA ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
                 ~ (A4 + 16 <= a < A4 + 16 + Z.of_N SC_WIN) -> m' (wa a) = m (wa a)) ->
      rw_cells psegs m' (A4 + 16) [CB (Z.to_nat (Z.of_N SC_WIN)) (to_bytes (arr_slice w 0 (Z.of_N SC_WIN)))] ->
      arr_len w = Z.of_N SC_WIN -> (forall j, 0 <= arr_get w j < 256) ->
      librep m' (sd_t d (zt_set_win (d_t d) w)) ps LA LBL.
End LibRepWin.
