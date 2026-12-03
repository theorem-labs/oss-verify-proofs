(*                              SITE THEME FILE LibRepWin_r2, UBSan (DU) twin (        R3,    ,    ,    ,    ) of the published
   plain                              (         , md5         ): the same three laws of the FREE library representation
   [librep] (D17b/DU/Tr2/ArmStmtP's binder) that arm 24 (OP_INF_BACK) takes from the concrete representation and that are not
   fields of                                 Statement bodies word for word as the plain twin's; only the vocabulary is the
   r2 UBSan one (D17b/DU: DUImg.psegs / PDSL_STATICS, DU RMalloc_iface.RHEAP, DU Tr2/ArmStmtP lib_arena / arena_blocks_of).
   11-15 sources: plain                       l.99-101, l.107, l.307, l.476-479, l.541, l.700-708 (see the plain twin's header);
   UBSan D17b/DU/Sp/A24.v l.84-86 (WIN_GET / WIN_SET / WIN_TFP = ZtLawsU.TREP_WIN_GET / _SET / _TFP), l.100 (lrx_win_update).
   [lbl_rel] is          's D17b/DU/Tr2/LibRepP's (     , md5         ; = 11-15 LibRepU.v l.59 / LibRepP.v l.65).
                               REPUBLISHED (old md5         , in                                    ): the restated [lbl_rel]
   replaced by the import of                             (            one constant; as the plain twin's        republish);
   the three statements are otherwise unchanged.
   Tree path: D17b/DU/Tr2/Sites/LibRepWin_r2.v. Proof owner (   ,    ):       , at the concrete UBSan representation.
   Use as Section Hypotheses  LR_LBL_REL : LR_LBL_REL_stmt librep,  LR_WIN_GET : LR_WIN_GET_stmt librep,
   LR_WIN_SET : LR_WIN_SET_stmt librep. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST: lbl_rel *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section LibRepWin.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** the library's block list follows the D-state's block table *)
  Definition LR_LBL_REL_stmt : Prop :=
    forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list block), librep m d ps LA LBL -> lbl_rel (d_blocks d) LBL.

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
