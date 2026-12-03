(*                                DU SITE minv_reframe_r2 (        R3,    ,    ), from 11-15 D17b/DP/Sp/P_fr_lib.v l.292 (minv_reframe, graded package        ). *)
(* Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minv_reframe_r2 (   ,                       ). It replaces the
   top-level                                   (md5         , now in sites/attic/): the same statement, base name without the
   U_ prefix (   ), definition renamed U_minv_reframe_r2_stmt -> minv_reframe_r2_stmt.
   The 11-15 lemma's statement carried to the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv} (       , UBSan
   section: in the r2 UBSan pin dsl_step is inlined, so the UBSan walk has the plain shape and ports the plain 11-15 proof).
   The only r2 change: the footprint bound SPF + 1184 (the 11-15 locals offset) is SPF + 1152 (P_LOCALS_OFF of the r2 UBSan
   frame 1312). The 11-15 [wbelow W lo hi] (P_fr_lib.v l.37) is written out as its body (Forall over W). The plain twin is
   built (           D17b/DP/Tr2/Pf/P_fr_lib.minv_reframe) and is no site. Proof owner:        (   ,    ), as
   D17b/DU/Tr2/Sp/P_fr_lib.minv_reframe (   ). Use as a Section Hypothesis named minv_reframe_r2 : minv_reframe_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Site.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** closing [MemInvP] after a fragment whose footprint lies in [lo, SPF + 1152) and that kept the arena, the library and the
      process globals (the spine's V / scratch / S writes); the const band at [m'] is handed in ([PCONSTS_any]) *)
  Definition minv_reframe_r2_stmt : Prop :=
    forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                          (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                          arena_blocks_of d LA -> librep m' d ps LA LBL)
           (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                          d_arena d' = d_arena d -> librep m d' ps LA LBL)
           F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
      (* the opened invariant at m *)
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m ->
      rauxv_ok m (ac_ab F) ->
      PCONSTS_any F m' ->
      (* the context *)
      pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
      (* the fragment *)
      munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + 1152) W ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
      VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
      d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      MemInvP librep hp F d' st m'.
End Site.
