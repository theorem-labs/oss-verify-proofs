(*                             PLAIN SITE minvc_reframe_h_r2 (        R3,    ,    ,    ,    ; proof owner:       , as
                                            by    ), the plain twin of          's                                       (same base
   name, same statement text over the plain vocabulary). 11-15                                l.126-140 (minvc_reframe_h, Section
   SitesH l.60-73; the plain text in w2), the c-keeping re-packaging after a fragment that touched V / the stack only but CHANGED
   the handle table, the new D-state's library representation supplied at the OLD memory. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.minvc_reframe_h_r2 (   ).
   Carried to the r2 plain vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv}: the Section's LR_FRAME and LR_VM laws
   (A_sitesHP.v l.64-68) are the explicit premises AMU_frame / AMU_vm (the arm_machP fields lr_frame, lr_vm), the 11-15
   [wbelow W lo hi] (P_fr_lib.v l.37) is written out as its body (Forall over W), P_LOCALS_OFF is the r2 plain value (1168) by name.
   Nothing else changed (the DU twin's text with D17b.DU -> D17b.DP, AddrU -> AddrP, DUImg -> DPImg,               ->              ).
   Used by plain arm 13 after its inlined dsl_hset (target_run+0xd28 .. +0xd4c, target_run+0x2e84): V.h re-filed (munch [V+192,
   V+576)), the library representation of the new D-state from LibRepDef_r2.LR_DEF_HN_CLEAR at the old memory. Use as a Section
   Hypothesis named minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Site.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** A_sitesHP.v l.126-140 *)
  Definition minvc_reframe_h_r2_stmt : Prop :=
    forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                          (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                          arena_blocks_of d LA -> librep m' d ps LA LBL)
           (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                          d_arena d' = d_arena d -> librep m d' ps LA LBL)
           F (d d' : DS) st m m' W (c c' : vmc) LA LBL errv,
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
      librep m d' (pws c') LA LBL ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
      pactx_ok F -> PCONSTS_any F m' ->
      munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF) W ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
      VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
      d_arena d' = d_arena d -> d_t d' = d_t d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      MemInvPc librep hp F d' st m' c'.
End Site.
