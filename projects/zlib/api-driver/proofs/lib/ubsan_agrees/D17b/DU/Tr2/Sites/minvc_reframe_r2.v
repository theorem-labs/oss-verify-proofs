(*                              DU SITE minvc_reframe_r2 (        R3,    ,    ), from 11-15 D17b/DP/Sp/PA_fr_lib.v l.347
   (minvc_reframe, Section over librep / hp; graded package        , plain-tactic source in w2). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_r2 (   ,    ). Proof owner:        (frame libraries, R5),
   as D17b/DU/Tr2/Sp/PA_fr_lib.minvc_reframe (   ).
   It is the cell-record-EXPLICIT companion of sites/du/minv_reframe_r2.v (           ; 11-15 P_fr_lib.v l.292, conclusion
   MemInvP): the same premises in the 11-15 PA_fr_lib order (the band PCONSTS_any F m' after arena_blocks_of, as the 11-15
   Orig/ edition), and the conclusion MemInvPc librep hp F d' st m' c' for the GIVEN record c'. An arm needs the explicit form
   when a later call site names V's record (for example inflatePrime_siteP_r2's a0 = nthN slot (pws c) 0 after the operand reads
   moved V's pc: 11-15 P_primeO.v l.319-326).
   Carried to the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}; the only text changes: the 11-15
   [wbelow W lo hi] (P_fr_lib.v l.35) is written out as its body (Forall over W), and the bound stays symbolic
   (ac_sp F + P_LOCALS_OFF, = SPF + 1152 in the r2 UBSan frame 1312). No plain r2 twin is published or built (w2                
   has minv_reframe, not minvc_reframe). Use as a Section Hypothesis named minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp. *)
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

  (** closing [MemInvPc] for a GIVEN record [c'] after a fragment whose footprint lies in [lo, SPF + P_LOCALS_OFF) and that
      kept the arena, the library and the process globals (the spine's V / slot / scratch writes) *)
  Definition minvc_reframe_r2_stmt : Prop :=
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
      (* the context *)
      pactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
      PCONSTS_any F m' ->   (* the band, from the caller *)
      (* the fragment *)
      munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF) W ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
      VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
      d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      MemInvPc librep hp F d' st m' c'.
End Site.
