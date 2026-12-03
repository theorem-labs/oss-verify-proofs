(*                              DU SITE minvc_step1240_r2 (        R3,    ,    ,    ), from 11-15 D17b/DP/Sp/P_dquery.v
   l.164-180 (Section Fr1240, lemma minvc_step1240: PA_fr_lib.minvc_step with the store bound SPF + 1240, the 11-15 frame's
   saves offset; plain-tactic source in w2), carried to the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_step1240_r2 (   ,    ). Proof owner:        (frame
   libraries, R5), the same proof as du/minvc_reframe_r2's lemma (11-15: "the bound only appears in the wbelow premise").
   Why a separate site: du/minvc_reframe_r2 (         ) bounds the store window at SPF + P_LOCALS_OFF (SPF + 1152), but an r2
   UBSan arm also stores into the 56 local bytes [SPF + 1152, SPF + 1208) (arm 9: target_run+0x9d4 / +0x9d8 and +0xa50 /
   +0xa68 zero the two deflatePending outputs at SPF + 1152 / SPF + 1204), exactly as 11-15 plain arms stored into
   [SPF + 1184, SPF + 1240) and used this lemma (11-15 P_dprimeO.v l.157 for the hn word; P_dquery.v for the locals).
   Changes, and nothing else: the r2 UBSan vocabulary; the bound SPF + 1240 is SPF + P_SAVES_OFF (= SPF + 1208 in the r2
   UBSan frame 1312: no conjunct of MemInvPc lies in [SPF + 1152, SPF + 1208)); the 11-15 [PA_fr_lib.wbelow W lo hi]
   (P_fr_lib.v l.37) is written out as its body (Forall over W), as du/minvc_reframe_r2 writes it. The Section's two laws
   are the explicit premises AMU_frame / AMU_vm (the arm_machP fields lr_frame, lr_vm). Use as a Section Hypothesis named
   minvc_step1240_r2 : minvc_step1240_r2_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Section Site.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the relation re-framed across a footprint inside [lo, SPF + P_SAVES_OFF) that kept the arena, the library and the
      process globals (P_dquery.v l.169-180, the 11-15 text with the r2 UBSan bound) *)
  Definition minvc_step1240_r2_stmt : Prop :=
    forall (AMU_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
                          (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
                          arena_blocks_of d LA -> librep m' d ps LA LBL)
           (AMU_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
                          d_arena d' = d_arena d -> librep m d' ps LA LBL)
           F (d d' : DS) st m m' W (c c' : vmc),
      pactx_ok F -> MemInvPc librep hp F d st m c -> PCONSTS_any F m' ->
      munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF) W ->
      mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
      VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
      d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
      MemInvPc librep hp F d' st m' c'.
End Site.
