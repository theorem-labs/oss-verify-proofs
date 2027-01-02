(*                              SITE zinl_close2O_r2 (        R3,    ,    ,     for        at its request       ,    ; claim
                                     ), from 11-15 D17b/DP/Sp/P_zinlO.v l.403 (zinl_close2O, Section ZinlSite2O l.386-426: the
   pending-grant closing over the concrete librepP, its proof PA_grow2.minvc_close_grow2P), carried to r2          PLAIN (pin
                       , lps         ). Text taken from the plain-tactic source w2 D17b/DP/Sp/P_zinlO.v.
   r2 changes: (1) over the FREE librep / hp (R7): the 11-15 conclusion [MemInvPc (librepGP srep_def srep_inf trep tfp) hpP] becomes
   [MemInvPc (librepG librep) hp] with       's LibRepGrant_r2.librepG (= the pre-grant librep at the D-state [d] and the arena
   list without the new head block: the form deflateInit2_siteO_r2 takes at its call); (2) the 11-15 Section hypotheses (the four
   srep / trep frame laws of librepP) become ONE premise, LR_FRAME in Tr2/ArmStmtP.arm_machP.lr_frame's field shape (the only law
   the closing needs over a free librep: the 11-15 PA_zsite.minvc_close_growP route, the librep conjunct framed from m1 to m2);
   (3) the r2 frame (P_V_OFF = 520) through Tr2/PSpFrame / Tr2/ArmStmtP; (4) [wgrow], the edit footprint, carried word for word
   from 11-15 D17b/DP/Sp/PA_zsite.v l.295 (no built r2 module holds it yet).
   Who uses it on r2 plain: the inlined dsl_zalloc copies whose block becomes a z_stream before a creating call: arm 3 after its
   hook stores (target_run+0x18e4 .. +0x1904, W = [(A + 80, A + 96)]), arm 14 likewise (      ).
   Proof: sites/zinl_close2O_r2_proof.v (         ). Use as a Section Hypothesis named zinl_close2O_r2 : zinl_close2O_r2_stmt. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 LibRepGrant_r2.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** PA_zsite.v l.295: the edit footprint: pieces of the free stack below [sp], of V, of the fresh block's payload *)
Definition wgrow (W : list (Z * Z)) (lo sp vA A n : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= sp) \/ (vA <= fst iv /\ snd iv <= vA + VSIZE) \/ (A + 16 <= fst iv /\ snd iv <= A + 16 + n)) W.

(** P_zinlO.v l.403: THE CLOSING, pending-grant form: [zinl_grantP] at [m1], the copy's own edits [W] of the fresh block / V /
    the free stack up to [m2], V's record [c2] and the D-state [d2] after the grant -> the creating sites' pre-call invariant *)
Definition zinl_close2O_r2_stmt {rc : runConstT} : Prop :=
  forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  forall (F : actxP) (d d2 : DS) (st st1 : PState) (m m1 m2 : mem) (W : list (Z * Z)) (c c2 : vmc) (LA LBL : list block)
         (errv1 : word) (p : bptr) (A n sp : Z),
    pactx_ok F ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    zinl_grantP librep hp F d st c LA LBL m sp n st1 m1 errv1 p A -> sp <= ac_sp F -> 0 <= n ->
    munch W m1 m2 -> wmono psegs m1 m2 -> wgrow W (ac_lo F) sp (ac_sp F + P_V_OFF) A n ->
    mem_inv psegs m2 -> stk psegs m2 (ac_lo F) (ac_sp F) -> PCONSTS_any F m2 ->
    VAT psegs m2 (ac_sp F + P_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = (p, 16 + n) :: d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d ->
    MemInvPc (librepG librep) hp F d2 st1 m2 c2.
