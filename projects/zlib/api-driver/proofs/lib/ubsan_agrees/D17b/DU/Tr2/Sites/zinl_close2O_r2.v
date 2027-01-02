(*                                DU TWIN of SITE zinl_close2O_r2 (        R3,    ,    ,    ), from 11-15                     
   l.403 (zinl_close2O; plain r2 text:          's                                 md5         , word for word) and its 11-15
   UBSan counterpart D17b/DU/Sp/A_sites.v l.305 (minvc_close_grow, the same closing with librep grown by LR_ARENA). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zinl_close2O_r2, carried to r2          UBSAN (pin                     ,
   lps         ). Changes from the plain text, made by                                   (counted substitutions): the r2 UBSan
   vocabulary (D17b/DU/Tr2/{PSpFrame, ArmStmtP}, DUImg, DU RMalloc*, DU RDriver_iface, AddrU, DU Sp/USpPres; same names, P_V_OFF
   = 504); zinl_grantP stated here (no DU zinl_grantO_r2: dsl_zalloc is out of line on UBSan) over du/zalloc_siteA_r2's
   zsite_common / zgrow_c and du/dsl_zalloc_spec_r2's zgrant; the conclusion MemInvPc (librepG librep) hp with du/LibRepGrant_r2.
   Who uses it on r2 UBSan: new_stream's granted block after its three hook stores (s = A + 16: zalloc at s+64, zfree at s+72,
   opaque 0 at s+80; W = [(A + 80, A + 104)]): arm 3 (jal new_stream at target_run+0x1d60), arm 14, and       's proof of
   du/new_stream_siteA_r2.
   Proof: sites/du/zinl_close2O_r2_proof.v (           , the plain proof word for word). Owner (   ):                 
   Use as a Section Hypothesis named zinl_close2O_r2 : zinl_close2O_r2_stmt. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** PA_zsite.v l.295: the edit footprint: pieces of the free stack below [sp], of V, of the fresh block's payload *)
Definition wgrow (W : list (Z * Z)) (lo sp vA A n : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= sp) \/ (vA <= fst iv /\ snd iv <= vA + VSIZE) \/ (A + 16 <= fst iv /\ snd iv <= A + 16 + n)) W.

(** zinl_grantP: the plain r2 text of sites/zinl_grantO_r2.v l.65-74 (11-15 P_zinlO.v l.209), word for word. On r2 UBSan
    dsl_zalloc is out of line, so there is no zinl_grantO_r2 DU twin; its pieces are exactly                   's granted
    outcome (zsite_common, then zallocA_post's [(true, d')] case after its d' / a0 equations; 11-15 DU A_sites.v l.141, l.150),
    over the same names zsite_common, zgrow_c (du/zalloc_siteA_r2) and zgrant (du/dsl_zalloc_spec_r2). *)
Section ZinlGrantP_r2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition zinl_grantP (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (st' : PState) (m' : mem) (errv' : word) (p : bptr) (A : Z) : Prop :=
    zsite_common F st st' d LA LBL sp m m' errv'
    /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
    /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A (16 + n))
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (zgrant d p (16 + n)) (zgrow_c c A (16 + n)) /\ vm_wf (zgrant d p (16 + n))
    /\ arena_chain psegs m' A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA)
    /\ scratch_ok m' (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA)
    /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
    /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
End ZinlGrantP_r2.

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
