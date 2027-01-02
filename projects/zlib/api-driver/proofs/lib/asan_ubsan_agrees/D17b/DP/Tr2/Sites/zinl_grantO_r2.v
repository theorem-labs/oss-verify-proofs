(*                              SITE zinl_grantO_r2 (        R3,    ,     for       ,    ; claim                                  ),
   from 11-15 D17b/DP/Sp/P_zinlO.v l.222 (zinl_grantO, Section ZinlSiteO l.197-381, its Section hypotheses LR_FRAME l.202 and
   LR_ARENA l.205 over the free librep / hp), carried to r2          PLAIN (pin                     , lps         ). Text taken
   from the plain-tactic source w2 D17b/DP/Sp/P_zinlO.v. Its vocabulary, carried word for word (no built r2 module holds it yet):
   P_zinlO.v l.209 zinl_grantP; D17b/DP/Sp/PA_zsite.v l.59 zgrow_c, l.147 zsite_common; zinl_malP, zgrant, vwin_al,
   ZINL_STACK_P from zinl_mallocO_r2 (Sites root,    ).
   r2 changes: the r2 frame through Tr2/PSpFrame and Tr2/ArmStmtP (P_V_OFF = 520, 11-15 536); the Section hypotheses LR_FRAME
   and LR_ARENA become the statement's first two premises (lr_frame / lr_arena field shapes of Tr2/ArmStmtP.arm_machP).
   zinl_grantP's librep conjunct stays at LA, the list WITHOUT the new block, as 11-15 has it (      's requirement, so the
   arm can re-package it as MemInvPc (librepG librep) hp for the creating call sites,    ).
   Who uses it on r2 plain: the inlined dsl_zalloc copies in target_run after their memset and four link stores (arm 12:
   target_run+0x820 .. +0x83c). Proof owner:        (11-15 proof P_zinlO.v l.231-357).
   Use as a Section Hypothesis named zinl_grantO_r2 : zinl_grantO_r2_stmt librep hp. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** PA_zsite.v l.59: V's cell record after a granted dsl_zalloc of total [t] at header address [A] *)
Definition zgrow_c (c : vmc) (A t : Z) : vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c A (mv_live c + t).

Section ZinlSiteO_r2.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** PA_zsite.v l.147: what a zalloc site leaves of the process (the r2 frame) *)
  Definition zsite_common (F : actxP) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegs m' /\ stk psegs m' (ac_lo F) sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
    /\ presP F (winVP F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (vwin_al (ac_sp F + P_V_OFF)) m m'.

  (** P_zinlO.v l.209: what an arm gets back: PA_zsite.zallocA_post's granted case without the register file *)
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

  (** P_zinlO.v l.222: THE GRANT: the opened invariant at the entry memory [m], malloc's return [m2], and the memory [m'] after
      the copy's memset and its four link stores *)
  Definition zinl_grantO_r2_stmt : Prop :=
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    (forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
       d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
    forall (F : actxP) (d : DS) (st st' : PState) (m m2 m' : mem) (c : vmc) (LA LBL : list block) (errv errv2 : word)
           (sp n : Z) (p : bptr) (A : Z),
      pactx_ok F ->
      VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
      arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
      bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
      blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
      rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
      stk psegs m (ac_lo F) sp -> ac_lo F + ZINL_STACK_P <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
      0 <= n <= 65536 -> d_live d + (16 + n) <= 4194304 ->
      (* the call *)
      zinl_malP (ac_lo F) (ac_ab F) sp n st st' (ac_lb F ++ LA ++ LBL) m m2 p A errv2 ->
      (* memset and the link, as the copy's rows leave them *)
      munch [(A, A + (16 + n)); (ac_sp F + P_V_OFF + 176, ac_sp F + P_V_OFF + 192)] m2 m' -> wmono psegs m2 m' -> mem_inv psegs m' ->
      rw_cells psegs m' A [C8 (wz (mv_arena c)); C8 (wz (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
      VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A (16 + n)) ->
      zinl_grantP F d st c LA LBL m sp n st' m' errv2 p A.
End ZinlSiteO_r2.
