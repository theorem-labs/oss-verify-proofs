(*                              DU SITE zalloc_siteA_r2 (        R3,    ,    ), from 11-15 UBSan D17b/DU/Sp/A_sites.v l.168
   (zalloc_siteA), its post l.150 (zallocA_post), l.141 (zsite_common), l.53 (zgrow_c), Section hypotheses l.85-93 (LR_FRAME,
   LR_VM, LR_ARENA, MALLOC, TW) (plain-tactic source w2; the plain twin                       zalloc_siteP is the same text).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zalloc_siteA_r2 (   ,                       ). Owner of the
   proof:        (agreed         the 11-15 statement, true branch with librep at the OLD d and old LA).
   Carried to r2          UBSAN (pin                     , lps         ), nothing stronger:
   - the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} (same names as plain): actxU -> actxP, actx_ok -> pactx_ok,
     MemInvUc's pieces as in Tr2 MemInvPc, presU F (winV F) -> presP F (winVP F), ustdout_ptr_cells -> stdout_ptr_cells,
     urelro_cells0 -> prelro_cells0, U_V_OFF (11-15: 448) -> P_V_OFF (r2 UBSan: 504);
   - LR_FRAME's statics range U_DSLC_LO..U_DSLC_HI -> PLIB_W_LO..PLIB_W_HI (the arm_machP field lr_frame of Tr2/ArmStmtP);
   - the machine callee: du/dsl_zalloc_spec_r2 (           , PROVED by            U_DSL_ZALLOC, ZALLOC_STACK, zgrant, vwin_al);
   - the five Section hypotheses become premises of the closed statement, in the 11-15 Section's order.
   r2 code: dsl_zalloc+0x0..+0xa8 is the 11-15 shape (du/dsl_zalloc_spec_r2's header). Callers on r2 UBSan from an arm at sp = SPF,
   e.g. arm 12 target_run+0x958 (n = 112, a0 = SPF+504, ra = target_run+0x95c).
   USE: [Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.] in a Section with Context {rc : runConstT}. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** V's cell record after a granted dsl_zalloc of total [t] at header address [A] (A_sites.v l.53) *)
Definition zgrow_c (c : vmc) (A t : Z) : vmc := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_arena c A (mv_live c + t).

Section ZallocSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** what every outcome leaves: the callee-independent pieces at the new memory, the caller's frames in [sp, SPF+504) intact
      (A_sites.v l.141) *)
  Definition zsite_common (F : actxP) (st st' : PState) (d : DS) (LA LBL : list block) (sp : Z) (m m' : mem) (errv' : word) : Prop :=
    mem_inv psegs m' /\ stk psegs m' (ac_lo F) sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' (ac_ab F) /\ ps_so st' = ps_so st
    /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st')
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ stdout_ptr_cells m' /\ prelro_cells0 m'
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
    /\ presP F (winVP F) m m'
    /\ rpres (ac_lb F ++ LA ++ LBL) sp (vwin_al (ac_sp F + P_V_OFF)) m m'.

  (** the post (A_sites.v l.150) *)
  Definition zallocA_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegs)
      /\ zsite_common F st st' d LA LBL sp m m' errv'
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegs m' (ac_sp F + P_V_OFF) c /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA
                          /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + n) /\ a0 = wz (A + 16) /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A (16 + n)) /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegs m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_ok m' d' ((p, A, 16 + n) :: LA)
             /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
         end.

  (** THE SITE (A_sites.v l.168), the Section hypotheses l.85-93 as premises *)
  Definition zalloc_siteA_r2_body : Prop :=
    forall F (d : DS) st m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) sp -> ac_lo F + ZALLOC_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    0 <= n <= 65536 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zallocA_post F d st c LA LBL m sp n x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz U_DSL_ZALLOC) fc None m (seg_rom psegs)).
End ZallocSiteA.

(** the closed statement: the 11-15 Section hypotheses LR_FRAME, LR_VM, LR_ARENA (the arm_machP field shapes lr_frame,
    lr_vm, lr_arena of Tr2/ArmStmtP), MALLOC, TW as premises *)
Definition zalloc_siteA_r2_stmt {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlib.zobj -> Z -> Prop) : Prop :=
  (forall m m' d ps LA LBL, librep m d ps LA LBL ->
     (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
     arena_blocks_of d LA -> librep m' d ps LA LBL) ->
  (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
     d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
  (forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
     d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL) ->
  rmalloc_stmt -> towrite_stmt ->
  @zalloc_siteA_r2_body rc librep hp.
