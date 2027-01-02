(*                                   PLAIN SITE zalloc_siteA_r2 (        R3,    ,    ,    ,    ,    ), the plain twin of
                              (         , same base name by    ). 11-15                                  l.174 (zalloc_siteP),
   its post l.156 (zallocA_post), l.147 (zsite_common), l.59 (zgrow_c), Section hypotheses l.91-99 (LR_FRAME, LR_VM, LR_ARENA,
   MALLOC, TW) (plain-tactic source; the UBSan A_sites.v zalloc_siteA is the same text). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2 (   ). Proof owner:        (as for the DU twin).
   Carried to r2          PLAIN (pin                     , lps         ), nothing stronger:
   - the r2 plain vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP} (P_V_OFF = 520; 11-15: 536);
   - zgrow_c and zsite_common are NOT restated (   ): imported from the published plain site zinl_grantO_r2 (         ), which
     carries PA_zsite.v l.59 / l.147 word for word; zgrant and vwin_al come with it from zinl_mallocO_r2;
   - the machine callee: the plain sites/dsl_zalloc_spec_r2 (         , PROVED: P_DSL_ZALLOC, P_ZALLOC_STACK);
   - the five Section hypotheses become premises of the closed statement, in the 11-15 Section's order (as the DU twin).
   r2 code: dsl_zalloc+0x0..+0x84 is the 11-15 plain shape (dsl_zalloc_spec_r2's header). Callers on r2 plain at any 16-aligned
   sp below SPF: want_def+0x60 (sp = SPF - 80, n = 112, ra want_def+0x64), want_inf+0x54, keep+0x44.
   USE: [Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.] in a Section with Context {rc : runConstT}. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZallocSiteA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the post (PA_zsite.v l.156); zsite_common is zinl_grantO_r2's (PA_zsite.v l.147) *)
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

  (** THE SITE (PA_zsite.v l.174), the Section hypotheses l.91-99 as premises *)
  Definition zalloc_siteA_r2_body : Prop :=
    forall F (d : DS) st m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) sp -> ac_lo F + P_ZALLOC_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    0 <= n <= 65536 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zallocA_post F d st c LA LBL m sp n x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz P_DSL_ZALLOC) fc None m (seg_rom psegs)).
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
