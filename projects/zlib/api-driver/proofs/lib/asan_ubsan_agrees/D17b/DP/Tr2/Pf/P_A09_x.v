(*                       STAGE X of arm 9 (def_prime) on the r2 plain pin,                                           
   (      ): every way of the arm ends at target_run+0x2c24 (mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j +0x3acc) with the op in
   s10, cfg_len in s6 and the arm's rc in s11. From that pc, with the invariant for the model's last state and the accounting's
   rc, the machine reaches the arm's post: my walk P_A09_walk.p9_x, then       's shared accounting tail (              
   acct_tailK_r2.v: tail_generic_r2 at target_run+0x3acc and acct_from_tailK_r2; 11-15: P_tails_x.tail_36ac and
   P_infO_lib.acct_from_tailK). The ld s6,208(sp) gives pk_cfg (ac_k F); PK_CFG (RULING R6) makes it ac_cfg F.
   SECTION HYPOTHESES: LR_FRAME, LR_VM (     the arm_machP fields lr_frame, lr_vm; 11-15 srep_def_frame .. trep_fp,
   P_dprimeO_x.v l.57-63), tail_generic_r2, acct_from_tailK_r2 (R3,       ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A09_walk.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** the band word at SPF + 208 (const_cells' 17th cell) is the context's config pointer (11-15: none; r2's exit reload) *)
Lemma band208 : forall (F : actxP) (m : mem), PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 208) [C8 (Z_to_bv 64 (pk_cfg (ac_k F)))].
Proof.
  intros F m (af & rp & PC1 & _).
  assert (E : const_cells (ac_k F) af rp =
              firstn 16 (const_cells (ac_k F) af rp) ++ [C8 (Z_to_bv 64 (pk_cfg (ac_k F)))] ++ skipn 17 (const_cells (ac_k F) af rp))
    by reflexivity.
  rewrite E in PC1. apply rw_cells_app in PC1 as [_ PC2]. apply rw_cells_app in PC2 as [PC3 _].
  change (cells_size (firstn 16 (const_cells (ac_k F) af rp))) with 128%nat in PC3.
  replace (ac_sp F + P_BAND_OFF + Z.of_nat 128) with (ac_sp F + 208) in PC3 by (unfold P_BAND_OFF; lia). exact PC3.
Qed.

Section Arm9X.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** + 0x2c24 with the op in s10, cfg_len in s6 and the arm's rc in s11: the arm's post, for the accounting at rc *)
  Lemma dprime_exit_r2 : forall (F : actxP) (d d9 : DS) (m m9 : mem) (st9 : PState) (c9 : vmc) (rcv : Z) (FR9 : bvmap 5 word) (fc9 : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
    pactx_ok F -> pk_cfg (ac_k F) = ac_cfg F ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d9 st9 m9 c9 -> pscratch F m9 -> presP F (winArmP F) m m9 -> dinv d9 -> arm_frame d d9 -> frm0 fc9 ->
    evt psegs (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun 9 rcv d9) st9)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 1) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 (ac_sp F + P_VH_END))
               (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 9) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FR9 (Z_to_bv 64 P9_EXIT) fc9 None m9 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2.
    intros F d d9 m m9 st9 c9 rcv FR9 fc9 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31
           AOK PKC NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9 FRM9.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 9%N d d9 m m9 st9 c9 rcv AOK NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9)
      as (WFC9 & V9 & MEMI9 & SP0 & SPB & PRM9 & TK).
    pose proof MC9 as (LA & LBL & errv & _ & _ & _ & BAND9 & _).
    pose proof (band208 F m9 BAND9) as C208.
    pose proof AOK as (A16 & _).
    (* ==== + 0x2c24: mv s3,s10 ; mv s10,s6 ; ld s6,208(sp) ; j + 0x3acc ==== *)
    eapply (p9_x _ (ac_sp F) (pk_cfg (ac_k F)) m9 FR9 fc9);
      [ exact SP0 | unfold P_TR_FRAME in SPB; lia | clear -A16; Z.div_mod_to_equations; lia | exact C208 | ].
    rewrite PKC.
    (* ==== + 0x3acc: the shared accounting tail (      ) ==== *)
    pose proof (tail_generic_r2 (arm_postP librep hp F 9%N d m (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N 9%N) rcv d9) st9)
                  (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 (Z.of_N 9%N) rcv
                  x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31
                  ltac:(cbn; lia) RCB V9 PRM9 MEMI9) as TG.
    unfold plregs, P_TAIL_GENERIC, wz in TG. unfold P_ACCT. unfold wz in TK.
    apply TG. exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (Z.of_N 9%N)) (Z_to_bv 64 rcv) x28 x29 x30 x31 FR9 fc9 FRM9).
  Qed.
End Arm9X.
