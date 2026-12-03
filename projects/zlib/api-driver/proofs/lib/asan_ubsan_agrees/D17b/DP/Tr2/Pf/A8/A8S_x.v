(*                       r2 PLAIN ARM 8, STAGE X, THE EXIT,                 11-15 text                        (dhdr_exit;
         ). Every way out of arm 8 lands at target_run+0x3ac4 (A8M_head.dh_land: ld s8,256(sp) ; add s4,sp,712) with the op
   in s3 and the arm's rc in s11, s5 / s6 / s7 / s9 / s10 in place; from target_run+0x3acc (P_ACCT)       's shared
   accounting tail (sites/acct_post_r2.acct_post_generic_r2_stmt, row P_H1_ACCT, R3.5) gives the arm's post for the
   accounted state. 11-15: P_tails_x.tail_84 + P_infO_lib.acct_from_tailK (now one site at r2's tail entry).
   SECTION HYPOTHESES: acct_post_generic_r2 (sites/acct_post_r2.v; 11-15 P_dhdrO_x.v l.79 acct_from_tailK), LR_FRAME and
   LR_VM (     arm_machP.lr_frame / lr_vm; 11-15 P_dhdrO_x.v l.56-63 srep_def_frame .. trep_fp, acct_from_tailK's four). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Arm8X.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : lr_frame_law librep.
  Hypothesis LR_VM : lr_vm_law librep.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.

  (** +0x3ac4 with the op (8) in s3, s5 = 1, s6 = cfg, s7 = &V.h[16], s9 = basis, s10 = cfg_len and the arm's rc in s11:
      the arm's post, for the accounting at rc *)
  Lemma dhdr_exit : forall (F : actxP) (d d9 : DS) (m m9 : mem) (st9 : PState) (c9 : vmc) (rcv : Z) (FR9 : bvmap 5 word) (fc9 : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x24 x28 x29 x30 x31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d9 st9 m9 c9 -> pscratch F m9 -> presP F (winArmP F) m m9 -> dinv d9 -> arm_frame d d9 -> frm0 fc9 ->
    evt psegs (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun 8 rcv d9) st9)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
               (Z_to_bv 64 8) x20 (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) x24
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FR9 (Z_to_bv 64 P8_LAND) fc9 None m9 (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2.
    intros F d d9 m m9 st9 c9 rcv FR9 fc9 x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x24 x28 x29 x30 x31
           AOK NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9 FRM9.
    pose proof MC9 as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct BAND as (af9 & rp9 & PC9).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* ld s8,256(sp) ; add s4,sp,712 *)
    eapply (dh_land _ (ac_sp F) (ac_k F) af9 rp9 m9 FR9 fc9); [lia| lia| exact MEMI| exact PC9|].
    (* the shared accounting tail from P_ACCT *)
    pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 8%N d d9 m m9 st9 c9 rcv
                  x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 FR9 fc9) as T.
    unfold acct_goal, arm_regsP in T. change (Z.of_N 8) with 8 in T. unfold wz in T. unfold P_TAIL_GENERIC in T.
    apply T. unfold acct_pre.
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC9 (conj PSCR9 (conj PRA9 (conj DI9 (conj AF9 FRM9))))))))))).
    lia.
  Qed.
End Arm8X.
