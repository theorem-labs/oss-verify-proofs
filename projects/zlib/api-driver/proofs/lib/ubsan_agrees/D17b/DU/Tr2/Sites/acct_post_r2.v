(*                           SITE acct_post_r2, UBSan (DU) twin (        R3,    ; row P_H1_ACCT): the arm-level corollaries of
                           , as the plain twin                              (md5         ) does for the plain pin: each takes an
   arm from an r2 UBSan accounting-tail entry straight to [arm_postP librep hp F k d m0 gp tp (tt, account_fun (Z.of_N k) rcv d4) st].
   11-15 sources: P_infO_lib.acct_from_tailK + P_tails.tail_generic / og_t3788, composed as every 11-15 arm did
   (e.g. D17b/DP/Sp/P_getdict.v l.222-225). Tree path: D17b/DU/Tr2/Sites/acct_post_r2.v. Proofs (      ): D17b/DU/Tr2/Sp/P_infO_lib.v.
   USE (in a Section with Context {rc : runConstT}): Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
   Entries (symbol + offset, r2 UBSan pin):
     acct_post_generic  target_run+0x2944  s5 = k, s10 = rcv, arm_regsP otherwise
     acct_post_t3788    target_run+0x2928  op word at SPF+144 = k, s10 = rcv; s3 s4 s5 s6 s7 s8 s11 free (re-set by the block)
     acct_post_t292c    target_run+0x292c  as t3788 with s8 = statics in place
     acct_post_t2930    target_run+0x2930  as t3788 with s8, s11 = 1 in place
     acct_post_t2934    target_run+0x2934  as t3788 with s6 = SPF+696, s8, s11 in place
   (The UBSan counter blocks are reached only from the tail's own branches, and the pin has no rc-specialised tails: no other
   entries.) The law premises are the arm_machP fields lr_frame and lr_vm (D17b/DU/Tr2/ArmStmtP). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MEM := (word -> option byte).

Section AcctPost.
  Context {rc : runConstT}.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.

  (** the two law shapes (D17b/DU/Tr2/ArmStmtP.arm_machP fields lr_frame, lr_vm) *)
  Definition lr_frame_law : Prop :=
    forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Definition lr_vm_law : Prop :=
    forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.

  (** the 11-15 acct_from_tailK premises at a tail entry, plus the op range and frm0 *)
  Definition acct_pre (F : actxP) (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z) (fc : bv 32) : Prop :=
    pactx_ok F /\ d_n_ok d < d_budget d /\ d_n_liberr d < d_budget d /\ d_n_skip d < d_budget d /\ 0 <= rcv <= 2
    /\ Z.of_N k < 256
    /\ MemInvPc librep hp F d4 st m4 c /\ pscratch F m4 /\ presP F (winArmP F) m0 m4 /\ dinv d4 /\ arm_frame d d4 /\ frm0 fc.

  (** the arm's post as the target of a tail entry *)
  Definition acct_goal (F : actxP) (k : N) (d d4 : DS) (m0 : MEM) (st : PState) (rcv : Z) : machine_state -> Prop :=
    arm_postP librep hp F k d m0 (wz (ac_gp F)) (wz RATP) (tt, account_fun (Z.of_N k) rcv d4) st.

  Definition acct_post_generic_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (arm_regsP F ra (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (Z.of_N k)) (wz rcv) t3 t4 t5 t6)
              FR (wz P_TAIL_GENERIC) fc None m4 (seg_rom psegs)).

  Definition acct_post_t3788_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_OP_SPILL) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
                   s3 s4 s5 s6 s7 s8 (wz (ac_sp F + P_VH_END)) (wz rcv) s11 t3 t4 t5 t6)
              FR (wz P_T3788) fc None m4 (seg_rom psegs)).

  Definition acct_post_t292c_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_OP_SPILL) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
                   s3 s4 s5 s6 s7 (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) (wz rcv) s11 t3 t4 t5 t6)
              FR (wz P_T292C) fc None m4 (seg_rom psegs)).

  Definition acct_post_t2930_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_OP_SPILL) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
                   s3 s4 s5 s6 s7 (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) (wz rcv) (wz 1) t3 t4 t5 t6)
              FR (wz P_T2930) fc None m4 (seg_rom psegs)).

  Definition acct_post_t2934_r2_stmt : Prop :=
    lr_frame_law -> lr_vm_law ->
    forall F (k : N) (d d4 : DS) (m0 m4 : MEM) (st : PState) (c : vmc) (rcv : Z)
           (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
      acct_pre F k d d4 m0 m4 st c rcv fc ->
      rw_cells psegs m4 (ac_sp F + P_OP_SPILL) [C8 (wz (Z.of_N k))] ->
      evt psegs (acct_goal F k d d4 m0 st rcv)
          (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
                   s3 s4 s5 (wz (ac_sp F + P_VH_OFF)) s7 (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END)) (wz rcv) (wz 1) t3 t4 t5 t6)
              FR (wz P_T2934) fc None m4 (seg_rom psegs)).
End AcctPost.
