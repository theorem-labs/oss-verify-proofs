(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface GzWriteDSU ArmStmtSU GzCallConcU GzRepsC GzFlushSU5K.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlDisU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Open Scope Z_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

 
Definition GZFLUSH_FRAME_U : Z := 32.

Lemma gzflush_prologue_U : GzWriteDSU.prologue_at AddrUS.f_gzflush GZFLUSH_FRAME_U.
Proof. unfold GzWriteDSU.prologue_at. vm_refl. Qed.

 
 
Definition GZERRNULL_DEPTH_U : Z := GzWriteDSU.GZERROR_FRAME_U + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK.
 
Definition GZFLUSH_DEPTH_U : Z :=
  GZFLUSH_FRAME_U + Z.max GZERRNULL_DEPTH_U (Z.max GzWriteDSU.GZZERO_DEPTH_U GzWriteDSU.GZCOMP_DEPTH_U).

 
Lemma GZFLUSH_DEPTH_U_val : GZFLUSH_DEPTH_U = 16672.
Proof. vm_compute. reflexivity. Qed.

 
#[local] Ltac depth_lia := repeat split; apply Z.leb_le; vm_compute; reflexivity.

 
Lemma gzflush_depth_inst_U :
  GZFLUSH_FRAME_U + GZERRNULL_DEPTH_U <= GZFLUSH_DEPTH_U /\ GZFLUSH_FRAME_U + GzWriteDSU.GZZERO_DEPTH_U <= GZFLUSH_DEPTH_U
  /\ GZFLUSH_FRAME_U + GzWriteDSU.GZCOMP_DEPTH_U <= GZFLUSH_DEPTH_U.
Proof. depth_lia. Qed.

 
Lemma gzflush_depth_atK_U :
  0 <= GzWriteDSU.GZCOMP_DEPTH_U /\ GzWriteDSU.GZCOMP_DEPTH_U + 80 <= GZFLUSH_DEPTH_U
  /\ 0 <= GzWriteDSU.GZINIT_DEPTH_U /\ GzWriteDSU.GZINIT_DEPTH_U + 80 <= GZFLUSH_DEPTH_U
  /\ 0 <= GZERRNULL_DEPTH_U /\ 48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK <= GZERRNULL_DEPTH_U
  /\ GZERRNULL_DEPTH_U + 32 <= GZFLUSH_DEPTH_U.
Proof. depth_lia. Qed.

 
Lemma gzflush_depth_le_arm_U : 0 <= GZFLUSH_DEPTH_U <= ArmStmtSU.ARM_STACK_SU.
Proof. depth_lia. Qed.

Section GzFlushStackU.
  Context {rc : runConstT}.

   
  Theorem gzflush_atKU_depthU : forall Tc Ti : Z,
    GzZrC0fU.ZCOMPU GzWriteDSU.GZCOMP_DEPTH_U Tc -> GzZrC0fU.ZINITU GzWriteDSU.GZINIT_DEPTH_U Ti ->
    0 <= Tc <= 8 -> 0 <= Ti <= 16 ->
    @GzFlushSU5K.gzflush_spec_sU5K_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU AddrUS.f_gzflush
      GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
      GzCallConcU.gzc_prelro0U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZFLUSH_DEPTH_U.
  Proof.
    intros Tc Ti HC HI [HTc0 HTc] [HTi0 HTi].
    destruct gzflush_depth_atK_U as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
    exact (GzFlDisU.gzflush_atKU_c GZFLUSH_DEPTH_U GzWriteDSU.GZCOMP_DEPTH_U Tc GzWriteDSU.GZINIT_DEPTH_U Ti
             GZERRNULL_DEPTH_U HC HI H1 H2 HTc0 HTc H3 H4 HTi0 HTi H5 H6 H7).
  Qed.
End GzFlushStackU.
