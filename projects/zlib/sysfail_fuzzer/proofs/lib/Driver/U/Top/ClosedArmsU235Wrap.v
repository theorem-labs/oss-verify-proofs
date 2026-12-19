(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenPathS.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzOpenSB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU GzOpenSUB.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzOpenWrapU.
  Context {rc : runConstT}.
  

  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZOPEN_STACK_S : Z.

   
  Definition gzopen_spec_sU_stmt : Prop :=
    @GzOpenPathS.statement rc psegsUS AddrUS.f_gzopen SYS_B RHEAP lbl_relS sched_rep sched_fp
      rauxv_okS str_out RATPS prelro0S rclientS GZOPEN_STACK_S
      (GzOpenSU.gz_open_postU psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
        bmapS gz_defrep gz_infrep).

  Theorem gzopen_of_gz_openU :
    @GzOpenSUB.gz_open_spec_sU_stmtB rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
      rclientS AddrUS.f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S ->
    gzopen_spec_sU_stmt.
  Proof.
    intros H. unfold gzopen_spec_sU_stmt, GzOpenPathS.statement.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL path mode lo B C0 P0 K0 PS PL C1 P1 K1 CP.
    eapply (implM_evt psegsUS _ _ _
              (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                        s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (Z_to_bv 64 AddrUS.f_gz_open) fc None m (seg_rom psegsUS))).
    - zstep. zstep. zstep. apply evt_done. reflexivity.
    - intros ms' ->.
      exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL path mode (-1) lo B C0 P0 K0 PS PL ltac:(vm_compute; reflexivity)
               ltac:(unfold gz_s32; lia) C1 P1 K1 CP).
  Qed.
End GzOpenWrapU.
