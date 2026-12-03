(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzOpenSB GzOpenWrapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzOpenWrapB.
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

   
  Definition gzopen_spec_s_stmtB : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
           (path mode : list Z) (lo B : Z),
      GzOpenS.cstr DPSImg.psegsS str_out m (bv_unsigned a0) path -> 0 < bv_unsigned a0 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      GzOpenSB.path_slackB DPSImg.psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a0) path ->
      Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
      GzOpenS.cstr DPSImg.psegsS str_out m (bv_unsigned a1) mode -> 0 < bv_unsigned a1 ->
      GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a1) mode ->
      @GzOpenS.cpre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZOPEN_STACK_S
        GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM DPSImg.psegsS (GzOpenS.gz_open_z path (-1) mode d) st
        (GzOpenS.gz_open_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
           gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzopen) fc None m (seg_rom DPSImg.psegsS)).

   
  Theorem gzopen_of_gz_openB :
    @GzOpenSB.gz_open_spec_s_stmtB rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS
      prelro0S rclientS AddrPS.f_gz_open bmapS gz_defrep gz_infrep GZOPEN_STACK_S ->
    gzopen_spec_s_stmtB.
  Proof.
    intros H. unfold gzopen_spec_s_stmtB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL path mode lo B C0 P0 K0 PS PL C1 P1 K1 CP.
    eapply (implM_evt DPSImg.psegsS _ _ _
              (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                        s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (Z_to_bv 64 AddrPS.f_gz_open) fc None m (seg_rom DPSImg.psegsS))).
    - zstep. zstep. zstep. apply evt_done. reflexivity.
    - intros ms' ->.
      exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL path mode (-1) lo B C0 P0 K0 PS PL ltac:(vm_compute; reflexivity)
               ltac:(unfold gz_s32; lia) C1 P1 K1 CP).
  Qed.

   
  Lemma gzopen_spec_s_stmtB_of :
    @GzOpenWrapS.gzopen_spec_s_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
      rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S -> gzopen_spec_s_stmtB.
  Proof.
    intros H. unfold gzopen_spec_s_stmtB. intros until B. intros C0 P0 K0 _ PL C1 P1 K1 CP.
    exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL path mode lo B C0 P0 K0 PL C1 P1 K1 CP).
  Qed.
End GzOpenWrapB.
