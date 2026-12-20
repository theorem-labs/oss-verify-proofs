(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReport Require Ubsan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC RMalloc_iface RMallocTree RMallocRep RMallocE SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 SnprintfDynSUL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorCaseSU GzErrorCaseDSU GzErrorCaseOkSU GzErrorCaseOomBSU GzErrorCaseOkBSU.
Import ListNotations.
Open Scope Z_scope.

Section SpecD.
  Context {rc : runConstT}.
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis HMALLOC : @RMallocE.rmalloc_stmt_e rc.
  Hypothesis SNP : SnprintfDynSUL.SNPRINTF_DYNUL.
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.

  Theorem report_machine : forall (str_out : Z -> Z -> Prop) (D : Z), 8240 <= D ->
    @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok str_out RMallocRep.RATP
      ArmStmtSU.prelro_cells0 RMalloc_iface.rclient_addr AddrUS.f_gz_error LibBlkMap.bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC D.
  Proof.
    intros str_out D HD. unfold GzOpenSU.gz_error_spec_sU_stmtD.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Ha0 Hal Ha1 Herr Hmsg HPO Hrep Hheap Hpre.
    assert (HD48 : 48 <= D) by lia.
    assert (HD64 : 64 <= D) by lia.
    assert (HDF : 48 + RMalloc_iface.RFREE_STACK <= D) by (unfold RMalloc_iface.RFREE_STACK; lia).
    destruct (gz_msg g) as [|b sm] eqn:Em.
    -
      destruct msg as [s|].
      + destruct (Z.eqb_spec err Z_MEM_ERROR) as [EM|NEM].
        * apply GzErrorCaseDSU.gz_error_postD_of_C.
          exact (GzErrorCaseSU.gzerr_caseA D HD48 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err (Some s) lo B Em (or_introl EM)
                   ltac:(intros E; discriminate E) Ha0 Hal Ha1 Herr Hrep Hheap Hpre).
        * destruct (DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d))
            eqn:AB.
          -- exact (GzErrorCaseDSU.gzerr_caseD_oom STRLEN D HD64 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err s lo B str_out Em NEM AB Ha0 Hal Ha1 Herr
                      Hmsg HPO Hrep Hheap Hpre).
          -- exact (GzErrorCaseOkSU.gzerr_caseD_ok STRLEN HMALLOC SNP D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err s lo B str_out Em NEM AB Ha0 Hal
                      Ha1 Herr Hmsg HPO Hrep Hheap Hpre).
      + apply GzErrorCaseDSU.gz_error_postD_of_C.
        exact (GzErrorCaseSU.gzerr_caseA D HD48 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err None lo B Em (or_intror eq_refl) (fun _ => Hmsg)
                 Ha0 Hal Ha1 Herr Hrep Hheap Hpre).
    -
      destruct msg as [s|].
      + destruct (Z.eqb_spec err Z_MEM_ERROR) as [EM|NEM].
        * apply GzErrorCaseDSU.gz_error_postD_of_C.
          exact (GzErrorCaseSU.gzerr_caseB HFREE D HDF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                   s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err (Some s) lo B b sm Em (or_introl EM)
                   ltac:(intros E; discriminate E) Ha0 Hal Ha1 Herr Hrep Hheap Hpre).
        * destruct (DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d))
            eqn:AB.
          -- exact (GzErrorCaseOomBSU.gzerr_caseD_oomB STRLEN HFREE D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err s lo B str_out b sm Em NEM AB
                      Ha0 Hal Ha1 Herr Hmsg HPO Hrep Hheap Hpre).
          -- exact (GzErrorCaseOkBSU.gzerr_caseD_okB STRLEN HFREE HMALLOC SNP D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
                      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err s lo B str_out b sm Em
                      NEM AB Ha0 Hal Ha1 Herr Hmsg HPO Hrep Hheap Hpre).
      + apply GzErrorCaseDSU.gz_error_postD_of_C.
        exact (GzErrorCaseSU.gzerr_caseB HFREE D HDF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g err None lo B b sm Em (or_intror eq_refl) (fun _ => Hmsg)
                 Ha0 Hal Ha1 Herr Hrep Hheap Hpre).
  Qed.

  Definition report_contract str_out D depth :=
    GzipReport.Ubsan.lift str_out D (report_machine str_out D depth).
  Definition gz_error_spec_sU_stmtD_U str_out D depth :=
    GzipReport.Ubsan.lower str_out D (report_contract str_out D depth).
End SpecD.
