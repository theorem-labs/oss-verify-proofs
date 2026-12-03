(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS GzZrC0 GzZrC0b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Gz_initKit2SP Gz_initProofSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

Section GzInitAt5P.
  Context {rc : runConstT}.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZE : @GzOpenS.gz_error_spec_s_stmtD rc psegsS AddrPS.d_fabsent GzCallConcP.gzc_RHEAP
                     GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                     GzCallConcP.gzc_rauxv_ok str_out GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
                     GzCallConcP.gzc_rclient AddrPS.f_gz_error GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
                     GzRepsC.gz_infrepC GzWriteDS.GZERROR_DEPTH_P.
  Hypothesis DINIT : @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc psegsS AddrPS.d_fabsent GzCallConcP.gzc_RHEAP
                       GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
                       GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
                       GzRepsC.gz_defrepC AddrPS.f_deflateInit2_ ZdStmtDP.P_ZLIB_VERSION_STR ZdStmtDP.ZD_STACK_P.

   
  Theorem zinit_at5_P : @GzZrC0b.zinit_at5 rc GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    exact (Gz_initProofSP.gz_init_proofP str_out GZ_STR_OUT_RO GZE DINIT).
  Qed.

   
  Theorem zinit_at5_P_ge : forall D T, GzWriteDS.GZINIT_DEPTH_P <= D -> GzWriteDS.GZINIT_TICKS_D <= T ->
    @GzZrC0b.zinit_at5 rc D T.
  Proof using DINIT GZE GZ_STR_OUT_RO rc str_out.
    intros D T HD HT. unfold GzZrC0b.zinit_at5.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g lo B Ha0 HWH HSZ PRE.
    pose proof PRE as PRE0.
    destruct PRE0 as ((_ & _ & _ & _ & _ & (_ & HSTK & _ & HMI & _ & _) & _ & _ & _ & _) &
                      (_ & HSP16 & HRA & _ & _ & _ & _ & _ & _ & _ & _ & _)).
    assert (DI0 : 0 <= GzWriteDS.GZINIT_DEPTH_P) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (GzWalkKitP.gzk_cpre_lower psegsS AddrPS.d_fabsent GzCallConcP.gzc_RHEAP GzCallConcP.gzc_lbl_rel
                  GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                  GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rheap_frame GzCallConcP.gzc_rauxv_frame
                  GzCallConcP.gzc_sched_frame GzCallConcP.gzc_sched_below GzCallConcP.gzc_prelro_frame
                  Gz_initKit2SP.gzi_tls_below
                  D T 0 GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D m m st d LB LBL ra ra sp tp fc lo B
                  ltac:(lia) DI0 ltac:(clear - HD; lia) HT PRE (fun x _ => eq_refl)
                  (DrvAgree.magree_refl psegsS _ m) (Frame.wmono_refl psegsS m) HMI
                  ltac:(replace (bv_unsigned sp - 0) with (bv_unsigned sp) by lia; exact HSTK)
                  ltac:(rewrite Z.sub_0_r; exact HSP16) HRA) as PRE1.
    replace (bv_unsigned sp - 0) with (bv_unsigned sp) in PRE1 by lia.
    rewrite Z_to_bv_bv_unsigned in PRE1.
    exact (zinit_at5_P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m st d LB LBL p g lo B Ha0 HWH HSZ PRE1).
  Qed.
End GzInitAt5P.
