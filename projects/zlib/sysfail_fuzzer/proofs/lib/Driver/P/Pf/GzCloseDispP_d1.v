(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzcwFieldsP_d1.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.

Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

Section GzCloseDisp.
  Context {rc : runConstT}.
   
  Hypothesis GZR :
    @GzCloseS.gzclose_r_spec_s_stmt rc PS GzCallConcP.gzc_SYS_B AddrPS.f_gzclose_r GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Hypothesis GZW :
    @GzCloseS.gzclose_w_spec_s_stmt rc PS GzCallConcP.gzc_SYS_B AddrPS.f_gzclose_w GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.

  Theorem gzclose_disp_d1 :
    @GzCloseS.gzclose_spec_s_stmt rc PS GzCallConcP.gzc_SYS_B AddrPS.f_gzclose GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    unfold GzCloseS.gzclose_spec_s_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha0 Hp PRE.
    assert (PR : 0 <= p < 2 ^ 64).
    { rewrite <- Ha0. pose proof (bv_unsigned_in_range _ a0) as R0. unfold bv_modulus in R0. cbn in R0. lia. }
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (_ & (HR & _) & _).
    destruct (GzcwFieldsP_d1.gzrep_fieldsW _ _ _ _ _ _ HR) as (pa & ma & ia & oa & CMD & _).
    pose proof HR as (pa' & ma' & ia' & oa' & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
    to_evtP.
     
    zstep. br_f Bn.
    destruct MD as [MR|MW].
    -  
      rewrite MR in CMD. unfold GZ_READ in CMD.
      zstep. rewrite (sx32_small 7247 ltac:(lia)). zstep. zstep. zstep. br_f Bm. zstep.
      apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_r_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_r_z, GzCloseM.gzclose_m. rewrite MR. reflexivity. }
      rewrite EZ.
      eapply GZR; [apply unsigned_lit; lia| exact Hp| exact MR| exact PRE].
    -  
      rewrite MW in CMD. unfold GZ_WRITE in CMD.
      zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_t Bm. zstep.
      apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_w_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_w_z, GzCloseM.gzclose_m. rewrite MW. reflexivity. }
      rewrite EZ.
      eapply GZW; [apply unsigned_lit; lia| exact Hp| exact MW| exact PRE].
  Qed.
End GzCloseDisp.
