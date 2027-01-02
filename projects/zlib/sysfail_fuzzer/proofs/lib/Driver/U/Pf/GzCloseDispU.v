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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzCloseSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCloseRWalkU.    
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Local Ltac to_evtD :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Local Lemma land7_mod8D : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GzCloseDispU.
  Context {rc : runConstT}.
   
  Hypothesis GZR :
    @GzCloseSU.gzclose_r_spec_sU_stmt rc PS GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_r GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Hypothesis GZW :
    @GzCloseSU.gzclose_w_spec_sU_stmt rc PS GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose_w GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.

  Theorem gzclose_dispU :
    @GzCloseSU.gzclose_spec_sU_stmt rc PS GzCallConcU.gzc_SYS_BU AddrUS.f_gzclose GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC.
  Proof using GZR GZW.
    unfold GzCloseSU.gzclose_spec_sU_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B Ha0 [Hp Hal] PRE.
    assert (PR : 0 <= p < 2 ^ 64).
    { rewrite <- Ha0. pose proof (bv_unsigned_in_range _ a0) as R0. unfold bv_modulus in R0. cbn in R0. lia. }
    assert (A0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    subst a0.
    pose proof PRE as PRE'. unfold GzCloseS.gzclose_pre in PRE'. destruct PRE' as (_ & (HR & _) & _).
    destruct (GzCloseRWalkU.gzrep_fieldsU _ _ _ _ _ _ HR) as (pa & ma & ia & oa & CMD & _).
    pose proof HR as (pa' & ma' & ia' & oa' & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP).
    to_evtD.
     
    zstep. br_f Bn.
     
    zstep. rewrite (land7_mod8D p ltac:(lia) Hal). zstep. br_f Bal.
    destruct MD as [MR|MW].
    -  
      rewrite MR in CMD. unfold GZ_READ in CMD.
      zstep. rewrite (sx32_small 7247 ltac:(lia)). zstep. zstep. zstep. br_f Bm. zstep.
      apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_r_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_r_z, GzCloseM.gzclose_m. rewrite MR. reflexivity. }
      rewrite EZ.
      eapply GZR; [apply unsigned_lit; lia| exact (conj Hp Hal)| exact MR| exact PRE].
    -  
      rewrite MW in CMD. unfold GZ_WRITE in CMD.
      zstep. rewrite (sx32_small 31153 ltac:(lia)). zstep. zstep. zstep. br_t Bm. zstep.
      apply evt_done.
      assert (EZ : GzCloseS.gzclose_z g d = GzCloseS.gzclose_w_z g d).
      { unfold GzCloseS.gzclose_z, GzCloseS.gzclose_w_z, GzCloseM.gzclose_m. rewrite MW. reflexivity. }
      rewrite EZ.
      eapply GZW; [apply unsigned_lit; lia| exact (conj Hp Hal)| exact MW| exact PRE].
  Qed.
End GzCloseDispU.
