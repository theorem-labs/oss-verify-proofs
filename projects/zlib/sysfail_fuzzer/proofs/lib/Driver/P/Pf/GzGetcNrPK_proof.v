(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzRdOpsP AddrPS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section NrPK41.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZGETC_DEPTH_S : Z.
   
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.

   
  Theorem gzgetc_nr_specPK :
    @GzRdOpsP.gzgetc_nr_stmtPK rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep AddrPS.f_gzgetc GZGETC_DEPTH_S.
  Proof using RPRES_REFL.
    intros p g. unfold GzRdOpsP.rdo_contractX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep _ Hm _ _.
    unfold GzRdOpsP.no_args3 in Hargs.
    assert (HW : gz_mode g = GZ_WRITE) by (eapply GzRdOpsNrP.nr_mode; first [exact Hrep | exact Hm]).
    apply GzRdOpsNrP.nr_implM with (r := (-1, g)).
    { unfold GzRdOpsM.gzgetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    apply (GzRdOpsNrP.gzgetc_nr_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hargs HW Hc L1 L2 L3 L4).
    intros a0' a1' a2' a3' Ha0'. subst a0'. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
    split; [reflexivity|].
    split; [eapply GzRdOpsNrP.nr_post; first [exact RPRES_REFL | exact Hpre]|].
    split; [reflexivity|].
    unfold GzRdOpsP.rdo_nrpost. exact (conj eq_refl (conj eq_refl (conj Hrep (fun H => H)))).
  Qed.
End NrPK41.

 
Theorem gzgetc_nr_specPK_C {rc : runConstT} (D : Z) :
  @GzRdOpsP.gzgetc_nr_stmtPK rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
    GzRepsC.gz_defrepC GzRepsC.gz_infrepC AddrPS.f_gzgetc D.
Proof. apply gzgetc_nr_specPK. exact PSpPres.rpres_refl. Qed.
