(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzReadNrSUK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadNrSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section NrSUK39.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZREADX_DEPTH_SU : Z.
  Hypothesis HDR : 48 <= GZREADX_DEPTH_SU.
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.

   
  Theorem gzread_nr_specSUK :
    @GzReadNrSUK.gzread_nr_stmtSUK rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS bmapS
      gz_defrep gz_infrep GZREADX_DEPTH_SU.
  Proof using BMAP_IN FDH FIH GZ_RAUXV_FRAME GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RPRES_STK GZ_SCHED_BELOW GZ_SCHED_FRAME HDR.
    intros p g b len. unfold GzReadPW2.rdo_contractBK.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _ _.
    destruct Hargs as (Ha0 & _ & _). destruct Hm as (HPU & Hm).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof (GzReadNrSU_proof.nr_mode39 gz_defrep gz_infrep _ _ _ _ Hrep Hm) as HW.
    apply GzReadNrSU_proof.nr_implM39 with (r := (-1, [], g)).
    { unfold GzReadM.gzread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (GzReadNrSU_proof.nr_below39 RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (GzReadNrSU_proof.gzread_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 HPU HW Hc
             L1 L2 L3 L4 HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a3' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (GzReadNrSU_proof.munch1_word39 m m' (q - 48) q x MU Hx)).
    pose proof (GzReadNrSU_proof.magree_of_munch139 m m' (q - 48) q MU WM) as MA.
    exists t0, t1, t2, a1, a2, a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (GzReadNrSU_proof.nr_callpost39 RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                     GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                     GZREADX_DEPTH_SU 0 48 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl ltac:(lia) Hpre Uq MA WM MI' ST')|].
    split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAP_IN _ _ _ _ Hk)|].
    unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
    exact (GzReadNrSU_proof.nr_reppost39 RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH m m' L p g st (LB ++ LBL) lo q 48
             ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.
End NrSUK39.
