(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadCalleeMNB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzMemcpyNBU.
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
  Variable MEMCPY_STACK_S : Z.
   
  Hypothesis HD0 : 0 <= MEMCPY_STACK_S.
   
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.

  Theorem memcpy_gz_spec_S_stmtNB_U :
    @GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S rclientS AddrUS.f_memcpy MEMCPY_STACK_S.
  Proof using HD0 GZ_RHEAP_BELOW GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_SCHED_FRAME.
    unfold GzReadCalleeMNB.memcpy_gz_spec_S_stmtNB.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
      LB LBL bs junk lo B SRC LEN DST SEP KEPT INB [PRE XPRE].
    pose proof PRE as (RH & LR & ND & RX & SPB & SYP & ERP & SR & ATL & CBK).
    pose proof SYP as (SC & STK0 & LOD & MI & _ & _).
    pose proof ERP as (EC & _ & _).
    pose proof XPRE as (_ & _ & _ & FR & _ & _ & _ & _ & _ & _ & _ & IDS).
     
    assert (WIN : forall x, bv_unsigned a0 <= x < bv_unsigned a0 + bv_unsigned a2 -> x < ATOP).
    { intros x Hx. destruct (INB x Hx) as (k & Hk & Hxk).
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k RH Hk) as (_ & _ & Hb). lia. }
    refine (evt_cut psegsUS _ _ _
              (F_memcpy.memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6 F fc m bs junk SRC LEN DST SEP MI) _).
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM
                & MI' & DST' & _).
    apply evt_done.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [exact E |].
    split; [| split; [exact DST' | exact WM]].
     
    assert (OUT : forall x : word, ~ (bv_unsigned a0 <= bv_unsigned x < bv_unsigned a0 + bv_unsigned a2) -> m' x = m x).
    { intros x Hx. apply MU. cbn [Frame.outside]. split; [exact Hx | exact I]. }
    pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU WM) as MAG.
    split; [| split].
    -  
      split; [exact MI' |].
      split.
      { refine (Frame.stk_transport psegsUS _ m m' lo (bv_unsigned sp) STK0 MU WM _).
        intros x Hx. left. cbn [Frame.outside]. split; [| exact I]. intros Hw. pose proof (WIN x Hw). lia. }
      split.
      { apply (GZ_RAUXV_HSTORE st (LB ++ LBL) m m' B RX RH WM).
        intros x [[Hx Hn] | Hx]; apply OUT; intros Hw.
        - apply Hn. exact (INB _ Hw).
        - pose proof (WIN _ Hw). lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st (LB ++ LBL) m m' RH WM).
        intros x Hx Hn. apply OUT. intros Hw. apply Hn. exact (INB _ Hw). }
      split; [exact LR |].
      split.
      { refine (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) _ m m' ATL _ WM _).
        - intros k Hk. exact (proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k RH Hk))).
        - intros x _ Hn. apply OUT. intros Hw. apply Hn. left. exact Hw. }
      split.
      { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m' _ MAG); [| exact SC].
        intros a Ha. cbn [Frame.outside]. split; [| exact I]. intros Hw.
        apply (proj2 (KEPT a Hw)). unfold GzCallP.gz_xsys. left. exact Ha. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MAG EC).
        intros a Ha. cbn [cells_size csize] in Ha. cbn [Frame.outside]. split; [| exact I]. intros Hw.
        apply (proj2 (KEPT a Hw)). unfold GzCallP.gz_xsys. right. left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m m' d SR WM).
        intros x Hx. apply OUT. intros Hw. apply (proj2 (KEPT _ Hw)). unfold GzCallP.gz_xsys. right. right. exact Hx. }
      intros k Hk. left. exact Hk.
    -  
      split; [exact FR | exact CBK].
    - split; [exact ND | exact IDS].
  Qed.
End GzMemcpyNBU.
