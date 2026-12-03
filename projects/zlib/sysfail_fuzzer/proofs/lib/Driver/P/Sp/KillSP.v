(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP StdioFiles SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCloseS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require KILL_DEF_r2 KILL_DEF_r2_proof KILL_INF_r2 KILL_INF_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require AmKillGzX.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP ZtRepLawsP ZtTfpS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RF_free_spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section KillSP.
  Context {rc : runConstT}.

  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t ->
      DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t -> DslZlibS.zt_heads t' = DslZlibS.zt_heads t ->
      DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.

  Hypothesis FREE : rfree_stmt.

  Hypothesis GZCLOSE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt psegsS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
    RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC.

  Hypothesis GZ_COMP_L_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_L_stmt_nowf.
  Hypothesis GZ_COMP_BUFS_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_comp_run_bufs_stmt_nowf.
  Hypothesis GZ_ZERO_FINE_NW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.gz_zero_run_fine_stmt_nowf.

  #[local] Abbreviation LR := (librepP ZdRepP.srep_def ZiRepP.srep_inf trep tfp).
  #[local] Abbreviation LRat := (librepPat ZdRepP.srep_def ZiRepP.srep_inf trep tfp).

   
  Lemma kill_stmtP_of_xg : forall (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS)) pv F i d,
      (forall LA HA, kill_stmtPS (LRat LA HA) hpP entry kst KF act pv F i d) ->
      kill_stmtPS LR hpP entry kst KF act pv F i d.
  Proof using .
    intros entry kst KF act pv F i d KX. unfold kill_stmtPS. intros until LBL.
    intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc HLOC HTCK.
    apply MemInvPKc_open in MK. destruct MK as [HA MKx].
    eapply implM_mono with (Q := kill_postPS (LRat LA HA) hpP KF F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11); [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
    intros [u d'] s' ms' P. unfold kill_postPS in P |- *.
    destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI
      & REST).
    exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
    split; [exact E|]. split; [exact FRM|]. split; [eapply MemInvPc_close; exact MI| exact REST].
  Qed.

   
  Theorem KILL_S_P : KILL_S_stmt (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free)
      (ZArmsD.zkillD_gz raw_malloc raw_free) LR hpP.
  Proof using trep_frame trep_fp trep_t tfp_t FREE GZCLOSE GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW.
    pose proof (KILL_DEF_r2_proof.KILL_DEF_r2_proof ZiRepP.srep_inf trep tfp ZiLawsP.srep_inf_frame_ok ZiLawsP.srep_inf_map_ok
      trep_frame trep_fp FREE) as KDEF.
    pose proof (KILL_INF_r2_proof.KILL_INF_r2_proof ZdRepP.srep_def trep tfp ZdLawsP.srep_def_frame_ok ZdLawsP.srep_def_map_ok
      trep_frame trep_fp FREE) as KINF.
    pose proof (AmKillGzX.am_kill_gzx ZdRepP.srep_def ZiRepP.srep_inf trep tfp ZdLawsP.srep_def_frame_ok
      ZiLawsP.srep_inf_frame_ok trep_frame trep_fp ZdLawsP.srep_def_map_ok ZiLawsP.srep_inf_map_ok trep_t tfp_t GZCLOSE
      GZ_COMP_L_NW GZ_COMP_BUFS_NW GZ_ZERO_FINE_NW) as KGZ.
    unfold KILL_DEF_r2.KILL_DEF_r2_stmt in KDEF. unfold KILL_INF_r2.KILL_INF_r2_stmt in KINF.
    unfold KILL_S_stmt. intros F d i pv. unfold kill_stmtS.
    destruct (h_p (nthN i (d_h d) h_empty)) as [o|] eqn:SLOT; [|exact I].
    destruct o as [bs|bs|z ds|z st|g|fd].
    - exact I.
    - exact I.
    - exact (KDEF F d i z ds pv SLOT).
    - exact (KINF F d i z st pv SLOT).
    - exact (kill_stmtP_of_xg _ _ _ _ pv F i d (KGZ F d i g pv SLOT)).
    - exact I.
  Qed.
End KillSP.



Section KillSPI.
  Context {rc : runConstT}.
  Theorem KILL_S_PI :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.gzclose_spec_s_stmt psegsS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.AddrPS.f_gzclose
      RHEAP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PSpPres.rpres
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lbl_rel
      (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SchedRepS.sched_fpS rauxv_ok RATP prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.bmap
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_rhinvC ->
    KILL_S_stmt ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG
      (librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp) hpP.
  Proof.
    intros GZ.
    exact (KILL_S_P ZtRepP.trep ZtRepP.tfp ZtRepLawsP.trep_frame_ok ZtRepLawsP.trep_fp_ok ZtRepLawsP.trep_t_ok ZtTfpS.tfp_t_ok
             RF_free_spec.rfree_spec_proof GZ GzCompRunNoWf.gz_comp_run_L_nowf GzCompRunNoWf.gz_comp_run_bufs_nowf
             GzCompRunNoWf.gz_zero_run_fine_nowf).
  Qed.
End KillSPI.
