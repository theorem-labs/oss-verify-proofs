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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP AddrUS StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdKillP ZiKillP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition GZCLOSE_STACK_U : Z := 20480.

Section KillSU.
  Context {rc : runConstT}.

  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.

  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.

  Hypothesis FREE : rfree_stmt.

  #[local] Abbreviation LR := (librepP ZdRepU.srep_def ZiRepU.srep_inf trep tfp).
  #[local] Abbreviation LRat := (librepPat ZdRepU.srep_def ZiRepU.srep_inf trep tfp).

   
  Hypothesis AM_KILL_GZXU : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPSU (LRat LA HA) hpP SU_GZCLOSE GZCLOSE_STACK_U
        kill_frame_gz (ZArmsD.zkillD_gz raw_malloc raw_free g) pv F i d.

   
  Lemma kill_stmtP_of_xg : forall (entry kst : Z) (KF : DS -> DS -> Prop) (act : DS -> Monad.M PState (unit * DS)) pv F i d,
      (forall LA HA, kill_stmtPSU (LRat LA HA) hpP entry kst KF act pv F i d) ->
      kill_stmtPSU LR hpP entry kst KF act pv F i d.
  Proof using .
    intros entry kst KF act pv F i d KX. unfold kill_stmtPSU. intros until LBL.
    intros AOK MK DI SPR SP16 Hgp Htp Hra Ha0 Hfc HLOC HTCK.
    apply MemInvPKc_open in MK. destruct MK as [HA MKx].
    eapply implM_mono with (Q := kill_postPSU (LRat LA HA) hpP KF F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
      s10 s11); [pose proof (KX LA HA) as K; red in K; eapply K; eassumption|].
    intros [u d'] s' ms' P. unfold kill_postPSU in P |- *.
    destruct P as (t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & FR' & fc' & m'' & E & FRM & MI
      & REST).
    exists t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', FR', fc', m''.
    split; [exact E|]. split; [exact FRM|]. split; [eapply MemInvPc_close; exact MI| exact REST].
  Qed.

   
  Theorem KILL_SU_P : KILL_SU_stmt (ZArmsD.zkillD_def raw_malloc raw_free) (ZArmsD.zkillD_inf raw_malloc raw_free)
      (ZArmsD.zkillD_gz raw_malloc raw_free) LR hpP GZCLOSE_STACK_U.
  Proof using trep_frame trep_fp FREE AM_KILL_GZXU.
    pose proof (ZdKillP.kill_def_P_ok ZiRepU.srep_inf trep tfp ZiLawsU.srep_inf_frame_ok ZiLawsU.srep_inf_map_ok
      trep_frame trep_fp FREE) as KDEF.
    pose proof (ZiKillP.kill_inf_P_ok ZdRepU.srep_def trep tfp ZdLawsU.srep_def_frame_ok ZdLawsU.srep_def_map_ok
      trep_frame trep_fp FREE) as KINF.
    unfold KILL_SU_stmt. intros F d i pv. unfold kill_stmtSU.
    destruct (h_p (nthN i (d_h d) h_empty)) as [o|] eqn:SLOT; [|exact I].
    destruct o as [bs|bs|z ds|z st|g|fd].
    - exact I.
    - exact I.
    - exact (kill_stmtP_of_xg _ _ _ _ pv F i d (KDEF F d i z ds pv SLOT)).
    - exact (kill_stmtP_of_xg _ _ _ _ pv F i d (KINF F d i z st pv SLOT)).
    - exact (kill_stmtP_of_xg _ _ _ _ pv F i d (AM_KILL_GZXU F d i g pv SLOT)).
    - exact I.
  Qed.
End KillSU.
