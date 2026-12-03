(*                   (       team              ;                  ; ROUTE K,                         ): the leaf ARM07_I of
   P_C_inst1 (           19bcc112; stage 1 takes it as ARM07_P ZD2_P ZD_INIT2_P ZSD ZSI) at the CONCRETE instance, for every
   zser_def / zser_inf, from the row proof D17b/DP/Tr2/Seg/P_A07_proof.v (                  , in      ), one closing
   tactic per goal in its Section order. The keep site is at librepP by ROUTE K: keepP below = keep_siteO_stmt_r2_of_H over
         's generic keep proof at librepPH HA (lrH_* incl. lrH_file,       's KILL_*_r2H at HA). Contracts not yet proved,
   Section hypotheses named after ZContractsP's lemmas: ZD2_P (deflateGetDictionary's site) and ZD_INIT2_P (under
   want_def_site). PROVISIONAL until ZContractsP proves the two. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZdStmtDP ZdStmt2DP LibRepNoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require note_siteG_r2_proof report_siteGP_r2_proof acct_post_r2_proof
  keep_siteO_stmt_r2 keep_siteO_stmt_r2_proof keep_siteO_stmt_r2H_proof KILL_DEF_r2 KILL_INF_r2 KILL_DEF_r2H_proof KILL_INF_r2H_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A07 P_A07_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP SitesP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation LIBP := (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp).

(** the ten instance laws (InstP) and FREE, for the premises of LibRepP's lrH_* lifts and of the kill laws *)
Local Ltac laws := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_cells
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_begin
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_t
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].

Section ARM07.
  Context {rc : runConstT}.
  Hypothesis ZD2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.zd_lib2DP
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
  Hypothesis ZD_INIT2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.deflateInit2_stmtP
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.

  (** ROUTE K: the keep site at librepP from the generic keep proof at every fixed header map *)
  Lemma keepP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_siteO_stmt_r2.keep_siteO_stmt_r2_stmt LIBP hpP.
  Proof.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_siteO_stmt_r2H_proof.keep_siteO_stmt_r2_of_H. intros HA.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2H_proof.KILL_DEF_r2H_proof rc) as KD.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2H_proof.KILL_INF_r2H_proof rc) as KI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2.KILL_DEF_r2_stmt in KD.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2.KILL_INF_r2_stmt in KI.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_siteO_stmt_r2_proof.keep_siteO_stmt_r2_proof.
    (* keep_siteO_stmt_r2_proof's Section order: LR_FRAME VM CLEAR FILE KINDS ZSTRM HP_SOME HP_NONE AM_KILL_DEF AM_KILL_INF ARENA BYTES MALLOC *)
    - eapply lrH_frame; laws.
    - eapply lrH_vm; laws.
    - eapply lrH_clear; laws.
    - eapply lrH_file; laws.
    - eapply lrH_kinds; laws.
    - eapply lrH_zstrm; laws.
    - exact L13.
    - exact L12.
    - eapply KD; laws.
    - eapply KI; laws.
    - eapply lrH_arena; laws.
    - eapply lrH_bytes; laws.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec.
  Qed.

  Theorem ARM07_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf LIBP hpP 7%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A07_proof.P_A07_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A07.P_A07_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of P_A07_proof's Section hypotheses (13 goals) *)
    - exact L1.
    - exact L3.
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.LibRepNoWin13.lr_ser_nowin13_Pc _ _ _).
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof.
    - cbv delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.z_stepD_allP
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.z_stepD_all] beta iota.
      reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_df; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_df; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.SitesP.sP_wdsite; assumption.
    - exact keepP.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.SitesP.sP_dgd; assumption.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2.
  Qed.
End ARM07.
(* Print Assumptions: in       's check file Chk_ArmI_P_L4 (     the sentence walks the row's closure). *)
