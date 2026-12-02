(*                      (       team              ; claim                ;       's leaf form): the leaf ARM22_I of
   D17b/DP/Tr2/Pf/P_C_inst.v at the CONCRETE instance (ArmI/InstP), for every zser_def / zser_inf:
     arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp) hpP 22
   from the row proof D17b/DP/Tr2/Pf/P_A22_proof.v (        , in      ), every row premise closed by exact / apply of a
   published proof: LR_FRAME / LR_VM / LR_ZSTRM / bytes / kinds / hp laws: InstP.instP_lib_laws; the representation laws of the
   site proofs: InstP; the stream laws SREP_INF_CUR / SREP_INF_CUR_FRAME / SREP_INF_TIN_P / SREP_INF_MSG_P: ZContractsP's
   closed lemmas (outside its Section); FREE / MALLOC: DP/RF_free_spec / RF_malloc_spec; TW: DP/Pf/F_vfprintf;
   Z22: Sites/Ops/Op_bridge_r2.Z22_inst_r2 (the row names the Sites/Ops copy Op22_r2.op_inf_sync_r2); BK22 / BKK22: *_keep_nd.
   FUNEXT-FREE: the creating sites (inflateInit2_siteF / inflateInit2_siteO / inflateInit__siteO) are my ArmI twins
   (the _proofT files:      's texts with pend_laws_librepPend from ArmI/A_hputLPT, whose kills transport the grants by           's
   ArmI/ZKillPendT): Print Assumptions is the 13 kernel primitives (     's ZKillPend proves its transport by funext).
   CLOSED in this leaf (round 2, over       l0bm): ZI_INIT2_P, from ZContractsP (r4,          ,               ) at MALLOC / FREE (the      
   RF_malloc_spec / RF_free_spec), each asserted at the top of the proof.
   PROVISIONAL: ZI_SYNC_P stays a Section hypothesis worded as ZContractsP r4's lemma: r4 proves it, but its proof carries
   functional_extensionality_dep (     's ZiSync14P, as ZContractsP's header records), and this leaf's check is
   13 kernel primitives. It closes by instantiation: ARM22_P (ZContractsP.ZI_SYNC_P ..) ZSD ZSI. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZiStmtDP ZiStmt2DP ZdKillP ZiKillP ZContractsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op_bridge_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_inf_site_stmtO_r2_proof want_inf_tail_stmtO_r2_proof zalloc_siteA_r2_proof zinl_close2O_r2_proof note_siteG_r2_proof PendRep_r2_proof stage_siteP_stmt_r2_proof inflateSync_site_r2_proof LibRepCur_r2_proof LibRepMsg_r2_proof note_msg_siteO_r2_proof acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A22.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A22_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP inflateInit2_siteF_r2_proofT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the ten instance laws (InstP) and FREE, for the premises of the site proofs and of the kill laws *)
Local Ltac lawsP := first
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
(** the kill laws in the x form the site proofs take (kill_stmtPx):          's Tr2/Sp/ZdKillP / ZiKillP *)
Local Ltac killDP := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsP.
Local Ltac killIP := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsP.
(** want_inf_site at the instance (its premises in order: four laws, MALLOC, TW, want_inf_tail, zalloc_siteA, zinl_close2O,
    trep_arena; want_inf_tail's: LR_FRAME, LR_VM, TW, inflateInit2_siteF (its contract z2), note_siteG, hput_siteL) *)
Local Ltac wiP z2 lf lv hn hs :=
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_site_stmtO_r2_proof.want_inf_site_stmtO_r2_proof;
  [ lawsP | lawsP | lawsP | lawsP
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
  | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_inf_tail_stmtO_r2_proof.want_inf_tail_stmtO_r2_proof;
      [ exact lf | exact lv
      | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.inflateInit2_siteF_r2_proofT.inflateInit2_siteF_r2_proof;
          [ lawsP .. | exact z2 | killDP | killIP ]
      | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof;
          [ exact lf | exact hn | exact hs ] ]
  | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
  | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof
  | lawsP ].

(** MALLOC / FREE for the ZContractsP lemmas (their accepted premises,    ) *)
Local Ltac zcP := first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].

Section ARM22.
  Context {rc : runConstT}.
  (** PROVISIONAL: ZContractsP r4 proves ZI_SYNC_P, but with functional_extensionality_dep (its header); worded as its lemma *)
  Hypothesis ZI_SYNC_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateSync_stmtP rc
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf.

  Theorem ARM22_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 22%N.
  Proof.
    intros zser_def zser_inf.
    assert (ZI_INIT2_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.inflateInit2_stmtP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.ZI_INIT2_P; zcP).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.P_A22_proof.P_A22_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A22.P_A22_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of P_A22_proof's Section hypotheses (20 goals) *)
    - exact L1.
    - exact L3.
    - exact L15.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof.
    - wiP ZI_INIT2_P L1 L3 L12 L13.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof;
        [ exact L1 | exact L3 | exact L10 | exact L11 | exact L12 ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflateSync_site_r2_proof.inflateSync_site_r2_proof;
        [ lawsP ..
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_CUR
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_TIN_P
        | exact ZI_SYNC_P ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCur_r2_proof.LibRepCur_inf_cells_r2_ok;
        exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_CUR.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepCur_r2_proof.LibRepCur_inf_frame_r2_ok;
        [ lawsP ..
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_CUR
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_CUR_FRAME ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok;
        exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.SREP_INF_MSG_P.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.og_t26c0_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_rc2_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.og_t3788c_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op_bridge_r2.Z22_inst_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity.
  Qed.
End ARM22.
