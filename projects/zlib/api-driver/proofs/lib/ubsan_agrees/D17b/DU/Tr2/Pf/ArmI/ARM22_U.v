(*                      (       team              ; claim                ;       's leaf form): the leaf ARM22_I of
   D17b/DU/Tr2/Pf/U_C_inst.v at the CONCRETE UBSan instance (ArmI/InstU), for every zser_def / zser_inf:
     arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp) hpP 22
   from the row proof D17b/DU/Tr2/Pf/U_A22_proof.v (        , in      ), every row premise closed by exact / apply of a
   published proof: LR_FRAME / LR_VM / LR_ZSTRM / bytes / kinds / hp laws (and the want_inf site's laws): InstU.instU_lib_laws;
   the representation laws of the site proofs: InstU; the stream laws SREP_INF_CUR / SREP_INF_CUR_FRAME / SREP_INF_TIN /
   SREP_INF_MSG_P: ZContractsU's closed lemmas (outside its Section); the kill laws (x form): DU Tr2/Sp/ZdKillP / ZiKillP;
   FREE / MALLOC: DU/RF_free_spec / RF_malloc_spec; TW: DU/Pf/F_vfprintf; Z22: reflexivity (ZArmsGen's op);
   BK22 / BKK22: *_keep_nd.
   FUNEXT-FREE: the creating sites (inflateInit2_siteF / inflateInit2_siteO / inflateInit__siteO) are my ArmI twins
   (the _proofT files:      's texts with pend_laws_librepPend from ArmI/A_hputLPT, whose kills transport the grants by           's
   ArmI/ZKillPendT): Print Assumptions is the 13 kernel primitives (     's ZKillPend proves its transport by funext).
   CLOSED in this leaf (round 2, over       l0bm): ZI_INIT2_U (zi_libDU.zi_init2 of ZI_U), from ZContractsU (r6,          ,               ) at MALLOC / FREE (the      
   RF_malloc_spec / RF_free_spec), each asserted at the top of the proof.
   PROVISIONAL: ZI_SYNC_U stay Section hypotheses worded as zi_lib2DU's fields: ZContractsU r6 still holds
   zi_lib2DU open (zi_lib2DU_of_h). It closes by instantiation: ARM22_U (ZiStmt2DU.zi2_sync (ZContractsU.ZI2_U ..)) ZSD ZSI. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_free_spec RF_malloc_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZiStmtDU ZiStmt2DU ZdKillP ZiKillP ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_inf_site_stmtO_r2_proof want_inf_tail_stmtO_r2_proof new_stream_siteA_r2_proof note_siteG_r2_proof PendRep_r2_proof stage_siteP_stmt_r2_proof inflateSync_site_r2_proof note_msg_siteO_r2_proof acct_post_r2_proof LibRepCur_r2_proof LibRepMsg_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A22.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_A22_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU inflateInit2_siteF_r2_proofT.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the ten UBSan instance laws (InstU) and FREE, for the premises of the site proofs and of the kill laws *)
Local Ltac lawsU := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_cells
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_begin
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_t
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].
(** the kill laws in the x form the site proofs take (kill_stmtPx):          's DU Tr2/Sp/ZdKillP / ZiKillP *)
Local Ltac killDU := eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsU.
Local Ltac killIU := eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsU.
(** the DU want_inf_site at the instance (its premises in order: LR_FRAME, LR_VM, LR_ARENA, LR_KINDS, LR_FA_READY, LR_HP_NZ,
    MALLOC, TW, want_inf_tail, new_stream_siteA; want_inf_tail's: LR_FRAME, LR_VM, TW, inflateInit2_siteF (its contract z2),
    note_siteG, hput_siteL) *)
Local Ltac wiU z2 lf lv la lk lr lz hn hs :=
  eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_site_stmtO_r2_proof.want_inf_site_stmtO_r2_proof;
  [ exact lf | exact lv | exact la | exact lk | exact lr | exact lz
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
  | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_inf_tail_stmtO_r2_proof.want_inf_tail_stmtO_r2_proof;
      [ exact lf | exact lv
      | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.inflateInit2_siteF_r2_proofT.inflateInit2_siteF_r2_proof;
          [ lawsU .. | exact z2 | killDU | killIU ]
      | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof;
          [ exact lf | exact hn | exact hs ] ]
  | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof ].

(** MALLOC / FREE for the ZContractsU lemmas (their accepted premises,    ) *)
Local Ltac zcU := first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].

Section ARM22U.
  Context {rc : runConstT}.
  (** PROVISIONAL: zi_lib2DU field(s) ZI_SYNC_U (zi2_sync), still open in ZContractsU r6 (zi_lib2DU_of_h); worded as the record's fields *)
  Hypothesis ZI_SYNC_U : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.inflateSync_stmtU rc
                           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.

  Theorem ARM22_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 22%N.
  Proof.
    intros zser_def zser_inf.
    assert (ZI_INIT2_U : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.inflateInit2_stmtU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.zi_init2; eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.ZI_U; zcU).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.U_A22_proof.U_A22_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A22.U_A22_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A22_proof's Section hypotheses (16 goals) *)
    - exact L1.
    - exact L3.
    - exact L15.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.
    - wiU ZI_INIT2_U L1 L3 L5 L11 L9 L14 L12 L13.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof;
        [ exact L1 | exact L3 | exact L10 | exact L11 | exact L12 ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateSync_site_r2_proof.inflateSync_site_r2_proof;
        [ lawsU ..
        | exact ZI_SYNC_U
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_TIN ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCur_r2_proof.LibRepCur_inf_cells_r2_ok;
        exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCur_r2_proof.LibRepCur_inf_frame_r2_ok;
        [ lawsU ..
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_CUR_FRAME ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepMsg_r2_proof.LR_INF_MSG_ok;
        exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_INF_MSG_P.
    - reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity.
  Qed.
End ARM22U.
