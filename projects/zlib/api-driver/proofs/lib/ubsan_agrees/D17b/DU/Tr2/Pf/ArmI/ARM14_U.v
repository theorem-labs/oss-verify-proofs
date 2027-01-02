(*                      (       team              ; claim                ;       's leaf form): the leaf ARM14_I of
   D17b/DU/Tr2/Pf/U_C_inst.v at the CONCRETE UBSan instance (ArmI/InstU), for every zser_def / zser_inf:
     arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp) hpP 14
   from the row proof D17b/DU/Tr2/Seg/U_A14_proof.v (        , in      ), every row premise closed by exact / apply of a
   published proof: LR_FRAME / LR_VM / LR_ARENA / LR_FA_READY / hp laws: InstU.instU_lib_laws; the representation laws of
   the site proofs: InstU; the kill laws in the x form: DU Tr2/Sp/ZdKillP / ZiKillP; FREE / MALLOC: DU/RF_free_spec /
   RF_malloc_spec; TW: DU/Pf/F_vfprintf; Z14: reflexivity; BK14 / BKK14: *_keep_nd; the sites: their DU       proofs.
   FUNEXT-FREE: the creating sites (inflateInit2_siteF / inflateInit2_siteO / inflateInit__siteO) are my ArmI twins
   (the _proofT files:      's texts with pend_laws_librepPend from ArmI/A_hputLPT, whose kills transport the grants by           's
   ArmI/ZKillPendT): Print Assumptions is the 13 kernel primitives (     's ZKillPend proves its transport by funext).
   CLOSED in this leaf (round 2, over       l0bm): ZI_INIT2_U (zi_libDU.zi_init2 of ZI_U), from ZContractsU (r6,          ,               ) at MALLOC / FREE (the      
   RF_malloc_spec / RF_free_spec), each asserted at the top of the proof.
   PROVISIONAL: ZI_INIT__U stay Section hypotheses worded as zi_lib2DU's fields: ZContractsU r6 still holds
   zi_lib2DU open (zi_lib2DU_of_h). It closes by instantiation: ARM14_U (ZiStmt2DU.zi2_init_ (ZContractsU.ZI2_U ..)) ZSD ZSI. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2_proof new_stream_siteA_r2_proof note_siteG_r2_proof note_msg_siteO_r2_proof PendRep_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A14 U_A14_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU inflateInit2_siteO_r2_proofT inflateInit__siteO_r2_proofT.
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

(** MALLOC / FREE for the ZContractsU lemmas (their accepted premises,    ) *)
Local Ltac zcU := first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof ].

Section ARM14U.
  Context {rc : runConstT}.
  (** PROVISIONAL: zi_lib2DU field(s) ZI_INIT__U (zi2_init_), still open in ZContractsU r6 (zi_lib2DU_of_h); worded as the record's fields *)
  Hypothesis ZI_INIT__U : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.inflateInit__stmtU rc
                            OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf.

  Theorem ARM14_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 14%N.
  Proof.
    intros zser_def zser_inf.
    assert (ZI_INIT2_U : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.inflateInit2_stmtU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.zi_init2; eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.ZI_U; zcU).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A14_proof.U_A14_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A14.U_A14_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of U_A14_proof's Section hypotheses (17 goals) *)
    - exact L1.
    - exact L3.
    - exact L5.
    - exact L9.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.
    - reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2_proof.dsl_flag_spec_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.inflateInit2_siteO_r2_proofT.inflateInit2_siteO_r2_proof;
        [ lawsU .. | exact ZI_INIT2_U | killDU | killIU ].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.inflateInit__siteO_r2_proofT.inflateInit__siteO_r2_proof;
        [ lawsU .. | exact ZI_INIT__U | killDU | killIU ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_proof.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof;
        [ exact L1 | exact L12 | exact L13 ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2.
  Qed.
End ARM14U.
