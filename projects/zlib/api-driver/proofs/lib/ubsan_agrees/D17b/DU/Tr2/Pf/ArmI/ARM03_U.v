(*                     (       block, the form of       ): the leaf ARM03_I of D17b/DU/Tr2/Pf/U_C_inst.v at the CONCRETE
   UBSan instance (ArmI/InstU), for every zser_def / zser_inf, from the published row proof D17b/DU/Tr2/Seg/U_A03_proof.v
   (U_A03_proof). The one entry-point CONTRACT its closure reaches is a Section hypothesis, stated as the DU site states it
   (ZContractsU r3 has no lemma for the init2 field, so the name follows ZContractsP's ZD_INIT2_P):
     ZD_INIT2_U : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def      (deflateInit2_siteO_r2)
   Everything else is closed: LR_* by InstU.instU_lib_laws; TW: DU/Pf/F_vfprintf.towrite_proof; MALLOC: DU/RF_malloc_spec;
   Z3: unfold z_stepD_allP, reflexivity; BK3 / BKK3: BudConc.bud_keep_df / BlkConc.blk_keep_df; the DU sites by their      
   proofs (dsl_flag_spec / zalloc_siteA / zinl_close2O / deflateInit2_siteO / note_siteG / note_msg_siteO (of note_siteG,
   report_siteGP, strlen_spec) / PendRep.hput_siteL / acct_post t2930 / t2934), their law premises by InstU's ten laws,
   FREE = DU/RF_free_spec; the kill x forms by DU Tr2/Sp/ZdKillP.kill_def_P_ok / ZiKillP.kill_inf_P_ok. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZdStmtDU ZdKillP ZiKillP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2_proof zalloc_siteA_r2_proof
  zinl_close2O_r2_proof deflateInit2_siteO_r2_proof note_siteG_r2_proof note_msg_siteO_r2_proof report_siteGP_r2_proof
  strlen_spec_r2_proof PendRep_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A03 U_A03_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the closed law premises of the sites (exacts of closed       theorems; the instance's lib_laws fields and the contract
    hypothesis by assumption) *)
Local Ltac lawsU := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
  | assumption ].

Section ARM03U.
  Context {rc : runConstT}.
  (** the open entry-point contract (             ) *)
  Hypothesis ZD_INIT2_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.deflateInit2_stmtU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.

  Theorem ARM03_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 3%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A03_proof.U_A03_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A03.U_A03_stmt in H.
    eapply H; clear H.
    (*      one closer per goal, in the order of U_A03_proof's Section hypotheses (18 goals, tv v10 listing) *)
    all: [> cbv delta [z_stepD_allP z_stepD_all] beta iota; reflexivity
    | exact L1
    | exact L3
    | exact L5
    | assumption
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2_proof.dsl_flag_spec_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof
    | (* deflateInit2_siteO: laws and ZD_INIT2_U (assumption) by the pool; then the two kills *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteO_r2_proof.deflateInit2_siteO_r2_proof;
        try lawsU;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsU
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsU ]
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_of;
        [ apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.strlen_spec_r2_proof.strlen_spec_r2 ]
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof _ _ L1 L12 L13)
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_t2930_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_t2934_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_df; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_df; reflexivity ].
  Qed.
End ARM03U.

(* Print Assumptions: in an unpublished check file (     the sentence walks the row's closure). *)
