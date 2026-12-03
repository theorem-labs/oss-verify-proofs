(*                     (       block, the form of       ): the leaf ARM03_I of D17b/DP/Tr2/Pf/P_C_inst.v at the CONCRETE
   instance (ArmI/InstP), for every zser_def / zser_inf, from the published row proof D17b/DP/Tr2/Pf/P_A03_proof.v (        ,
   P_A03_proof). The one entry-point CONTRACT its closure reaches is a Section hypothesis, stated as the site states it at the
   instance and named after ZContractsP's lemma (             ):
     ZD_INIT2_P : ZdStmtDP.deflateInit2_stmtP ZdRepP.srep_def      (deflateInit2_siteO_r2)
   Everything else is closed: LR_* by InstP.instP_lib_laws; TW: DP/Pf/F_vfprintf.towrite_proof; MALLOC: RF_malloc_spec;
   Z3: unfold z_stepD_allP, reflexivity; BK3 / BKK3: BudConc.bud_keep_df / BlkConc.blk_keep_df; the sites by their      
   proofs (zinl_mallocO / zinl_grantO / zinl_close2O / deflateInit2_siteO / note_siteG / note_msg_siteO / PendRep.hput_siteL /
   acct_tailK cnt_ok / cnt_skip / cnt_liberr / acct_from_tailK), their law premises by InstP's ten laws, FREE = RF_free_spec;
   the kill x forms by ZdKillP.kill_def_P_ok / ZiKillP.kill_inf_P_ok. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZdStmtDP ZdKillP ZiKillP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zinl_mallocO_r2_proof zinl_grantO_r2_proof
  zinl_close2O_r2_proof deflateInit2_siteO_r2_proof note_siteG_r2_proof note_msg_siteO_r2_proof PendRep_r2_proof
  acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A03.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A03_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the closed law premises of the sites (exacts of closed       theorems; the instance's lib_laws fields and the contract
    hypothesis by assumption) *)
Local Ltac lawsP := first
  [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
  | assumption ].

Section ARM03.
  Context {rc : runConstT}.
  (** the open entry-point contract (ZContractsP's name;              ) *)
  Hypothesis ZD_INIT2_P :
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.deflateInit2_stmtP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.

  Theorem ARM03_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 3%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.P_A03_proof.P_A03_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A03.P_A03_stmt in H.
    eapply H; clear H.
    (*      one closer per goal, in the order of P_A03_proof's Section hypotheses (20 goals, tv v10 listing) *)
    all: [> cbv delta [z_stepD_allP z_stepD_all] beta iota; reflexivity
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
    | exact L1
    | exact L3
    | exact L5
    | assumption
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_mallocO_r2_proof.zinl_mallocO_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_grantO_r2_proof.zinl_grantO_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof
    | (* deflateInit2_siteO: laws and ZD_INIT2_P (assumption) by the pool; then the two kills *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteO_r2_proof.deflateInit2_siteO_r2_proof;
        try lawsP;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsP
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsP ]
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_proof
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof _ _ L1 L12 L13)
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.cnt_ok_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.cnt_skip_r2
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.cnt_liberr_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_df; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_df; reflexivity ].
  Qed.
End ARM03.

(* Print Assumptions: in an unpublished check file (     the sentence walks the row's closure). *)
