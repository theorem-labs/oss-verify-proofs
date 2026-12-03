(*                     (       block, the form of       ): the leaf ARM09_I of D17b/DP/Tr2/Pf/P_C_inst.v at the CONCRETE
   instance (ArmI/InstP), for every zser_def / zser_inf, from the published row proof D17b/DP/Tr2/Pf/P_A09_proof.v (        ,
   P_A09_proof). The three entry-point CONTRACTS its closure reaches are Section hypotheses, stated as the sites state them at
   the instance and named after ZContractsP's lemmas (             ):
     ZD_INIT2_P : ZdStmtDP.deflateInit2_stmtP ZdRepP.srep_def      (deflateInit2_siteF_r2, via want_def_tail_stmtO_r2)
     ZD_P       : ZdStmtDP.zd_libDP ZdRepP.srep_def ZtRepP.trep    (deflatePending_siteO_r2)
     ZD2_P      : ZdStmt2DP.zd_lib2DP ZdRepP.srep_def ZtRepP.trep   (deflatePrime_siteO_r2, deflateReset_siteO_r2)
   Everything else is closed: LR_FRAME / LR_VM / LR_KINDS / LR_HP_SOME: InstP.instP_lib_laws; TW: DP/Pf/F_vfprintf.towrite_proof;
   Z9: unfold z_stepD_allP, reflexivity; BK9 / BKK9: BudConc.bud_keep_df / BlkConc.blk_keep_df; the sites by their       proofs
   (want_def_site / want_def_tail / deflateInit2_siteF / note_siteG / acct_tailK / deflatePrime (+ blk_prime14_r2) /
   deflatePending / deflateReset / LibRepDef / zalloc_siteA / zinl_close2O / PendRep.hput_siteL), their law premises by InstP's
   ten laws and lib_laws, MALLOC = RF_malloc_spec, FREE = RF_free_spec; the kill x forms by ZdKillP.kill_def_P_ok /
   ZiKillP.kill_inf_P_ok. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZdStmtDP ZdStmt2DP ZdKillP ZiKillP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_def_site_stmtO_r2_proof want_def_tail_stmtO_r2_proof
  deflateInit2_siteF_r2_proof note_siteG_r2_proof acct_tailK_r2_proof deflatePrime_siteO_r2_proof blk_prime14_r2_proof
  deflatePending_siteO_r2_proof deflateReset_siteO_r2_proof LibRepDef_r2_proof zalloc_siteA_r2_proof zinl_close2O_r2_proof
  PendRep_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A09.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A09_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the closed law premises of the sites (exacts of closed       theorems; the instance's lib_laws fields and the contract
    hypotheses by assumption) *)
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
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_prime14_r2_proof.blk_prime14_r2_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
  | assumption ].

Section ARM09.
  Context {rc : runConstT}.
  (** the open entry-point contracts (ZContractsP's names;              ) *)
  Hypothesis ZD_INIT2_P :
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.deflateInit2_stmtP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.
  Hypothesis ZD_P :
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.zd_libDP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
  Hypothesis ZD2_P :
    @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.zd_lib2DP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.

  Theorem ARM09_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 9%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.P_A09_proof.P_A09_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A09.P_A09_stmt in H.
    eapply H; clear H.
    (*      one closer per goal, in the order of P_A09_proof's Section hypotheses (18 goals, tv v10 listing) *)
    all: [> exact L1
    | exact L3
    | exact L11
    | exact L13
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof
    | cbv delta [z_stepD_allP z_stepD_all] beta iota; reflexivity
    | (* want_def_site: laws, MALLOC, TW by the pool; then want_def_tail, zalloc_siteA, zinl_close2O *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_site_stmtO_r2_proof.want_def_site_stmtO_r2_proof;
        try lawsP;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_tail_stmtO_r2_proof.want_def_tail_stmtO_r2_proof;
            try lawsP;
            [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteF_r2_proof.deflateInit2_siteF_r2_proof;
                try lawsP;   (* the pool's assumption takes ZD_INIT2_P *)
                [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsP
                | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsP ]
            | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof _ _ L1 L12 L13) ]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof ]
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2
    | (* laws, ZD2_P (assumption) and blk_prime14_r2 by the pool *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflatePrime_siteO_r2_proof.deflatePrime_siteO_r2_proof; lawsP
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflatePending_siteO_r2_proof.deflatePending_siteO_r2_proof; lawsP
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof; lawsP
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.LR_DEF_UNUSED_ok; lawsP
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok; lawsP
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; lawsP
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_df; reflexivity
    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_df; reflexivity ].
  Qed.
End ARM09.

(* Print Assumptions: in an unpublished check file (     the sentence walks the row's closure). *)
