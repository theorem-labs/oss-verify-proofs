(*                     (claim                ;       's assignment        and form       ): the leaf ARM13_I of
   D17b/DU/Tr2/Pf/U_C_inst.v at the CONCRETE UBSan instance (ArmI/InstU), for every zser_def / zser_inf, from the published row
   proof D17b/DU/Tr2/Seg/U_A13_proof.v (                  , U_A13_proof). The two entry-point CONTRACTS its closure reaches are
   Section hypotheses, stated as the DU sites state them at the instance, named like ZContractsU's lemmas (ZD2_U is its name;
   ZContractsU r3 has no lemma for the init2 field, so ZD_INIT2_U follows ZContractsP's ZD_INIT2_P):
     ZD_INIT2_U : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def      (deflateInit2_siteF_r2, via want_def_tail_stmtO_r2)
     ZD2_U      : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep   (deflateReset_siteO_r2)
   Everything else is closed: LR_* by InstU.instU_lib_laws; TW: DU/Pf/F_vfprintf.towrite_proof; Z13: unfold to the two op heads,
   reflexivity; BK13 / BKK13: Sites/Ops/Op13_r2_keep at Z13 (arm 13 is not BudConc.bud_nd); the DU sites by their       proofs,
   their law premises by InstU's ten laws, ZdLawsU (cur / cur_frame), ZContractsU.SREP_DEF_ZS (a closed law of that file, outside
   its Section), LibRepNoWin13.srep_def_rdi_U, MALLOC = DU/RF_malloc_spec, FREE = DU/RF_free_spec; the kill x forms by DU
   Tr2/Sp/ZdKillP.kill_def_P_ok / ZiKillP.kill_inf_P_ok. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZdStmtDU ZdStmt2DU ZdKillP ZiKillP LibRepNoWin13 ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2_proof want_def_tail_stmtO_r2_proof
  deflateInit2_siteF_r2_proof deflateReset_siteO_r2_proof hset_siteA_r2_proof minvc_reframe_r2_proof minvc_reframe_h_r2_proof
  note_siteG_r2_proof acct_post_r2_proof LibRepDef_r2_proof LibRepCurDef_r2_proof LibRepCurDef_align_r2_proof
  new_stream_siteA_r2_proof PendRep_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op13_r2 Op13_r2_keep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A13 U_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the closed law premises of the sites (exacts of closed       theorems; the instance's lib_laws fields and the contract
    hypotheses by assumption) *)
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
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_cur_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.srep_def_cur_frame_ok
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SDC
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SDCF
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LibRepNoWin13.srep_def_rdi_U
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.rmalloc_spec
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.rfree_spec_proof
  | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
  | assumption ].

Section ARM13U.
  Context {rc : runConstT}.
  (** the open entry-point contracts (             ) *)
  Hypothesis ZD_INIT2_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.deflateInit2_stmtU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
  Hypothesis ZD2_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.zd_lib2DU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.

  Theorem ARM13_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 13%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    (* the op (      's recipe step 4: unfold to the two op heads, then reflexivity) *)
    assert (Z13 : z_stepD_allP 13%N = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2P).
    { cbv delta [z_stepD_allP z_stepD_all] beta iota.
      cbv delta [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.ZArmsGen.op_def_reset_r2
                 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2.op_def_reset_r2P] beta.
      reflexivity. }
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A13_proof.U_A13_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A13.U_A13_stmt in H.
    eapply H; clear H.
    (*      one closer per goal, in the order of U_A13_proof's Section hypotheses (19 goals, tv v1 listing) *)
    all: [> exact L1
    | exact L3
    | exact L13
    | exact L11
    | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof
    | (* want_def_site (DU): LR_* / MALLOC / TW by the pool; then want_def_tail, new_stream_siteA *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_site_stmtO_r2_proof.want_def_site_stmtO_r2_proof;
        try lawsU;
        [ eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.want_def_tail_stmtO_r2_proof.want_def_tail_stmtO_r2_proof;
            try lawsU;
            [ eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteF_r2_proof.deflateInit2_siteF_r2_proof;
                try lawsU;   (* the pool's assumption takes ZD_INIT2_U *)
                [ eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdKillP.kill_def_P_ok; lawsU
                | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiKillP.kill_inf_P_ok; lawsU ]
            | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
            | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof _ _ L1 L12 L13) ]
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof ]
    | (* laws and ZD2_U (the pool's assumption) *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof; lawsU
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.hset_siteA_r2_proof.hset_siteA_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_r2_proof.minvc_reframe_r2
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_h_r2_proof.minvc_reframe_h_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
    | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef_r2_proof.LR_DEF_HN_CLEAR_ok; lawsU
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; lawsU
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cnt_r2_ok; lawsU
    | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_align_r2_proof.LibRepCur_def_align_r2_ok; lawsU
    | exact Z13
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2_keep.bud_keep_13_r2 _ _ _ _ _ Z13)
    | exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops.Op13_r2_keep.blk_keep_13_r2 _ _ _ _ _ Z13) ].
  Qed.
End ARM13U.

(* Print Assumptions: in the unpublished check file Chk_ARM11_13 (     the sentence walks the row's closure). *)
