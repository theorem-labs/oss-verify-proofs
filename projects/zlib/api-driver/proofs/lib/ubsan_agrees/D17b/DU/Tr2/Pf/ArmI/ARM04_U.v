(*                     (claim                     ;              ; the form of       ): the leaf ARM04_I of
   D17b/DU/Tr2/Pf/U_C_inst.v at the CONCRETE UBSan instance (ArmI/InstU), for every zser_def / zser_inf, from the published row
   proof D17b/DU/Tr2/Seg/U_A04_proof.v (U_A04_proof). The three entry-point CONTRACTS its closure reaches are Section
   hypotheses, stated as the DU sites state them (ZD_U / ZD2_U are ZContractsU's names; ZD_INIT2_U follows ZContractsP):
     ZD_INIT2_U : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def      (deflateInit2_siteF_r2, via want_def_tail_stmtO_r2)
     ZD_U       : ZdStmtDU.zd_libDU ZdRepU.srep_def ZtRepU.trep    (deflatePending_siteO_r2)
     ZD2_U      : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep   (deflateParams_siteO_r2)
   Everything else is closed: the lib_laws fields of InstU; TW: DU/Pf/F_vfprintf.towrite_proof; Z4: unfold z_stepD_allP,
   reflexivity; BK4 / BKK4 at PSd: BudConc.bud_keep_params / BlkConc.blk_keep_params; the DU sites by their       proofs
   (want_def_site / want_def_tail / deflateInit2_siteF / new_stream_siteA / hset_siteA / deflateParams / deflatePending /
   note_siteG / report_siteGP / note_msg_siteO (of note_siteG, report_siteGP, strlen_spec) / minvc_reframe / minvc_reframe_h /
   acct_post / LibRepCurDef cells / frame / rdi / align / LibRepDef2 / LibRepDef / LibRepBud LR_PSD / PendRep.hput_siteL),
   their law premises by InstU's ten laws, ZdLawsU (cur / cur_frame), ZContractsU.SREP_DEF_ZS (a closed law outside its
   Section), LibRepNoWin13.srep_def_rdi_U, ZdRdiProjU.byx_U (over the r2 Tr2/Sp/ZtRepU.trep), r4zU below, MALLOC =
   DU/RF_malloc_spec, FREE = DU/RF_free_spec; the kill x forms by DU Tr2/Sp/ZdKillP.kill_def_P_ok / ZiKillP.kill_inf_P_ok. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdLawsU ZdRdiProjU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU ZtRepU ZdStmtDU ZdStmt2DU ZdKillP ZiKillP LibRepNoWin13 ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2_proof want_def_tail_stmtO_r2_proof
  deflateInit2_siteF_r2_proof new_stream_siteA_r2_proof hset_siteA_r2_proof deflateParams_siteO_r2_proof
  deflatePending_siteO_r2_proof note_siteG_r2_proof report_siteGP_r2_proof note_msg_siteO_r2_proof strlen_spec_r2_proof
  minvc_reframe_r2_proof minvc_reframe_h_r2_proof acct_post_r2_proof LibRepCurDef_r2_proof LibRepCurDef_align_r2_proof
  LibRepDef_r2_proof LibRepDef2_r2_proof LibRepBud_r2_proof PendRep_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A04 U_A04_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require InstU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** SREP_DEF_R4Z_P at the DU instance, local to this leaf (                  ZdBudLiftP.srep_def_r4z_P, restated over
    ZdRepU.srep_def exactly as          's SitesU.srep_def_r4z_U 4a7d2dda l.82-96, which is not placed) *)
Local Lemma r4zU : forall m L HA pv z ds, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def m L HA pv z ds ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiStmtU.rdi_r4 ds /\ 0 <= zs_total_in z < 2^64 /\ 0 <= zs_total_out z < 2^64
  /\ -2^31 <= zs_data_type z < 2^31.
Proof.
  intros m L HA pv z ds SD.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU.SREP_DEF_ZS m L HA pv z ds SD) as [S ZS].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZRepU.zsrep, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & _ & DT & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def_hz in SD.
  destruct SD as (ds' & _ & _ & R4 & LEG & SYM & _).
  split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiStmtU.rdi_r4;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_ranges4, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_legal,
                 OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.dsk_sym in *; tauto|].
  split; [exact TI|]. split; [exact TO|]. exact DT.
Qed.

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

Section ARM04U.
  Context {rc : runConstT}.
  (** the open entry-point contracts (             ) *)
  Hypothesis ZD_INIT2_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.deflateInit2_stmtU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def.
  Hypothesis ZD_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.zd_libDU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.
  Hypothesis ZD2_U :
    @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.zd_lib2DU rc OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep.

  Theorem ARM04_U : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.srep_def OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.trep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.tfp) hpP 4%N.
  Proof.
    intros zser_def zser_inf.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.InstU.instU_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A04_proof.U_A04_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A04.U_A04_stmt in H.
    eapply H; clear H.
    (*      one bullet per goal, in the order of U_A04_proof's Section hypotheses (27 goals, tv v15 listing) *)
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - assumption.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf.F_vfprintf.towrite_proof.
    - cbv delta [z_stepD_allP z_stepD_all] beta iota; reflexivity.
    - (* want_def_site (DU): LR_* / MALLOC / TW by the pool; then want_def_tail, new_stream_siteA *)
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
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.new_stream_siteA_r2_proof.new_stream_siteA_r2_proof ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.hset_siteA_r2_proof.hset_siteA_r2_proof.
    - (* DU deflateParams: six laws and ZD2_U (the pool's assumption) *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateParams_siteO_r2_proof.deflateParams_siteO_r2_proof; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflatePending_siteO_r2_proof.deflatePending_siteO_r2_proof; lawsU.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_msg_siteO_r2_proof.note_msg_siteO_r2_of;
        [ apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof
        | apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.strlen_spec_r2_proof.strlen_spec_r2 ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_r2_proof.minvc_reframe_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.minvc_reframe_h_r2_proof.minvc_reframe_h_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.acct_post_r2_proof.acct_post_generic_r2.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_cells_r2_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_frame_r2_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_r2_proof.LibRepCur_def_rdi_r2_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepCurDef_align_r2_proof.LibRepCur_def_align_r2_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef2_r2_proof.LR_DEF_HN_SET_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef2_r2_proof.LR_DEF_MSG_ok; lawsU.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepDef_r2_proof.LR_WORDS_APART_ok; lawsU.
    - (* LR_PSD: POSITIONAL, its Section order SREP_DEF_R4Z_P SREP_DEF_RDI_P BYX *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepBud_r2_proof.LR_PSD_r2_proof;
        [ exact r4zU
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LibRepNoWin13.srep_def_rdi_U
        | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiProjU.byx_U ].
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_params _ _).
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_params _ _).
  Qed.
End ARM04U.

(* Print Assumptions: in an unpublished check file (     the sentence walks the row's closure). *)
