(*                      (       team              ; claim                ;       's leaf form): the leaf ARM17_I of
   D17b/DP/Tr2/Pf/P_C_inst.v at the CONCRETE instance (ArmI/InstP), for every zser_def / zser_inf:
     arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf (librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp) hpP 17
   from the row proof D17b/DP/Tr2/Seg/P_A17_proof.v (        , in      ), every row premise closed by exact / apply of a
   published proof: LR_FRAME / LR_VM / hp laws: InstP.instP_lib_laws; the representation laws of the site proofs: InstP;
   FREE / MALLOC: DP/RF_free_spec / RF_malloc_spec; TW: DP/Pf/F_vfprintf; Z17: reflexivity; BK17 / BKK17: *_keep_nd.
   The keep site (keep_siteO_stmt_r2, which takes lr_file) goes by ROUTE X as       's ARM27_P: Sites/keep_siteO_stmt_r2H_proof
   lifts it from librepPH HA, where Sites/keep_siteO_stmt_r2_proof holds with LibRepP.lrH_* and       's KILL_*_r2H_proof.
   FUNEXT-FREE: the creating sites (inflateInit2_siteF / inflateInit2_siteO / inflateInit__siteO) are my ArmI twins
   (the _proofT files:      's texts with pend_laws_librepPend from ArmI/A_hputLPT, whose kills transport the grants by           's
   ArmI/ZKillPendT): Print Assumptions is the 13 kernel primitives (     's ZKillPend proves its transport by funext).
   CLOSED in this leaf (round 2, over       l0bm): ZI_P, from ZContractsP (r4,          ,               ) at MALLOC / FREE (the      
   RF_malloc_spec / RF_free_spec), each asserted at the top of the proof.
   The leaf has no Section hypothesis left: it is CLOSED. Stage 1 takes it as ARM17_P ZSD ZSI. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_inf_site_stmtO_r2_proof want_inf_tail_stmtO_r2_proof zalloc_siteA_r2_proof zinl_close2O_r2_proof note_siteG_r2_proof PendRep_r2_proof inflateGetDictionary_siteO_r2_proof report_siteGP_r2_proof keep_siteO_stmt_r2H_proof keep_siteO_stmt_r2_proof KILL_DEF_r2 KILL_INF_r2 KILL_DEF_r2H_proof KILL_INF_r2H_proof acct_tailK_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_A17 P_A17_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP inflateInit2_siteF_r2_proofT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

(** the ten instance laws (InstP) and FREE, for the premises of the site proofs, of LibRepP's lifts and of the kill laws *)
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

Section ARM17.
  Context {rc : runConstT}.

  Theorem ARM17_P : forall zser_def zser_inf,
    arm_stmtPxB z_stepD_allP zkillD_defP zkillD_infP zser_def zser_inf
      (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp) hpP 17%N.
  Proof.
    intros zser_def zser_inf.
    assert (ZI_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.zi_libDP rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.ZI_P; zcP).
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    pose proof ZI_P as ZIc.
    destruct ZIc as [ZI_INIT2 _ _ _].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2H_proof.KILL_DEF_r2H_proof rc) as KD.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2H_proof.KILL_INF_r2H_proof rc) as KI.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_DEF_r2.KILL_DEF_r2_stmt in KD.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.KILL_INF_r2.KILL_INF_r2_stmt in KI.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A17_proof.P_A17_proof rc) as H.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_A17.P_A17_stmt in H.
    eapply H; clear H.
    (*      one closing tactic per goal, in the order of P_A17_proof's Section hypotheses (13 goals) *)
    - exact L1.
    - exact L3.
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof.
    - reflexivity.
    - wiP ZI_INIT2 L1 L3 L12 L13.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.inflateGetDictionary_siteO_r2_proof.inflateGetDictionary_siteO_r2_proof;
        [ lawsP .. | exact ZI_P ].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.report_siteGP_r2_proof.report_siteGP_r2_proof.
    - (* the keep site, route X: lift from librepPH HA *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_siteO_stmt_r2H_proof.keep_siteO_stmt_r2_of_H.
      intros HA.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.keep_siteO_stmt_r2_proof.keep_siteO_stmt_r2_proof.
      (* keep_siteO_stmt_r2_proof's premises at librepPH HA (13 goals) *)
      all: [> eapply lrH_frame; lawsP
      | eapply lrH_vm; lawsP
      | eapply lrH_clear; lawsP
      | eapply lrH_file; lawsP
      | eapply lrH_kinds; lawsP
      | eapply lrH_zstrm; lawsP
      | exact L13
      | exact L12
      | eapply KD; lawsP
      | eapply KI; lawsP
      | eapply lrH_arena; lawsP
      | eapply lrH_bytes; lawsP
      | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec ].
    - exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.tail_generic_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.acct_tailK_r2_proof.acct_from_tailK_r2.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BudConc.bud_keep_nd; reflexivity.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.BlkConc.blk_keep_nd; reflexivity.
  Qed.
End ARM17.
