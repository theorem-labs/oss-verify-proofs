(*                   (       team                the ARM leaves of layer I;                  ): the DEFLATE-side sites at the
   CONCRETE plain instance (ArmI/InstP), shared by the leaves ARM05_P / ARM06_P / ARM07_P (and usable by any deflate leaf).
   Each is the published site proof applied at librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp, every premise
   closed by exact (one tactic per goal, in the site's Section order). Two premises are entry-point CONTRACTS that are not
   proved yet; they are Section hypotheses here, with the contract statement at the instance as type, named after          's
   ZContractsP lemma for it (the convention of all ArmI leaves):
     ZD2_P      : ZdStmt2DP.zd_lib2DP ZdRepP.srep_def ZtRepP.trep     (deflateTune / deflateGetDictionary / deflateSetDictionary)
     ZD_INIT2_P : ZdStmtDP.deflateInit2_stmtP ZdRepP.srep_def          (deflateInit2_siteF, under want_def_tail / want_def_site)
   Once ZContractsP proves them, every lemma here is closed by applying ZContractsP.ZD2_P / ZD_INIT2_P. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZdKillP ZiKillP ZdStmtDP ZdStmt2DP LibRepNoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require deflateInit2_siteF_r2 deflateInit2_siteF_r2_proof
  want_def_tail_stmtO_r2 want_def_tail_stmtO_r2_proof want_def_site_stmtO_r2 want_def_site_stmtO_r2_proof
  deflateTune_siteO_r2 deflateTune_siteO_r2_proof deflateGetDictionary_siteO_r2 deflateGetDictionary_siteO_r2_proof
  deflateSetDictionary_siteO_r2 deflateSetDictionary_siteO_r2_proof stage_siteP_stmt_r2 stage_siteP_stmt_r2_proof
  PendRep_r2 PendRep_r2_proof note_siteG_r2_proof zalloc_siteA_r2_proof zinl_close2O_r2_proof blk_setdict14_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require InstP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation SDP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.
#[local] Abbreviation TRP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
#[local] Abbreviation LIBP := (librepP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp).
#[local] Abbreviation I_sdf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_frame.
#[local] Abbreviation I_sif := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_frame.
#[local] Abbreviation I_sdm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_def_map.
#[local] Abbreviation I_sim := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_srep_inf_map.
#[local] Abbreviation I_tf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_frame.
#[local] Abbreviation I_tfp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_fp.
#[local] Abbreviation I_ta := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_trep_arena.
#[local] Abbreviation FREE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof.

Section SitesP.
  Context {rc : runConstT}.
  Hypothesis ZD2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.zd_lib2DP SDP TRP.
  Hypothesis ZD_INIT2_P : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.deflateInit2_stmtP SDP.

  Lemma sP_dinit2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateInit2_siteF_r2_proof.deflateInit2_siteF_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact I_ta | exact ZD_INIT2_P
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdKillP.kill_def_P_ok _ _ _ I_sif I_sim I_tf I_tfp FREE)
         | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiKillP.kill_inf_P_ok _ _ _ I_sdf I_sdm I_tf I_tfp FREE) ].
  Qed.

  Lemma sP_hput : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.PendRep_r2.hput_siteL_stmt_r2 LIBP hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.PendRep_r2_proof.hput_siteL_r2_proof.
    all: [> exact L1 | exact L12 | exact L13 ].
  Qed.

  Lemma sP_wdtail : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_tail_stmtO_r2.want_def_tail_stmtO_r2_stmt LIBP hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_tail_stmtO_r2_proof.want_def_tail_stmtO_r2_proof.
    all: [> exact L1 | exact L3 | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof | exact sP_dinit2
         | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.note_siteG_r2_proof.note_siteG_r2_proof | exact sP_hput ].
  Qed.

  Lemma sP_wdsite : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.want_def_site_stmtO_r2_proof.want_def_site_stmtO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_tf | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
         | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf.F_vfprintf.towrite_proof | exact sP_wdtail
         | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof
         | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zinl_close2O_r2_proof.zinl_close2O_r2_proof | exact I_ta ].
  Qed.

  Lemma sP_tune : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateTune_siteO_r2.deflateTune_siteO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateTune_siteO_r2_proof.deflateTune_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp | exact ZD2_P ].
  Qed.

  Lemma sP_dgd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateGetDictionary_siteO_r2.deflateGetDictionary_siteO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateGetDictionary_siteO_r2_proof.deflateGetDictionary_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_tf | exact I_tfp | exact ZD2_P ].
  Qed.

  Lemma sP_dsd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateSetDictionary_siteO_r2.deflateSetDictionary_siteO_r2_stmt LIBP hpP.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.deflateSetDictionary_siteO_r2_proof.deflateSetDictionary_siteO_r2_proof.
    all: [> exact I_sdf | exact I_sif | exact I_sdm | exact I_sim | exact I_tf | exact I_tfp
         | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_adler_ok
         | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.LibRepNoWin13.srep_def_rdi_P | exact ZD2_P
         | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_setdict14_r2_proof.blk_setdict14_r2_proof ].
  Qed.

  Lemma sP_stage : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.stage_siteP_stmt_r2.stage_siteP_stmt LIBP hpP.
  Proof.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI.InstP.instP_lib_laws as LL.
    destruct LL as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof.
    all: [> exact L1 | exact L3 | exact L10 | exact L11 | exact L12 ].
  Qed.
End SitesP.
