(* The AU arms 0 .. 9 at the instance: AI, the image invariant GSZ, and the library representation LIB at the four
   representations of the deflate, inflate and header tables.
   STUBS: 4
   STUB LIST: PS_deflateSetDictionary_stmtA PS_zc_libDA HKG_A AV0_A
   Each arm lemma arm<k>_I proves the row statement AU_Akk.AU_Akk_stmt at the instance from the row's top proof. The top's
   Section premises close at the instance: the model step by reflexivity, the keep facts, the keep, hook, runtime and header
   sites, then a head-dispatch tactic that applies the one proved lemma for each goal head, over the instance facts and sites
   posed in the context. The four premises are not yet proved at the instance: the deflateSetDictionary law, the compress
   library law, and for arm 4 the deflate hook (HKG_A) and the inner flush's avail_in = 0 (AV0_A), the two premises of the
   deflateParams law. Each is typed at the instance, and an arm takes only the premises it uses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP GlobShzTopA ASpMachI HookCiInstA A_ksiteL ASpMachKC A_hclearA A_killXS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMachI3 ASpMachTac.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AsanLawsAI FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmOcc6a SfOcc6a CalleeSnp6aP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetHeaderA3 ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require hset_siteA_r2 hset_siteA_r2_munch_proof.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA FrameOccA FrameFreeOccA CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdBudLiftA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA ShadowA ShadowWrA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 stage_siteAo_r2 deflateSetDictionary_siteA_r2
  deflateReset_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require zlibVersion_seg_r2 zlibVersion_seg_r2_proof
  zlibCompileFlags_seg_r2 zlibCompileFlags_seg_r2_proof compressBound_seg_r2 compressBound_seg_r2_proof dsl_u8_specA_r2
  dsl_u8_specA_r2_proof dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require VersUTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require CkTabsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdTuneA3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepANoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_fkshwI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A5 ZdPrimeA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzImg2A.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflatePending_siteO_r2 deflatePending_siteO_r2_proof
  deflatePrime_siteO_r2 deflatePrime_siteO_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A00_proof.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2_proof deflateReset_siteO_r2_proof
  deflateSetDictionary_siteA_r2_proof.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzImg3A VersCTopA ErrMsgsA ErrMsgsTopA A14QLawsI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 note_siteA_r2_proof.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A ZdParamsStmtA ZdParamsA14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileOS A_refileOA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflateParams_siteO_r2 deflateParams_siteO_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A00 AU_A01 AU_A02 AU_A03 AU_A04 AU_A05 AU_A06 AU_A07 AU_A08 AU_A09.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A01_proof AU_A02_proof AU_A03_proof AU_A04_proof AU_A05_proof AU_A06_proof AU_A07_proof AU_A08_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A00_proof AU_A09_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation LIBH := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.

Section MachI4.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  Hypothesis PS_deflateSetDictionary_stmtA : ZdStmtA.deflateSetDictionary_stmtA.

  Hypothesis HKG_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkGA AI
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA.
  Hypothesis AV0_A : forall za zf hdr (m : word -> option byte) L HA pv z ds gzh oc,
    ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
    cs_avail_in (ds_strm (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK)))
      = 0.
  Hypothesis PS_zc_libDA : ZcStmtA.zc_libDA AI RESV
    GlobShzTopA.glob_shzTopA.

  Lemma LAWS_I : AsanLawsA_r2.asan_lawsA_r2 AI GSZ.
  Proof using rc. exact AsanLawsAI.asan_lawsA_r2_I. Qed.
  Lemma FREL_I : FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
  Proof using rc. exact FrameRelA.fake_release_AHI. Qed.
  Lemma SMOCC0_I : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
  Proof using rc. exact SmOcc6a.stack_malloc_occ6a_0. Qed.
  Lemma SMOCC1_I : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 1.
  Proof using rc. exact SmOcc6a.stack_malloc_occ6a_1. Qed.
  Lemma SMOCC2_I : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 2.
  Proof using rc. exact SmOcc6a.stack_malloc_occ6a_2. Qed.
  Lemma SMOCC3_I : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 3.
  Proof using rc. exact SmOcc6a.stack_malloc_occ6a_3. Qed.
  Lemma SMOCC5_I : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 5.
  Proof using rc. exact SmOcc6a.stack_malloc_occ6a_5. Qed.
  Lemma SFOCC5_I : FrameFreeOccA.stack_free_occ6a (AMalloc_iface.AHEAP AI) 5.
  Proof using rc. exact SfOcc6a.stack_free_occ6a_5. Qed.
  Lemma VSNP_I : CalleeSnp6a.vsnprintf_run6a.
  Proof using rc. exact CalleeSnp6aP.vsnprintf_run6a_proof. Qed.
  Lemma SNP_I : CalleeSnp6a.snprintf_run6a.
  Proof using rc. exact CalleeSnp6aP.snprintf_run6a_proof. Qed.
  Lemma STDSHO_I : forall L RNG st LB m, AMalloc_iface.AHEAP AI L RNG st LB m ->
    Arr.u8ro psegs m (ShadowA.shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
  Proof using rc. exact (GlobRelroHeapA.stdout_sho_heapA AI). Qed.
  Lemma HBFK_I : forall L RNG st LB m p A n, AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (ABase.mkABlock (ABase.ABHeap p) A n) LB -> A + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= A.
  Proof using rc. exact AsanLawsAI.heapfkI. Qed.
  Lemma HPNONE_I : forall pv, LibRepA.hpA None pv <-> pv = 0.
  Proof using rc. exact (LibRepA.ll_hp_noneA _ _ LibRepFullA.lib_lawsA_full). Qed.
  Lemma SREPD_IFF_I : forall m L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds <-> ZdRepA.srep_defA m L HA pv z ds.
  Proof using rc. intros. apply iff_refl. Qed.
  Lemma MPSD_I : forall F RNG d s m, MemInvA LIB LibRepA.hpA AI GSZ F RNG d s m -> BudKeepC.PSd d.
  Proof using rc. intros. eapply ZdBudLiftA.MPS_A; eassumption. Qed.

  Lemma KILLX_I : forall F d i z st pv,
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlib.ZO_inf z st) ->
    A_killXS.kill_stmtAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ A_hclearA.A_INFLATE_END
      (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Proof using rc RESV. intros. eapply ZiKillA2.kill_inf_A; try discJ; eassumption. Qed.

  Lemma ZLV_I : zlibVersion_seg_r2.zlibVersion_seg_r2_stmt.
  Proof using rc. exact zlibVersion_seg_r2_proof.zlibVersion_seg_r2_proof. Qed.
  Lemma ZCF_I : zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt.
  Proof using rc. exact zlibCompileFlags_seg_r2_proof.zlibCompileFlags_seg_r2_proof. Qed.
  Lemma CB_I : compressBound_seg_r2.compressBound_seg_r2_stmt.
  Proof using rc. exact compressBound_seg_r2_proof.compressBound_seg_r2_proof. Qed.
  Lemma U8_I : dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Proof using rc. exact dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof. Qed.
  Lemma U32_I : dsl_u32_specA_r2.dsl_u32_specA_r2_stmt.
  Proof using rc. exact (dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof U8_I). Qed.

  Lemma VERSU_I : forall m, Mem.mem_inv psegs m -> GSZ m ->
    Mem.bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49] /\
    (exists vk, Arr.u8ro psegs m (ShadowA.shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ ShadowA.addr_ok ZcStmtA.ZC_VER_U vk /\
                0 <= vk < 256).
  Proof using rc. exact VersUTopA.versU_topA. Qed.

  Lemma CKTABS_I : forall m, GSZ m -> Ck6aStmt.ck_tabs_shz0 m.
  Proof using rc. exact CkTabsTopA.ck_tabs_shz0_topA. Qed.

  Lemma TUNE_I : ZdStmt2A.deflateTune_stmtA.
  Proof using rc. exact ZdTuneA3.deflateTune_stmtA_ok. Qed.
  Lemma DPENDS_I : ZdStmt2A.deflatePending_stmtA.
  Proof using rc. exact ZdPendingA2.deflatePending_stmtA_ok. Qed.
  Lemma GETD_I : ZdStmt2A.deflateGetDictionary_stmtA.
  Proof using rc. exact ZdGetDictA2.deflateGetDictionary_stmtA_ok. Qed.
  Lemma NOWIN13_I : forall m d ps LA LBL i z ds, LIB m d ps LA LBL ->
    DslState.h_p (DslBytes.nthN i (DState.d_h d) DslState.h_empty) = Some (DslZlib.ZO_def z ds) ->
    dslp_win13 ds = false.
  Proof using rc. exact LibRepANoWin13.lr_ser_nowin13_A. Qed.

  Lemma FKSHW_I : forall L RNG st LB m, AMalloc_iface.AHEAP AI L RNG st LB m ->
    Mem.wr_at AImg.asegs m (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ).
  Proof using rc. exact A_fkshwI.fkshw_I. Qed.

  Lemma GSSTR_I : forall m P n, GSZ m -> In (P, n) AU_A00_proof.AC.ZSTRS_A ->
    ShadowA.shz psegs m P n /\ Callee6a.asan_win m P n.
  Proof using rc. exact GlobShzImg2A.gs_strTopA. Qed.

  Lemma HCI_I : A_hookStmt.hook_ciA (AMalloc_iface.aci AI).
  Proof using rc. exact HookCiInstA.hook_ciA_drv. Qed.

  Lemma KEEPC0_I : forall HA, A_ksiteC.keep_siteC_stmt RESV (LIBH HA) LibRepA.hpA AI GSZ.
  Proof using rc RESV. exact (ASpMachKC.KEEPC_I RESV). Qed.
  Local Ltac factsI :=
    pose proof LAWS_I; pose proof FREL_I; pose proof SMOCC0_I; pose proof SMOCC1_I; pose proof SMOCC2_I;
    pose proof SMOCC3_I; pose proof SMOCC5_I; pose proof SFOCC5_I; pose proof VSNP_I; pose proof SNP_I;
    pose proof STDSHO_I; pose proof HBFK_I; pose proof HPNONE_I; pose proof SREPD_IFF_I; pose proof MPSD_I;
    pose proof KILLX_I; pose proof KEEPC0_I; pose proof HCI_I;
    pose proof ZLV_I; pose proof ZCF_I; pose proof CB_I; pose proof U8_I; pose proof U32_I; pose proof VERSU_I;
    pose proof TUNE_I; pose proof NOWIN13_I; pose proof GETD_I; pose proof DPENDS_I;

    pose proof (LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full); pose proof (LibRepA.ll_bytesA _ _ LibRepFullA.lib_lawsA_full).

  Local Ltac bkI :=
    first [ solve [eapply (BudConcA.bud_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_ndA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | solve [eapply (BlkConcA.blk_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI); reflexivity]
          | exact (BudConcA.bud_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_13A RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_setdictA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BudConcA.bud_keep_paramsA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (BlkConcA.blk_keep_paramsA RESV ZArmsModel.ZSD ZArmsModel.ZSI)
          | exact (fun d s B HB DI _ BD => BudConcA.bud_keep_dfA RESV ZArmsModel.ZSD ZArmsModel.ZSI 6%N eq_refl d s B HB DI I BD) ].

  Local Ltac closeI :=
    first [ reflexivity | bkI
          | solve [ eapply A_ksiteL.keep_siteA_of_C; first [ exact (ASpMachKC.KEEPC_I RESV) | discJ ] ]
          | exact HookCiInstA.hook_ciA_drv
          | solve [ eapply GlobRelroHeapA.rtsl_heapA; discJ ]
          | solve [ eapply hset_siteA_r2_munch_proof.hset_siteA_r2_proof_ed1;
                    first [ eassumption | solve [eapply LibRepAP.lr_frameA_ok; discJ] | discJ ] ]
          | solve [ eapply ZdSetHeaderA3.deflateSetHeader_stmtA_ok; try discJ ]
          | discJ ].
  Local Ltac closeA := first [ solve [closeI] | lia ].

  Lemma STAGE_I : stage_siteAo_r2.stage_siteAo_r2_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV. factsI. eapply stage_siteAo_r2_proof.stage_siteAo_r2_proof. all: closeA. Qed.

  Lemma RESETS_I : ZdStmt2A.deflateReset_stmtA.
  Proof using rc.
    exact ZdReset2A5.deflateReset_stmtA_closed.
  Qed.
  Lemma PRIMES_I : ZdStmt2A.deflatePrime_stmtA.
  Proof using rc.
    exact ZdPrimeA5.deflatePrime_stmtA_closed.
  Qed.
  Lemma DRESET_I : deflateReset_siteO_r2.deflateReset_siteO_r2_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    factsI.
    pose proof RESETS_I.
    eapply deflateReset_siteO_r2_proof.deflateReset_siteO_r2_proof.
    all: closeA.
  Qed.
  Lemma DSETDICT_I : deflateSetDictionary_siteA_r2.deflateSetDictionary_siteA_r2_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV PS_deflateSetDictionary_stmtA.
    factsI.
    pose proof CKTABS_I.
    eapply deflateSetDictionary_siteA_r2_proof.deflateSetDictionary_siteA_r2_proof.
    all: closeA.
  Qed.

  Lemma DPEND_I : deflatePending_siteO_r2.deflatePending_siteO_r2_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV. factsI. eapply deflatePending_siteO_r2_proof.deflatePending_siteO_r2_proof. all: closeA. Qed.
  Lemma DPRIME_I : deflatePrime_siteO_r2.deflatePrime_siteO_r2_stmt LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    factsI. pose proof PRIMES_I. eapply deflatePrime_siteO_r2_proof.deflatePrime_siteO_r2_proof. all: closeA. Qed.

  Local Ltac factsA := factsI; pose proof STAGE_I.

  Lemma D2W_I : A_d2wStmt.deflateInit2_stmtA AI RESV.
  Proof using rc RESV.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitTopA2.deflateInit2_A AI RESV).
  Qed.

  Lemma GS_TT_I : forall L RNG st LB m, AMalloc_iface.AHEAP AI L RNG st LB m -> GSZ m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Proof using rc.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzImg3A.GS_TT_I AI).
  Qed.
  Lemma VERSC_I : forall m, Mem.mem_inv psegs m -> GSZ m ->
    Mem.bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, Arr.u8ro psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Proof using rc.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.VersCTopA.versC_topA.
  Qed.

  Lemma ERRMSGS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA GSZ.
  Proof using rc.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsTopA.errmsgs_topA.
  Qed.
  Lemma FAR_I : forall m d ps LA LBL, LIB m d ps LA LBL ->
    rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [C1 (Z_to_bv 8 1)].
  Proof using rc.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lr_fa_readyA_ok ZdRepA.srep_defA ZiRepA.srep_infA
             ZtRepA.trepA ZtRepA.tfpA).
  Qed.
  Lemma LVM_I : forall HA m d d' ps LA LBL,
    LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d' ps LA LBL HA.
  Proof using rc.
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A14QLawsI.LVM_I.
  Qed.

  Definition QDF_I := fun HA q ma =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A03_proof.librepQdA_frameA ZdRepA.srep_defA ZiRepA.srep_infA
      ZtRepA.trepA ZtRepA.tfpA HA q ma
      (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.lib_lawsAH_full HA)).
  Definition QDV_I :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A03_proof.librepQdA_vmA ZdRepA.srep_defA ZiRepA.srep_infA
      ZtRepA.trepA ZtRepA.tfpA LVM_I.
  Lemma NSITEQD_I : forall HA q ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A03_proof.librepQdA ZdRepA.srep_defA ZiRepA.srep_infA
       ZtRepA.trepA ZtRepA.tfpA HA q ma) LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    intros HA q ma.
    factsA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2_proof.note_siteA_r2_proof.
    1: exact (QDF_I HA q ma).
    1: exact (QDV_I HA q ma).
    all: closeA.
  Qed.

  Lemma DPARAMSS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsStmtA.deflateParams_stmtA AI.
  Proof using rc HKG_A AV0_A.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdParamsA14.deflateParams_stmtA_hk AI HKG_A AV0_A).
  Qed.
  Lemma FGEO_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_geo_a AI.
  Proof using rc.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAI.frame_geo_AI_of _).
  Qed.
  Lemma REFILE_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA
    ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI GSZ.
  Proof using rc RESV.
    factsA.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileOA.refile_def_outA.
    all: closeA.
  Qed.
  Lemma DPARAMS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2.deflateParams_siteO_r2_stmt
    LIB LibRepA.hpA AI GSZ.
  Proof using rc RESV HKG_A AV0_A.
    factsA.
    pose proof ERRMSGS_I.
    pose proof DPEND_I.
    pose proof DPARAMSS_I.
    pose proof FGEO_I.
    pose proof REFILE_I.
    pose proof GS_TT_I.
    pose proof CKTABS_I.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateParams_siteO_r2_proof.deflateParams_siteO_r2_proof.
    all: closeA.
  Qed.

  Lemma arm0_I : AU_A00.AU_A00_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof GSSTR_I.
    eapply AU_A00_proof.AU_A00_proof_lemma.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm1_I : AU_A01.AU_A01_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_zc_libDA.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A.
    factsA.
    pose proof CKTABS_I.
    pose proof FKSHW_I.
    pose proof GS_TT_I.
    pose proof VERSC_I.
    eapply AU_A01_proof.AU_A01_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm2_I : AU_A02.AU_A02_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_zc_libDA.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A.
    factsA.
    eapply AU_A02_proof.AU_A02.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2_proof.a2A_call_stmtA_r2_proof with (INF_IMG := GlobShzTopA.glob_shzTopA); first [ exact (fun _ H => H) | exact PS_zc_libDA | closeA ].
  Qed.
  Lemma arm3_I : AU_A03.AU_A03_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    pose proof ERRMSGS_I.
    pose proof FAR_I.
    pose proof LVM_I.
    pose proof NSITEQD_I.
    eapply AU_A03_proof.AU_A03_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm4_I : AU_A04.AU_A04_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV HKG_A AV0_A.
    clear PS_deflateSetDictionary_stmtA PS_zc_libDA.
    factsA.
    pose proof GS_TT_I.
    pose proof D2W_I.
    pose proof DPEND_I.
    pose proof ERRMSGS_I.
    pose proof FKSHW_I.
    pose proof DPARAMS_I.
    eapply AU_A04_proof.AU_A04_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm5_I : AU_A05.AU_A05_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    eapply AU_A05_proof.AU_A05_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm6_I : AU_A06.AU_A06_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV PS_deflateSetDictionary_stmtA.
    clear HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    pose proof DSETDICT_I.
    eapply AU_A06_proof.AU_A06_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm7_I : AU_A07.AU_A07_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    eapply AU_A07_proof.AU_A07_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm8_I : AU_A08.AU_A08_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    pose proof DRESET_I.
    eapply AU_A08_proof.AU_A08_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
  Lemma arm9_I : AU_A09.AU_A09_stmt RESV ZSA ZKDA ZKIA ZArmsModel.ZSD ZArmsModel.ZSI AI GSZ EKA.
  Proof using rc RESV.
    clear PS_deflateSetDictionary_stmtA HKG_A AV0_A PS_zc_libDA.
    factsA.
    pose proof D2W_I.
    pose proof FKSHW_I.
    pose proof DRESET_I.
    pose proof DPEND_I.
    pose proof DPRIME_I.
    eapply AU_A09_proof.AU_A09_proof.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
    1: closeA.
  Qed.
End MachI4.
