(*                      (                     ;            's                  , the plan's          ; api r2         
   ASAN+UBSAN, pin             82286177, lps         ): D17b/DUAU/Tr2/Sp/ASpSegI.v = I2 of the AU C-TOP (the A-side shape,
                         ): SpineA's 14 non-arm inputs EKP LAWS SMALLOC TRAMPX MSETF FREL RTMS HSM0 HSM3 VSN HCHK HSNAP SNPN FWR
   at THE instance of                       (d721d4b4):
     zstepD := z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa; zkill_def / zkill_inf := zkillD_def / zkillD_inf (amallocD
     RESV) afreeD; zser_def / zser_inf := ZArmsModel.ZSD / ZSI; librep := LIB (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
     ZtRepA.trepA ZtRepA.tfpA); hp := LibRepA.hpA; AI := ASpMachI.AI_I; glob_shzA := GlobShzTopA.glob_shzTopA;
     exit_kitA := ASpMachI3.EKA.
   ONE lemma per input, named <hyp>_I, typed as SpineA's (      Sp/SpineA.v 73217331) hypothesis <hyp> word for word at the
   instance. AU SpineA stays as placed. Each input is a placed proof or a STUB: a Section Hypothesis, the SpineA hypothesis (FS_)
   or the row statement (ST_) at the instance, word for word.
   STUBS: 8
   STUB LIST: FS_VSN FS_SNPN FS_SD FS_SI FS_SR FS_SZ FS_SF FS_SN
   - FS_VSN / FS_SNPN:          's                           (vsnprintf_run6a_proof / snprintf_run6a_proof) once placed (queued     ).
   - FS_SD .. FS_SN: ASpMachI3's SD_I .. SN_I (later editions); the same six names in I3 (Sp/AsanTopI), passed through.
   Placed proofs used:          's                                          (LAWS; 5d23a63f,                 l.356, PROVISIONAL),
   GlobShzTopA.ekit_presTopA (EKP),                                  (TRAMPX), D6A/AsanCalleeF6a (MSETF),
                    (FWR),          's                             (RTMS; 2a401585,                 l.181, every import placed;
       copy until it is placed),          's FrameRelA.fake_release_AHI (FREL;         ,                , PROVISIONAL over
   AInstanceF fd5446c7: AHEAP AI_I = AHEAP_I by AI_of),          's D6A/SmOcc6a.stack_malloc_occ6a_5 / _0 / _3 (SMALLOC / HSM0 /
   HSM3; a91283d9, PROVISIONAL over its 12-text chain), Pf/AU_V1_HEAD_proof (HSNAP), Pf/AU_V2_SUB0 / V3_SUB23 / V5_SUB5 / V6_SUB6_proof (HCHK subs 1 3 4 6 7),
                 's Pf/AU_V4_SUB14_proof (HCHK subs 2 and 5: AU_V4_SUB14_count / _slot; ae705a36,                      l.42, queued
       ;     copy until it is placed);
   the V rows' own hypotheses: LibRepAP.LIB_LAWS_A_ok over LibRepFullA.rep_lawsA_full (LR_FRAME / LR_VM / LR_KINDS),
   Sites/vnote_siteA_r2_proof (over RelroCellsA's two laws and D6A/GlobRelroHeapA.stdout_sho_heapA), Sites/dsl_u8_specA_r2_proof,
   dsl_u32_specA_r2_proof,                            *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LibRepFullA AVStmts ASpFrags FrameRelA AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP RelroLawsA RelroCellsA ASpMach GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpMachI ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA CalleeF6a CalleeSnp6a CalleeFw6a FrameA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA AsanCalleeF6a AsanFwrite6a RtMemsetArtA SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 A_allocinj_extend_spec_r2 A_allocinj_extend_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require vnote_siteA_r2_proof dsl_u8_specA_r2_proof dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_allocinj_count_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V1_HEAD_proof AU_V2_SUB0_proof AU_V3_SUB23_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_V4_SUB14_proof AU_V5_SUB5_proof AU_V6_SUB6_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
Open Scope Z_scope.

#[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
#[local] Abbreviation GSZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA.
#[local] Abbreviation EKA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI3.EKA.
#[local] Abbreviation ZSD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD.
#[local] Abbreviation ZSI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI.

Section ASpSegI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** STUBS: SpineA's hypotheses at the instance, word for word (FS_), and the row statements with no placed proof (ST_) *)
  Hypothesis FS_VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FS_SNPN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.snprintf_run6a.
  (* the six serializer statements at the instance (ASpMachI4's SD .. SN at LIB / hpA, word for word) *)
  Hypothesis FS_SD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA ZSD).
  Hypothesis FS_SI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_inf_streamfA ZSI).
  Hypothesis FS_SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Hypothesis FS_SZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Hypothesis FS_SF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_refuse_stmtA LIB HPA AI GSZ EKA.
  Hypothesis FS_SN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_none_stmtA LIB HPA AI GSZ.

  (** EKP: GlobShzTopA's exit-kit preservation at aci AI_I = drv_img_ranges (ASpMachI.aci_I_eq) *)
  Lemma EKP_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.ekit_presA AI GSZ EKA.
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.ekit_presTopA AI
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq).
  Qed.
  Lemma LAWS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI GSZ.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAI.asan_lawsA_r2_I. Qed.
  Lemma SMALLOC_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_5. Qed.
  Lemma TRAMPX_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_spec_r2.A_aef_extend_spec_r2_stmt.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_extend_spec_r2_proof.A_aef_extend_spec_r2_proof. Qed.
  Lemma MSETF_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok. Qed.
  Lemma FREL_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameRelA.fake_release_AHI. Qed.
  Lemma RTMS_I : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtMemsetArtA.rtms_heapA AI). Qed.
  Lemma HSM0_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0. Qed.
  Lemma HSM3_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_3. Qed.
  Lemma VSN_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Proof. exact FS_VSN. Qed.
  Lemma SNPN_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.snprintf_run6a.
  Proof. exact FS_SNPN. Qed.
  Lemma FWR_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanFwrite6a.fwrite_run6a_ok psa_so set_so_psa). Qed.

  (** the V rows' Section hypotheses at the instance, then the rows *)
  Ltac vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC :=
    first [ exact LRF | exact LRVM | exact LRKI | exact LAWS_I | exact VNOTE | exact U8 | exact U32 | exact AEFC
          | exact EKP_I | exact FS_SD | exact FS_SI | exact FS_SR | exact FS_SZ | exact FS_SF | exact FS_SN ].

  Lemma HCHK_I : forall sub, 1 <= sub <= 7 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AVStmts.V_check_stmtA RESV ZSA ZKDA ZKIA ZSD ZSI LIB HPA AI GSZ EKA sub.
  Proof.
    intros sub Hs.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full)
      as [LRF LRFS LRVM LRAR LRCL LRBG LREM LRST LRFA LRBY LRKI LRHN LRHS LRHZ LRZS].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA rc AI) as GS_SHO.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2_proof.vnote_siteA_r2_proof rc LIB HPA AI GSZ
                  LRF LRVM LAWS_I OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok GS_SHO FREL_I RTMS_I HSM0_I HSM3_I
                  FS_VSN FWR_I) as VNOTE.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof rc) as U8.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof rc U8) as U32.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_count_spec_r2_proof.A_aef_count_spec_r2_proof as AEFC.
    assert (C : sub = 1 \/ sub = 2 \/ sub = 3 \/ sub = 4 \/ sub = 5 \/ sub = 6 \/ sub = 7) by lia.
    destruct C as [E|[E|[E|[E|[E|[E|E]]]]]]; subst sub.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V2_SUB0_proof.AU_V2_SUB0_proof;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V4_SUB14_proof.AU_V4_SUB14_count;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V3_SUB23_proof.AU_V3_last_proof;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V3_SUB23_proof.AU_V3_live_proof;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V4_SUB14_proof.AU_V4_SUB14_slot;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V5_SUB5_proof.AU_V5_SUB5_obj_proof;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V6_SUB6_proof.AU_V6_SUB6_proof;
        vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
  Qed.

  Lemma HSNAP_I :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AVStmts.V_snap_stmtA RESV ZSA ZKDA ZKIA ZSD ZSI LIB HPA AI GSZ EKA.
  Proof.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full)
      as [LRF LRFS LRVM LRAR LRCL LRBG LREM LRST LRFA LRBY LRKI LRHN LRHS LRHZ LRZS].
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA rc AI) as GS_SHO.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.vnote_siteA_r2_proof.vnote_siteA_r2_proof rc LIB HPA AI GSZ
                  LRF LRVM LAWS_I OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok GS_SHO FREL_I RTMS_I HSM0_I HSM3_I
                  FS_VSN FWR_I) as VNOTE.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof rc) as U8.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u32_specA_r2_proof.dsl_u32_specA_r2_proof rc U8) as U32.
    pose proof OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_allocinj_count_spec_r2_proof.A_aef_count_spec_r2_proof as AEFC.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_V1_HEAD_proof.V_snap_proofA;
      vrow_close LRF LRVM LRKI VNOTE U8 U32 AEFC.
  Qed.
End ASpSegI.
