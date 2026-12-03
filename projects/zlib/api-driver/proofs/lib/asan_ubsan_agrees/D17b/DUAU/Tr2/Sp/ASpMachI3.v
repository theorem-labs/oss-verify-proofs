(*                      (                                    ; HELPER of            ;                    /       ):
   EDITION 4 of D17b/DUAU/Tr2/Sp/ASpMachI3.v, ADDITIVE over ed.3          (kept below byte for byte; ed.2 / ed.1 inside it).
   Adds SI_I / SD_I, each exactly AU ASpMachI4's SI / SD hypothesis at the instance (         's FS_SI / FS_SD), by the
   placed A_serInfTA.ser_inf_A / A_serDefTA.ser_def_A over rep_lawsA_full, ed.3's ENV_I, GlobRowsTopA.ser_win_shzTopA,
   MsgsTopTopA.msgs_topA / ErrMsgsTopA.errmsgs_topA and the AU zlib contract proofs: A_pureA.mark_okA (             ),
   A_igdwA.igdw_okA2 at the placed AsanCalleeR6a.asan_memcpy_run6aR_ok, ZdPendingA2.deflatePending_stmtA_ok (            ),
   A_dbA.deflateBound_okA (         ), ZdGetDictA2.deflateGetDictionary_stmtA2_ok (mine). No Section hypothesis: every
   arm_machA serializer / destructor field of ASpMachI4 now has its instance lemma here. *)
(*                      (                                    ; HELPER of            ;                    /        /
         ): EDITION 3 of D17b/DUAU/Tr2/Sp/ASpMachI3.v, ADDITIVE over ed.2          (kept below byte for byte; ed.1
   6144bec0 inside it). Adds SR_I / SZ_I / SN_I, each exactly AU ASpMachI4's SR / SZ / SN hypothesis at the instance
   (         's FS_SR / FS_SZ / FS_SN), by A_serRawA.ser_raw_A / ser_zbuf_A and A_serNoneA.ser_none_A over two helper
   lemmas: LLAWS_I (LibRepAP.LIB_LAWS_A_ok at LibRepFullA.rep_lawsA_full) and ENV_I (SerKindsA.ser_envA:          's
   AsanLawsAI.asan_lawsA_r2_I, SmOcc6a's stack_malloc_occ6a_1 / _0, FrameRelA.fake_release_AHI); and KI_I (AsanTopI's
   FS_KI, quantified over RESV) by A_killXS.kill_stmtA_of_x +          's Zi/ZiKillA2.kill_inf_A, the KD_I discharges.
   No Section hypothesis. Still NOT here: SI_I / SD_I (four AU zlib contract proofs to come). *)
(*                      (                                    ; HELPER of            , the owner;                   ,
                ): EDITION 2 of D17b/DUAU/Tr2/Sp/ASpMachI3.v, ADDITIVE over ed.1          (kept below byte for byte: EKA
   unchanged). Adds, each exactly AU ASpMachI4's hypothesis at the instance AI := ASpMachI.AI_I, glob_shzA :=
   GlobShzTopA.glob_shzTopA, exit_kitA := EKA (         's stubs FS_SF / FS_KD in I2 / I3): SF_I (A_serRefA.ser_refuse_A, no
   premise) and KD_I (A_killXS.kill_stmtA_of_x + ZdKillA6.kill_def_A; quantified over RESV for AsanTopI's FS_KD). No
   Section hypothesis. NOT here (                  ): SR_I / SZ_I / SN_I wait for the instance LAWS (AsanLawsAIH.asan_lawsA_r2_I
   needs FFLAG_I, fake_flag_a at AI_I, which has no AU home yet); SI_I / SD_I wait for four AU zlib contract proofs
   (ed.3); KI_I for an AU Zi kill text. The DUA guide: D17b/DUA/Tr2/Sp/ASpMachI3 17c5cb0f l.149-177. *)
(*                        (claim             ,                  ;            's assignment          , I1 of the AU instance
   layer in the A shape,                           section       ): EDITION 1 of                             , THE AU twin of
            's D17b/DUA/Tr2/Sp/ASpMachI3.v (        ), EKA ALONE (                       "Ed.1 may be EKA alone. PUBLISH IT
   FIRST, because the hand-off names ASpMachI3.EKA":                      ). EKA is A's l.75 word for word with DUA -> DUAU:
   THE exit kit at the instance, ExitA's exit cells with UnregA's unregister precondition (both placed in      ). The
   serializer / destructor instances KD_I KI_I SD_I SI_I SR_I SZ_I SF_I SN_I come in later editions, each once its inputs are
   placed or published; until then I3 takes them as the stubs FS_KD .. FS_SN. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA UnregA.

(** THE exit kit (ArmStmtA's exit_kitA Variable at the instance) *)
Definition EKA : (word -> option byte) -> Prop := ExitA.exit_kitA UnregA.UPRE_A.

(*           ed.2 ADDITIONS (the lines below; everything above is ed.1 6144bec0 byte for byte, so EKA is unchanged). The
   imports come AFTER EKA, so EKA's elaboration cannot change. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA AsanLawsAIH ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hclearA A_killXS A_serRefA GlobShzTopA RelroCellsA ASpMachI.

#[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
#[local] Abbreviation GSZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA.

Section ASpMachI3.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).

  (** ZdKillA6's Section laws at the instance: the representation laws, the frame law at aci AI_I = drv_img_ranges, the client
      image rows (AsanLawsAIH's aci_*I over ASpMachI.aci_I_eq) and the RELRO cells' two laws *)
  Local Ltac discK :=
    first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.gs_frameI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_dslcI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_errnoI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_auxvI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_fileI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_bufI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_sspI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_bufhI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_rsegI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok ].

  (** SF (am_ser_refuseA at the instance): A_serRefA's theorem has no premise *)
  Lemma SF_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_refuse_stmtA LIB HPA AI GSZ EKA.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serRefA.ser_refuse_A AI GSZ EKA). Qed.

  (** KD (am_kill_defA at the instance; over AsanTopI's RESV, hence quantified): A_killXS's x form by ZdKillA6 *)
  Lemma KD_I : forall RESV F d i z ds pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_DEFLATE_END
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_def (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD z ds) pv F i d.
  Proof.
    intros RESV F d i z ds pv H.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_killXS.kill_stmtA_of_x.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillA6.kill_def_A
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA AI GSZ RESV); [discK .. | exact H].
  Qed.
End ASpMachI3.

(*           ed.3 ADDITIONS (the lines below; everything above is ed.2 436357f8 byte for byte). The instance LAWS is          's
   AU AsanLawsAI.asan_lawsA_r2_I (        ); HSM1 / HSM0 are SmOcc6a's stack_malloc_occ6a_1 / _0 and FREL is
   FrameRelA.fake_release_AHI, at AHEAP_P AHI = AHEAP (AI_of AHI_free) by conversion. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AsanLawsAI FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP SerKindsA A_serRawA A_serNoneA ASpMach.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiKillA2.

Section ASpMachI3S.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).

  (** the library law record at LIB (LibRepAP.LIB_LAWS_A_ok at the representation owners' laws) *)
  Lemma LLAWS_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA LIB HPA.
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full).
  Qed.

  (** SerKindsA's environment at the instance: LAWS, HSM1, HSM0, FREL *)
  Lemma ENV_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_envA AI GSZ.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_envA.
    split; [exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAI.asan_lawsA_r2_I|].
    split; [exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_1|].
    split; [exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0|].
    exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameRelA.fake_release_AHI.
  Qed.

  (** SR / SZ / SN (am_ser_*A at the instance) *)
  Lemma SR_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serRawA.ser_raw_A AI GSZ LIB HPA LLAWS_I ENV_I). Qed.
  Lemma SZ_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serRawA.ser_zbuf_A AI GSZ LIB HPA LLAWS_I ENV_I). Qed.
  Lemma SN_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_none_stmtA LIB HPA AI GSZ.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serNoneA.ser_none_A AI GSZ LIB HPA LLAWS_I ENV_I). Qed.

  (** ZiKillA2's Section laws at the instance: the same discharges as KD_I's (ZiKillA2 has ZdKillA6's hypothesis list) *)
  Local Ltac discKI :=
    first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.gs_frameI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_dslcI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_errnoI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_auxvI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_fileI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_bufI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_sspI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_bufhI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanLawsAIH.aci_rsegI _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.aci_I_eq)
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok ].

  (** KI (am_kill_infA at the instance; over AsanTopI's RESV, hence quantified): A_killXS's x form by          's ZiKillA2 *)
  Lemma KI_I : forall RESV F d i z st pv,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_inf z st) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.kill_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.A_INFLATE_END
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_inf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD z st) pv F i d.
  Proof.
    intros RESV F d i z st pv H.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_killXS.kill_stmtA_of_x.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiKillA2.kill_inf_A
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA AI GSZ RESV); [discKI .. | exact H].
  Qed.
End ASpMachI3S.

(*           ed.4 ADDITIONS (the lines below; everything above is ed.3 58892b92 byte for byte). SI / SD at the instance, by the
   placed AU serializer tops A_serInfTA.ser_inf_A / A_serDefTA.ser_def_A over the four AU zlib contract proofs of
                     (            ,          ,          ) and              's A_pureA.mark_okA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serInfTA A_serDefTA GlobRowsTopA MsgsTopTopA ErrMsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA A_igdwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPendingA2 A_dbA ZdGetDictA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.

Section ASpMachI3Z.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMachI.AI_I rc).

  (** SI (am_ser_infA at the instance): REPL, ENV_I, GS_SERWIN, MSGS, inflateMark (             ), inflateGetDictionary
      (            's A_igdwA at the placed __asan_memcpy contract) *)
  Lemma SI_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_INF
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_inf_streamfA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSI).
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serInfTA.ser_inf_A AI GSZ
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full ENV_I
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobRowsTopA.ser_win_shzTopA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopTopA.msgs_topA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_pureA.mark_okA
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_igdwA.igdw_okA2
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok)).
  Qed.

  (** SD (am_ser_defA at the instance): REPL, ENV_I, GS_SERWIN, ERRMSGS, deflatePending (            ), deflateBound
      (         ), deflateGetDictionary (         ) *)
  Lemma SD_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ser_stmtA LIB HPA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD).
  Proof.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serDefTA.ser_def_A AI GSZ
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LibRepFullA.rep_lawsA_full ENV_I
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobRowsTopA.ser_win_shzTopA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsTopA.errmsgs_topA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdPendingA2.deflatePending_stmtA_ok
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbA.deflateBound_okA
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdGetDictA2.deflateGetDictionary_stmtA2_ok).
  Qed.
End ASpMachI3Z.
