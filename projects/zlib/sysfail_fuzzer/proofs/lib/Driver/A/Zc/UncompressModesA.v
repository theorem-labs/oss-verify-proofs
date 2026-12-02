(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameHeapA SmFk6a AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflA_En6a.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a InflArmT6a InflHdSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflA_G4Sa InflA_LenWa Callee6iaF InflLoop6a InflLoopT6a InflLoopTH6a InflGzHdA15 InflGzExtA5 InflGzExtA4 InflGzNamA5 InflGzComA5 InflGzHcrcA4 InflG1DiA4 InflG1TdA6 InflG1ChA7 InflG1LnA2 InflG1BdA1 InflA_StA2a InflA_CpA2a InflA_LenA7a InflA_LxA1a InflA_DiA4a InflA_DeA1a InflA_MtA2a InflA_LitA1a InflA_MemA InflA_TabR3a InflA_LlR6a InflA_ClR11a.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcHpA ZcHpmfA UncompressDecodeLayoutA.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzFkwrInstSA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.
Local Open Scope Z_scope.
#[local] Set Keyed Unification.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

#[local] Abbreviation AIz := (I.AI_SA).
#[local] Abbreviation HPz := (ZcHpA.HPZ AIz).

Lemma ITF_Z : Callee6iaF.itable_run6aF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AIz).
Proof.
  refine (Itab6aF.itable_run6aF_ok _ _ (FrameHeapA.aheap_frame_of_AI AIz) _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzFkwrInstSA.gzv_frel_SA AsanCalleeFk6a.asan_memset_run6aFk_ok).
  rewrite I.AI_SA_E. exact SmFk6a.stack_malloc_run6aPFk_2.
Qed.

Lemma HP_mf_Z : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
  ictxA v -> HPz v RNG M -> InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPz v RNG M'.
Proof.
  exact (ZcHpmfA.HP_mfIZ AIz UncompressDecodeLayoutA.shadow UncompressDecodeLayoutA.blocks).
Qed.

Lemma ITC_Z : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> InflA_G4Sa.itcall_ia v (HPz v RNG) RNG.
Proof.
  refine (ZcHpmfA.ITCZ AIz ITF_Z _).
  intros L0 RNG0 RNG1 st0 st1 LB0 m m' H H'.
  rewrite I.AI_SA_E in H, H'. exact (I.AHI_fixed L0 RNG0 RNG1 st0 st1 LB0 m m' H H').
Qed.

Lemma LENH_Z : InflA_LenWa.arm_stmtA_L7 LEN_.
Proof. exact (InflA_LenA7a.len__armA_L7K InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok). Qed.

Lemma AMEMCPY_Z : IbMcF6a.asan_memcpy_run6aM.
Proof. exact AsanCalleeFk6a.asan_memcpy_run6aFk_ok. Qed.

Lemma arm_TABLE_Z : InflA_G4Sa.arm_stmtA_H TABLE HPz.
Proof. exact (InflA_TabR3a.arm_TABLE_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_LENLENS_Z : InflA_G4Sa.arm_stmtA_H LENLENS HPz.
Proof. exact (InflA_LlR6a.arm_LENLENS_H HPz HP_mf_Z ITC_Z LENH_Z). Qed.

Lemma arm_CODELENS_Z : InflA_G4Sa.arm_stmtA_H CODELENS HPz.
Proof. exact (InflA_G4Sa.arm_stmtA_H_of_W _ _ (InflA_ClR11a.arm_CODELENS_W HPz HP_mf_Z ITC_Z LENH_Z)). Qed.

 
  Lemma ARMSTH_Z : forall m, HEAD <= m <= SYNC -> InflLoopTH6a.arm_stmtA0TH HPz m.
  Proof.
    intros m Hm.
    destruct (Z.eq_dec m HEAD) as [->|N0]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzHdA15.arm_HEAD_simAT)|].
    destruct (Z.eq_dec m FLAGS) as [->|N1]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_FLAGS_simAT)|].
    destruct (Z.eq_dec m TIME) as [->|N2]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_TIME_simAT)|].
    destruct (Z.eq_dec m OS) as [->|N3]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_OS_simAT)|].
    destruct (Z.eq_dec m EXLEN) as [->|N4]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA5.arm_EXLEN_simAT)|].
    destruct (Z.eq_dec m EXTRA) as [->|N5]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzExtA4.arm_EXTRA_simAT)|].
    destruct (Z.eq_dec m NAME) as [->|N6]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzNamA5.arm_NAME_simAT)|].
    destruct (Z.eq_dec m COMMENT) as [->|N7];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflGzComA5.arm_COMMENT_simAT)|].
    destruct (Z.eq_dec m HCRC) as [->|N8];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of _ InflGzHcrcA4.arm_HCRC_simA))|].
    destruct (Z.eq_dec m DICTID) as [->|N9];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICTID_simAT))|].
    destruct (Z.eq_dec m DICT) as [->|N10];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICT_simAT))|].
    destruct (Z.eq_dec m TYPE) as [->|N11];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPE_simAT))|].
    destruct (Z.eq_dec m TYPEDO) as [->|N12];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPEDO_simAT))|].
    destruct (Z.eq_dec m STORED) as [->|N13];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_Z))))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_Z))))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_Z))))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_TABLE_Z)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_LENLENS_Z)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPz _ arm_CODELENS_Z)|].
    destruct (Z.eq_dec m LEN_) as [->|N19];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len__armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LEN) as [->|N20];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len_armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LENEXT) as [->|N21];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA)))|].
    destruct (Z.eq_dec m DIST) as [->|N22];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA)))|].
    destruct (Z.eq_dec m DISTEXT) as [->|N23];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA)))|].
    destruct (Z.eq_dec m MATCH) as [->|N24];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MtA2a.match_armA)))|].
    destruct (Z.eq_dec m LIT) as [->|N25];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA)))|].
    destruct (Z.eq_dec m CHECK) as [->|N26];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1ChA7.arm_CHECK_simAT))|].
    destruct (Z.eq_dec m LENGTH) as [->|N27];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1LnA2.arm_LENGTH_simAT))|].
    destruct (Z.eq_dec m DONE) as [->|N28];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_DONE_simAT))|].
    destruct (Z.eq_dec m BAD) as [->|N29];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_BAD_simAT))|].
    destruct (Z.eq_dec m MEM) as [->|N30];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MemA.mem_armA)))|].
    destruct (Z.eq_dec m SYNC) as [->|N31]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPz _ InflLoopT6a.arm_syncAT)|].
    exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
      in *.
    lia.
  Qed.

  Theorem loopTH_Z : InflLoopTH6a.loop_stmtATH HPz.
  Proof. exact (InflLoopTH6a.inf_loop_simATH HPz ARMSTH_Z). Qed.

End FXG.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressInflateStmtAE UncompressDecodeReturnsA.
Section Decoder.
  Context {rc : runConstT}.

  Theorem decode reservations : UncompressInflateStmtAE.inflate_zcA I.AI_SA reservations.
  Proof. apply UncompressDecodeReturnsA.decode. intros fx. exact (@loopTH_Z fx rc). Qed.
End Decoder.
