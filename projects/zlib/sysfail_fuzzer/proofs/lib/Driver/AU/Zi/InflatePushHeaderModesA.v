(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_En6a.
  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflArmT6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflHdSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_G4Sa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_LenWa. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Callee6iaF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoop6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopT6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflLoopTH6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdLoopATH. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzHdA15. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzHdA17. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzExtA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdExtA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzExtA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzNamA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdNamA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzComA5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdComA3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflGzHcrcA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflHdHcrcA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflG1DiA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflG1TdA6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflG1ChA7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflG1LnA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflG1BdA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_StA2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CpA2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_LenA7a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_LxA1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_DiA4a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_DeA1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_MtA2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_LitA1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_MemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_TabR3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_LlR6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_ClR11a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwHPA.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressModesA ZcHpA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

#[local] Abbreviation HPf := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHpA.HPZ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA).
  Lemma ARMSN_I : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD <= m <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHmBridge.is_hdr m = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflHdLoopATH.arm_stmtATH HPf m.
  Proof.
    intros m Hm Hh.
    destruct (Z.eq_dec m HEAD) as [->|N0]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m FLAGS) as [->|N1]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m TIME) as [->|N2]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m OS) as [->|N3]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m EXLEN) as [->|N4]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m EXTRA) as [->|N5]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m NAME) as [->|N6]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m COMMENT) as [->|N7]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m HCRC) as [->|N8]; [exfalso; cbv in Hh; discriminate|].
    destruct (Z.eq_dec m DICTID) as [->|N9]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1DiA4.arm_DICTID_simAT)|].
    destruct (Z.eq_dec m DICT) as [->|N10]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1DiA4.arm_DICT_simAT)|].
    destruct (Z.eq_dec m TYPE) as [->|N11]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1TdA6.arm_TYPE_simAT)|].
    destruct (Z.eq_dec m TYPEDO) as [->|N12];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1TdA6.arm_TYPEDO_simAT)|].
    destruct (Z.eq_dec m STORED) as [->|N13];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.AMEMCPY_Z)))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.AMEMCPY_Z)))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.AMEMCPY_Z)))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.arm_TABLE_Z)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.arm_LENLENS_Z)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressModesA.arm_CODELENS_Z)|].
    destruct (Z.eq_dec m LEN_) as [->|N19];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _
                (InflA_LenA7a.len__armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok)))|].
    destruct (Z.eq_dec m LEN) as [->|N20];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _
                (InflA_LenA7a.len_armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok)))|].
    destruct (Z.eq_dec m LENEXT) as [->|N21];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA))|].
    destruct (Z.eq_dec m DIST) as [->|N22];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA))|].
    destruct (Z.eq_dec m DISTEXT) as [->|N23];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA))|].
    destruct (Z.eq_dec m MATCH) as [->|N24];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_MtA2a.match_armA))|].
    destruct (Z.eq_dec m LIT) as [->|N25];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA))|].
    destruct (Z.eq_dec m CHECK) as [->|N26];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1ChA7.arm_CHECK_simAT)|].
    destruct (Z.eq_dec m LENGTH) as [->|N27];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1LnA2.arm_LENGTH_simAT)|].
    destruct (Z.eq_dec m DONE) as [->|N28]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1BdA1.arm_DONE_simAT)|].
    destruct (Z.eq_dec m BAD) as [->|N29]; [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ InflG1BdA1.arm_BAD_simAT)|].
    destruct (Z.eq_dec m MEM) as [->|N30];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflA_MemA.mem_armA))|].
    destruct (Z.eq_dec m SYNC) as [->|N31];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ InflLoop6a.arm_syncA))|].
    exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
      in *.
    lia.
  Qed.

  Lemma HARMS_I : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHmBridge.is_hdr m = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflArmT6a.harm_stmtAT m.
  Proof.
    intros m Hh. unfold InflateHmBridge.is_hdr in Hh. rewrite !Bool.orb_true_iff, !Z.eqb_eq in Hh.
    destruct Hh as [[[[[[[[Hh|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]|Hh]; subst m.
    - exact InflGzHdA17.harm_HEAD_simAT.
    - exact InflHdExtA5.harm_FLAGS_simAT.
    - exact InflHdExtA5.harm_TIME_simAT.
    - exact InflHdExtA5.harm_OS_simAT.
    - exact InflHdExtA5.harm_EXLEN_simAT.
    - exact InflHdExtA5.harm_EXTRA_simAT.
    - exact InflHdNamA3.harm_NAME_simAT.
    - exact InflHdComA3.harm_COMMENT_simAT.
    - exact (harm_stmtAT_of _ InflHdHcrcA1.harm_HCRC_simA).
  Qed.

                            
  Theorem header_loop : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflHdLoopATH.hloop_stmtATH HPf.
  Proof. exact (InflHdLoopATH.hloop_simATH HPf ARMSN_I HARMS_I). Qed.

End FXG.
