(*                      (                     ;                  ,                                    ): D17b/DUA/Tr2/Zi/
   A_infwDispI.v = the r2 ASan edition of         (     )                           (replay-free by grep -c), made by           's
                 (relabel log: -) +              ({'from': 52, 'qual': 6});                 none. BYTECMP: inflate's ASan code is
   RELOC-UB vs 11-15, "carries by sym+off". No statement or proof line changed; one settings line added (    ): #[local] Set Keyed Unification, which         inherited from AsanW/AInstanceF (Global there, #[local] in its r2 edition         ); and the
   three instance theorems frame_sh_AI_of / frame_blk_AI_of / frame_fixed_AI_of re-qualified FrameShA -> FrameShAI
   (11 references, + its Require line): r2's FrameShA cut them, their r2 home is NEW D17b/DUA/Tr2/FrameShAI (feacbc3b,
                      import + qualifier only). The 11-15 header follows. *)
(* g-residue (inflate() on ASan, the G4 lift "rH",           /       ,           ): the two J6A loops at the
   allocator instance AI_of AHI_free, with the heap fact HP := A_infwHPA.HPI read through, from the laid arm theorems.
   - the premise column: every laid arm theorem's own premises discharged at the instance: G4's HP_mf / ITC / LENH
     (A_infwHPA.HP_mfI / ITCI with inflate_table's contract Itab6aF.itable_run6aF_ok and          's frame_fixed_a;
     LENH from InflA_LenA7a), COPY / COPY_ / STORED's __asan_memcpy (J6BA/IbMcF6a.asan_memcpy_run6aM is
     AsanCalleeFk6a.asan_memcpy_run6aFk_ok's text with the shadow window spelled out), LEN / LEN_'s lenext facts
     (InflA_LxA1a);
   - ARMSTH_I / ARMSN_I / HARMS_I: the dispatchers, one arm theorem per mode, lifted into the loops' forms
     (InflArmT6a's lifts, InflLoopTH6a / InflHdLoopATH's _of_T / _of_H);
   - inf_loop_simATH_I / hloop_simATH_I: InflLoopTH6a.loop_stmtATH / InflHdLoopATH.hloop_stmtATH at HPI;
   - KH_I / KHH_I: the loops' read-through premise from HPI at the entry (A_infwHPA.HP_mfSI / HP_mfSHI with
              's frame_sh_a / frame_blk_a at the instance); HPK_I: the same from HPI at __asan_stack_malloc_0's return,
     across the entry's change (A_infwHPA.HP_enI), in InflA_CallA's CKK form.
   CHECK is               's ck-r0 (InflG1ChA7.arm_CHECK_simAT,       ). No Section hypotheses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA SmFk6a AsanCalleeFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_En6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShAI.   (*            the r2 home of the instance theorems r2's FrameShA cut *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Itab6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbMcF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflArmT6a InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4Sa InflA_LenWa Callee6iaF InflLoop6a InflLoopT6a InflLoopTH6a InflHdLoopATH InflGzHdA15 InflGzHdA17 InflGzExtA5 InflHdExtA5 InflGzExtA4 InflGzNamA5 InflHdNamA3 InflGzComA5 InflHdComA3 InflGzHcrcA4 InflHdHcrcA1 InflG1DiA4 InflG1TdA6 InflG1ChA7 InflG1LnA2 InflG1BdA1 InflA_StA2a InflA_CpA2a InflA_LenA7a InflA_LxA1a InflA_DiA4a InflA_DeA1a InflA_MtA2a InflA_LitA1a InflA_MemA InflA_TabR3a InflA_LlR6a InflA_ClR11a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA.
#[local] Set Keyed Unification.   (*                        's AsanW/AInstanceF set it Global; its r2 edition          sets it #[local] *)
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

#[local] Abbreviation AIf := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free).
#[local] Abbreviation HPf := (A_infwHPA.HPI AIf).

(** ** The premise column *)
(** inflate_table's contract at the instance (the four premises of Itab6aF.itable_run6aF_ok, each laid) *)
Lemma ITF_I : Callee6iaF.itable_run6aF (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AIf).
Proof.
  exact (Itab6aF.itable_run6aF_ok _ _ (FrameHeapA.aheap_frame_of_AI AIf) SmFk6a.stack_malloc_run6aPFk_2
           FrameRelA.fake_release_AHI AsanCalleeFk6a.asan_memset_run6aFk_ok).
Qed.

Lemma HP_mf_I : forall (v : icvA) (RNG : footprint) (put0 put1 : Z) (M M' : word -> option byte),
  ictxA v -> HPf v RNG M -> InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= ca_NO v -> HPf v RNG M'.
Proof. exact (A_infwHPA.HP_mfI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _)). Qed.

Lemma ITC_I : forall (v : icvA) (RNG : footprint), ictxA v -> IAFP v RNG -> InflA_G4Sa.itcall_ia v (HPf v RNG) RNG.
Proof. exact (A_infwHPA.ITCI AIf ITF_I (FrameShAI.frame_fixed_AI_of _)). Qed.

(* zlib 1.4 (      's ask of                  , the     's word       ;       ): LEN_'s arm in the ENTRYA_L7 form.
   CODELENS's DISTS-built path (inflate + 0x2df4 .. + 0x2e38 of the 1.4 ASan image) falls into LEN_ without
   reloading t2, so the three arm theorems below take `arm_stmtA_L7 LEN_` (1.3.1: `arm_stmtA_L LEN_`, by
   len__armA_LK) *)
Lemma LENH_I : InflA_LenWa.arm_stmtA_L7 LEN_.
Proof. exact (InflA_LenA7a.len__armA_L7K InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok). Qed.

Lemma AMEMCPY_I : IbMcF6a.asan_memcpy_run6aM.
Proof. exact AsanCalleeFk6a.asan_memcpy_run6aFk_ok. Qed.

(** ** G4's arms at HPI *)
Lemma arm_TABLE_I : InflA_G4Sa.arm_stmtA_H TABLE HPf.
Proof. exact (InflA_TabR3a.arm_TABLE_H HPf HP_mf_I ITC_I LENH_I). Qed.

Lemma arm_LENLENS_I : InflA_G4Sa.arm_stmtA_H LENLENS HPf.
Proof. exact (InflA_LlR6a.arm_LENLENS_H HPf HP_mf_I ITC_I LENH_I). Qed.

Lemma arm_CODELENS_I : InflA_G4Sa.arm_stmtA_H CODELENS HPf.
Proof. exact (InflA_G4Sa.arm_stmtA_H_of_W _ _ (InflA_ClR11a.arm_CODELENS_W HPf HP_mf_I ITC_I LENH_I)). Qed.

(** ** The dispatchers *)
  Lemma ARMSTH_I : forall m, HEAD <= m <= SYNC -> InflLoopTH6a.arm_stmtA0TH HPf m.
  Proof.
    intros m Hm.
    destruct (Z.eq_dec m HEAD) as [->|N0]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzHdA15.arm_HEAD_simAT)|].
    destruct (Z.eq_dec m FLAGS) as [->|N1]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_FLAGS_simAT)|].
    destruct (Z.eq_dec m TIME) as [->|N2]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_TIME_simAT)|].
    destruct (Z.eq_dec m OS) as [->|N3]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_OS_simAT)|].
    destruct (Z.eq_dec m EXLEN) as [->|N4]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA5.arm_EXLEN_simAT)|].
    destruct (Z.eq_dec m EXTRA) as [->|N5]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzExtA4.arm_EXTRA_simAT)|].
    destruct (Z.eq_dec m NAME) as [->|N6]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzNamA5.arm_NAME_simAT)|].
    destruct (Z.eq_dec m COMMENT) as [->|N7];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflGzComA5.arm_COMMENT_simAT)|].
    destruct (Z.eq_dec m HCRC) as [->|N8];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of _ InflGzHcrcA4.arm_HCRC_simA))|].
    destruct (Z.eq_dec m DICTID) as [->|N9];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICTID_simAT))|].
    destruct (Z.eq_dec m DICT) as [->|N10];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1DiA4.arm_DICT_simAT))|].
    destruct (Z.eq_dec m TYPE) as [->|N11];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPE_simAT))|].
    destruct (Z.eq_dec m TYPEDO) as [->|N12];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1TdA6.arm_TYPEDO_simAT))|].
    destruct (Z.eq_dec m STORED) as [->|N13];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _
                (arm_stmtA0T_of_T _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_I))))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_TABLE_I)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_LENLENS_I)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflLoopTH6a.arm_stmtA0TH_of_H HPf _ arm_CODELENS_I)|].
    destruct (Z.eq_dec m LEN_) as [->|N19];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len__armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LEN) as [->|N20];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _
                (InflA_LenA7a.len_armAK InflA_LxA1a.lenext_nzA_ok InflA_LxA1a.lenext_ztailA_ok))))|].
    destruct (Z.eq_dec m LENEXT) as [->|N21];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LxA1a.lenext_armA)))|].
    destruct (Z.eq_dec m DIST) as [->|N22];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DiA4a.dist_armA)))|].
    destruct (Z.eq_dec m DISTEXT) as [->|N23];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_DeA1a.distext_armA)))|].
    destruct (Z.eq_dec m MATCH) as [->|N24];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MtA2a.match_armA)))|].
    destruct (Z.eq_dec m LIT) as [->|N25];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_LitA1a.lit_armA)))|].
    destruct (Z.eq_dec m CHECK) as [->|N26];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1ChA7.arm_CHECK_simAT))|].
    destruct (Z.eq_dec m LENGTH) as [->|N27];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1LnA2.arm_LENGTH_simAT))|].
    destruct (Z.eq_dec m DONE) as [->|N28];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_DONE_simAT))|].
    destruct (Z.eq_dec m BAD) as [->|N29];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ InflG1BdA1.arm_BAD_simAT))|].
    destruct (Z.eq_dec m MEM) as [->|N30];
      [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ (arm_stmtA0T_of_T _ (arm_stmtAT_of _ InflA_MemA.mem_armA)))|].
    destruct (Z.eq_dec m SYNC) as [->|N31]; [exact (InflLoopTH6a.arm_stmtA0TH_of_T HPf _ InflLoopT6a.arm_syncAT)|].
    exfalso. unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC
      in *.
    lia.
  Qed.

  Lemma ARMSN_I : forall m, HEAD <= m <= SYNC -> InflateHmBridge.is_hdr m = false -> InflHdLoopATH.arm_stmtATH HPf m.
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
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_StA2a.stored_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m COPY_) as [->|N14];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copyu_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m COPY) as [->|N15];
      [exact (InflHdLoopATH.arm_stmtATH_of_T HPf _ (arm_stmtAT_of _ (InflA_CpA2a.copy_armA AMEMCPY_I)))|].
    destruct (Z.eq_dec m TABLE) as [->|N16]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_TABLE_I)|].
    destruct (Z.eq_dec m LENLENS) as [->|N17]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_LENLENS_I)|].
    destruct (Z.eq_dec m CODELENS) as [->|N18]; [exact (InflHdLoopATH.arm_stmtATH_of_H HPf _ arm_CODELENS_I)|].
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

  Lemma HARMS_I : forall m, InflateHmBridge.is_hdr m = true -> harm_stmtAT m.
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

  (** ** The loops at HPI *)
  Theorem inf_loop_simATH_I : InflLoopTH6a.loop_stmtATH HPf.
  Proof. exact (InflLoopTH6a.inf_loop_simATH HPf ARMSTH_I). Qed.

  Theorem hloop_simATH_I : InflHdLoopATH.hloop_stmtATH HPf.
  Proof. exact (InflHdLoopATH.hloop_simATH HPf ARMSN_I HARMS_I). Qed.

(** ** The loops' read-through premise from HPI at the entry *)
Lemma KH_I : forall (v : icvA) (RNG : footprint) (put0 : Z) (M : word -> option byte),
  ictxA v -> HPf v RNG M -> 0 <= put0 ->
  forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEA v put0 p M M2 -> HPf v RNG M2.
Proof.
  intros v RNG put0 M C HM H0 p M2 Hp MF.
  exact (A_infwHPA.HP_mfSI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG put0 p M M2 C HM MF H0 Hp).
Qed.

Lemma KHH_I : forall (v : icvA) (RNG : footprint) (hb : hbufsA) (g : gz_header) (put0 : Z) (M : word -> option byte),
  ictxA v -> Forall (fun iv => A_infwHPA.inblkI (ca_LB v) (fst iv) (snd iv - fst iv)) (A_infwHPA.hfp_ivlsA (ca_hd v) hb g) ->
  HPf v RNG M -> 0 <= put0 ->
  forall (p : Z) (M2 : word -> option byte), p <= ca_NO v -> MFRAMEAH v hb g put0 p M M2 -> HPf v RNG M2.
Proof.
  intros v RNG hb g put0 M C HB HM H0 p M2 Hp MF.
  exact (A_infwHPA.HP_mfSHI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG hb g put0 p M M2 C HB HM
           MF H0 Hp).
Qed.

(** InflA_CallA's form (its CKK premise's twin): HPI at __asan_stack_malloc_0's return memory M gives HPI in every
    memory reached by the entry's change and then a loop frame with put <= NO *)
Lemma HPK_I : forall (v : icvA) (RNG : footprint) (M : word -> option byte) (put0 : Z),
  ictxA v -> HPf v RNG M -> 0 <= put0 ->
  A_infwHPA.inblkI (ca_LB v) (ca_NF v) 24 ->
  shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ca_L v)) <= shadow_of (ca_NF v) ->
  shadow_of (ca_NF v) + 8 <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ca_L v))
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ / 8 ->
  forall (M1 M2 : word -> option byte) (p : Z), p <= ca_NO v ->
    agree_out (InflA_En6a.en_F v ++ [(ca_S v + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    MFRAMEA v put0 p M1 M2 -> HPf v RNG M2.
Proof.
  intros v RNG M put0 C HM H0 HB HS1 HS2 M1 M2 p Hp AG G MF.
  pose proof (A_infwHPA.HP_enI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG M M1 C HM HB HS1 HS2
                AG G) as HM1.
  exact (A_infwHPA.HP_mfSI AIf (FrameShAI.frame_sh_AI_of _) (FrameShAI.frame_blk_AI_of _) v RNG put0 p M1 M2 C HM1 MF H0
           Hp).
Qed.
End FXG.
