(*                      (claim            ; api r2         , ASan pin         , lps         ): DRAFT of
   D17b/DUA/Tr2/Sp/ArmLawsHQA.v = THE r2 PORT of         D17b/DUA/Sp/ArmLawsHQA.v (162 lines, replay count 0).                         
   (nothing mapped) and             ;                       D17b.DslSpec LibRepANoWin13 / BudConcA / BlkConcA -> D17b/DUA/Tr2
   (               ; 0 rewrites). Not yet compiled: it reaches AInstanceF (through ASpMachI.AI_I or directly), which
   is not placed. The older headers below describe the 11-15 text. *)
(*                   (G2 ORIG_S, the ASan instance list at the no-patch image): AN EDITION s8-r0 over
   Orig/DUA/Sp/ArmLawsHQA.v                                  (round o15's bytes, RED there: it Requires A_new14TA, a
   text the no-patch image does not have). WHAT GOES, nothing else changes: the Requires of A_new14TA, A_new3TA and
   A27_mutA, and the four lemmas stated over their names: NSITE_Q_I (arm 14's old librepQA), NSITE_Qd_I (arm 3's old
   librepQdA), NOTE_G_I and REPORT_G_I (arm 27's old lr_frame27 / lr_vm27: my arm 27 top A27_mutA r1 states its note
   and report premises at a fixed header map, and MutI r2 proves them there). WHAT STAYS, word for word: LVM_I,
   NSITE_H_I, NOTEO_HI, REPORTO_HI, NMSG_H_I and the Section hypotheses.
   REVISION s8-r1 (against s8-r0 8c80f352): THE TWO Q-FORM NOTE SITES ARE BACK, AT THEIR NO-PATCH HOMES: the
   instance's first compile (th1,       build t5u) left exactly them open: arm 14's top asks `forall HA q,
   note_siteA_stmt (ATopKitA.librepQA SD SI TR TF HA q) hpA AI GSZ` and arm 3's `forall HA q ma, note_siteA_stmt
   (A3_tlA.librepQdA HA q ma) hpA AI GSZ`: the patched A_new14TA.librepQA / A_new3TA.librepQdA moved, with their frame
   and model laws, into       's ATopKitA and       's A3_tlA. NSITE_Q_I and NSITE_Qd_I are restated there, their
   proofs the s8-r0-cut ones with the two homes re-pointed. NOTE_G_I / REPORT_G_I stay out (arm 27 does not ask them). *)
(*         (forall-law census block C,          ;             's split       ): the H / Q / G family of the arms' Section
   laws at THE instance (glob_shzA := GlobShzTopA.glob_shzTopA, AI := AInstanceF.AI_of AInstanceF.AHI_free,
   librep := LibRepA.librepA over ZdRepA / ZiRepA / ZtRepA, hp := LibRepA.hpA), each the arm's hypothesis text word for
   word at the instance:
   - [LVM_I] (arms 3, 12, 14, 16, 23, 24): ll_vmA of LibRepFullA.lib_lawsAH_full HA;
   - [NSITE_H_I] (12, 18, 23): A_nsite.note_siteA at librepAH HA, its frame / vm from lib_lawsAH_full HA;
   - [NMSG_H_I] (3, 14): A_notemsgA.note_msg_siteAo at librepAH HA, over [NOTEO_HI] (A_nsiteo.note_siteAo) and
     [REPORTO_HI] (A_rsiteAo.report_siteAo) at the same librep;
   - [NSITE_Q_I] (14) / [NSITE_Qd_I] (3): note_siteA at A_new14TA.librepQA / A_new3TA.librepQdA, their frame / vm by
     the files' own librepQA_frameA / _vmA and librepQdA_frameA / _vmA from librepAH's laws and [LVM_I];
   - [NOTE_G_I] / [REPORT_G_I] (27): arm 27's generic laws, note_siteA / A_rsiteA.report_siteA at librep' from
     A27_mutA.lr_frame27 / lr_vm27.
   The sites' own Section laws (the image facts and the callee contracts) are this file's Section hypotheses, word for
   word, at the instance;             's instance tactic fills them. Statements and proofs only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA FrameA Callee6a CalleeI6a CalleeSnp6a CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS A_nsiteSo A_notemsgS A_rsiteS A_rsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsite A_nsiteo A_notemsgA A_rsiteA A_rsiteAo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA.   (* s8-r1: the Q-form relations' no-patch homes *)
(* r2 (                 ): arm 3's librepQdA home is row A_A03's Tr2/Pf/A3_tlA (         ,         ), same module name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A3_tlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section ArmLawsHQA.
  Context {rc : runConstT}.
  #[local] Abbreviation AI_I :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free).
  #[local] Abbreviation GLOB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzTopA.glob_shzTopA.
  #[local] Abbreviation SD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA.
  #[local] Abbreviation SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA.
  #[local] Abbreviation TR := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.trepA.
  #[local] Abbreviation TF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepA.tfpA.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI_I).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI_I).

  (** the sites' Section laws (A_nsite's NoteSite, A_nsiteo's NoteSiteO, A_rsiteA / A_rsiteAo, A_notemsgA), word for
      word, at the instance *)
  Hypothesis GS_ACI : forall m m', GLOB m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    GLOB m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> u8ro psegs m (shadow_of AddrA.d_stdout) [Z_to_bv 8 0].
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeFw6a.fwrite_run6a psa_so set_so_psa.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameFlagA.fake_flag_a AI_I.
  Hypothesis RTSL : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI_I L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots m.

  (** LVM: the model-frame law at a fixed header map *)
  Lemma LVM_I : forall HA m (d d' : DS) ps LA LBL, LibRepA.librepAx SD SI TR TF m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx SD SI TR TF m d' ps LA LBL HA.
  Proof. intros HA. exact (LibRepA.ll_vmA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA)). Qed.

  (** the note sites at librepAH HA *)
  Lemma NSITE_H_I : forall HA, A_nsiteS.note_siteA_stmt (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA. eapply (A_nsite.note_siteA (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB);
      first [ exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (LibRepA.ll_vmA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | eassumption ].
  Qed.

  Lemma NOTEO_HI : forall HA, A_nsiteSo.note_siteAo_stmt (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA. eapply (A_nsiteo.note_siteAo (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB);
      first [ exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (LibRepA.ll_vmA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | eassumption ].
  Qed.

  Lemma REPORTO_HI : forall HA, A_rsiteSo.report_siteAo_stmt (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA. eapply (A_rsiteAo.report_siteAo (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB);
      first [ exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (LibRepA.ll_vmA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (NOTEO_HI HA)
            | eassumption ].
  Qed.

  Lemma NMSG_H_I : forall HA, A_notemsgS.note_msg_siteAo_stmt (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA. eapply (A_notemsgA.note_msg_siteAo (LibRepA.librepAH SD SI TR TF HA) LibRepA.hpA AI_I GLOB);
      first [ exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (LibRepA.ll_vmA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))
            | exact (NOTEO_HI HA) | exact (REPORTO_HI HA)
            | eassumption ].
  Qed.

  (** s8-r1: the note sites at arm 14's librepQA (ATopKitA) and arm 3's librepQdA (A3_tlA) *)
  Lemma NSITE_Q_I : forall HA q,
    A_nsiteS.note_siteA_stmt (ATopKitA.librepQA SD SI TR TF HA q) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA q. eapply (A_nsite.note_siteA (ATopKitA.librepQA SD SI TR TF HA q) LibRepA.hpA AI_I GLOB).
    (* r2      (cm9: the one-sentence `first [..]` over all 18 premises took 9.3 s u, the librep closers failing slowly
       on the other 16): the frame law (premise 1), the vm law (premise 2), then the Section's own facts *)
    1: (eapply ATopKitA.librepQA_frameA;
        exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))).
    1: (eapply ATopKitA.librepQA_vmA; first [exact LVM_I | eassumption]).
    all: eassumption.
  Qed.

  Lemma NSITE_Qd_I : forall HA q ma,
    A_nsiteS.note_siteA_stmt (A3_tlA.librepQdA HA q ma) LibRepA.hpA AI_I GLOB.
  Proof.
    intros HA q ma. eapply (A_nsite.note_siteA (A3_tlA.librepQdA HA q ma) LibRepA.hpA AI_I GLOB).
    (* r2      (cm9: 6.2 s u as one sentence): premise by premise, as NSITE_Q_I *)
    1: (eapply A3_tlA.librepQdA_frameA;
        exact (LibRepA.ll_frameA _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.LibRepFullA.lib_lawsAH_full HA))).
    1: (eapply A3_tlA.librepQdA_vmA; first [exact LVM_I | eassumption]).
    all: eassumption.
  Qed.
End ArmLawsHQA.
