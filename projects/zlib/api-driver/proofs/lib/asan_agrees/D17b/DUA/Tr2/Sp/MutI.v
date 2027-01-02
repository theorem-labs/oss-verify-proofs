(*          (               )            (                   ,           's scope change after         's finding       ;
                ): D17b/DUA/Tr2/Sp/MutI.v = THE r2 PORT of         D17b/DUA/Sp/MutI.v (205 lines, replay count 0) by
             's relabel_a1 + repath_a1 (base src/a/mutibase/MutI.v         ), then BY HAND:
   - WHY: the counted row Pf/A_A27_proof (1fe3c416) takes HPUT at librepA (l.94), but LR_FILE holds only at a fixed header
     map (LibRepFullA.lr_fileAH_full). A site-level lift (A_ksiteL's shape) cannot carry HPUT over: A_hsiteS.hput_siteA_stmt
     (l.119) takes a pre-grant          at its librep, and at librepA (= exists HA) the         's map and the entry's map
     are not pinned to one HA. So the lift is at the ARM level: arm 27 runs at ONE fixed map librepAH HA, where the
              and the entry share it (       's            reason), and [arm_of_HA_TS] lifts the arm to librepA.
   - r2 mutate27_A (Sp/A27_mutA a29506f2 l.774) takes three more Section hypotheses than        's, the inlined-read closes
     H_FLAGC / H_U8C / H_U16C: closed by Sp/A_inlrdA.flag_close / u8_close / u16_close at librepAH HA (A_A27_proof does it
     at librepA).
   - the ASan layer's laws (GS_ACI and the ACI rows) by ONE lemma, AsanLawsAI.asan_lawsA_r2_I (RA-2; A_A27_proof's laws27
     form); FHB := AsanLawsAI.frame_hb_AI_of (its r2 home); the other instance facts by ASpMachI3's GLOBAL Ltacs discI /
     aci_any (the rows by AddrA name).        's MARKED LOCAL COPY of aci_row / aci_any (14 rows in 11-15-image DECIMAL)
     is DROPPED (        is on another ASan image: no literal is carried over).
   - BudConcA / BlkConcA: at D17b/DUA/Tr2 in r2 (repath put them at D17b/DslSpec).
   - [MUT27_I] is stated as Seg/A_A27.A_A27_stmt itself, at I1's objects (                   zstepD := ZArmsGen.z_stepD_all
     (amallocD RESV) afreeD psa_so set_so_psa, zkill := zkillD_def / zkillD_inf (amallocD RESV) afreeD, AI := ASpMachI.AI_I,
     glob_shzA := GlobShzTopA.glob_shzTopA; zser / exit kit generic: I1 gives ZArmsModel.ZSD / ZSI and ASpMachI3.EKA), so
     I1's ST_A27 closes by `MUT27_I RESV ZArmsModel.ZSD ZArmsModel.ZSI ASpMachI3.EKA`.
          's header (      ,           ) follows; its paths are        's. Symbol plus offset only. *)
(*        (                ),            (G2, the ASan ORIGINAL image; on the lead's word "MutI.v IS YOURS").
   ARM 27 AT THE INSTANCE, in the form the no-patch spine asks: [MUT27_I] :
     ArmBudAS.arm_stmtAxTSB RESV ZSA ZKDA ZKIA zsd zsi librepA hpA AI_I glob_shzTopA EKA 27
   Three steps:
     (a) [arm_of_HA_TS]: an arm proved at every fixed header map (LibRepA.librepAH HA) in the contract's TS form is
         an arm of librepA in that form.
     (b) [MUT27_TS_H]: A27_mutA.mutate27_A at librepAH HA: arm 27 runs at a FIXED header map, so dsl_hput's route X
                  and its entry share one map. The top's Section hypotheses, each by the laid lemma that proves it.
     (c) ArmBudAS.arm_stmtAxTSB_of0 with the model's two facts for arm 27: the budget fact BudConcA.bud_keep_mutA and
         the block fact BlkConcA.blk_keep_mutA.
   Every proof ends in Qed; no Section hypothesis. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate DeflateParams DeflateApi2.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameRelA FrameFlagA AsanLawsAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplAKit AsanCalleeF6a RtMemsetArtA GlobRelroHeapA CalleeSnp6aP AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP GlobShzTopA RelroCellsA ASpMachI ASpMachI3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_mutA A_hgetS A_hgsiteA A_hsiteS A_hsiteA A_nsiteSo A_nsiteo A_rsiteSo A_rsiteAo A_ksiteL A_killXS A_hclearA A_inlrdS A_inlrdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudAS BudConcA BlkConcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A27.   (* the fixed statement, edition 2 *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_MutI () := KReplay.lz_vm "##WZI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes6option00C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp8A27_mutA:mutate27_AC9!s}T7DslSpec8ZArmsGen;z_stepD_allI!svU3DUA6ModelA7PStateA00!tfV4!tc$AsanCtrl4aptrC!t\`8amallocD!sma6afree!skcpsa_so!ska:set_so_psa!xf^6!xf$D:zkillD_def!ssminf!{Of7LibRepA8librepAH!szdZd6ZdRepA9srep_defA!szei6Zi!sz,infAC;!sza6ZtRepA5trep!ssk4tfpA!w[n3h!suh8ASpMachI4AI_I!swf;GlobShzTopA<glob_s!s3%!urn9ll_frame!wcd;!sx%FullA<!{M%!s2$H!t#o?lib_lawsAH_full!v$n6ll_vm!vzd5Sites<AsanLawsA_r2;al_gs!w,%!v'c:!t#+I?!sJ$l!t3&!z0e!u0:aci_file!t,v:!t,&buf!u3~dslc!t,v<!t,&errno!t-v=!t-&gotstd!v>~stdc!t,~auxv!t,c3D6A=AsanCalleeF6aE!sQ$memset_run6aF_okC=!~md4MutI!s'$6HGET_H!#6kqarenaA!|[~ssp!x<~bufh!t,~rseg!yC~cpy!yC-!#71l>frame_hb_AI_o!#4{dAsanW:AInstanceF8AHI_free!{GqNOTE_H!szp8REPORT!s|r6HPU!}Auzstrm!#B'rkinds!s{sbyte!s{h8A_inlrdA:flag_close!s}o8u8!s{u9u16!s|%".
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation LIBH HA := (LibRepA.librepAH ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA HA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.

(** (a) [arm_of_HA_TS]: open the map at entry, run the arm at it, close the post with it (ArmOfHA0.arm_of_HA0's
    proof for the contract's TS form) *)
Theorem arm_of_HA_TS : forall {rc : runConstT} srep_defA srep_infA trepA tfpA (RESV : list (Z * Z))
    (zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z)
    (zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
    (zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit)
    (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z)
    (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface) (glob_shzA exit_kitA : mem -> Prop) (k : N),
  (forall HA, ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
                (LibRepA.librepAH srep_defA srep_infA trepA tfpA HA) LibRepA.hpA AI glob_shzA exit_kitA k) ->
  ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
    (LibRepA.librepA srep_defA srep_infA trepA tfpA) LibRepA.hpA AI glob_shzA exit_kitA k.
Proof.
  intros rc srep_defA srep_infA trepA tfpA RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA k AH.
  unfold ArmStmtAS.arm_stmtAxTS in *. intros until m.
  intros AOK ESP FP [c MI] FSZ AFR AFK DI AR NOK NLE NSK NB RV14 Egp Etp Es5 FC XK SM2 TRR TOPS.
  destruct (LibRepAP.MemInvAc_openA _ _ _ _ _ _ _ _ _ _ _ _ MI) as [HA MIh].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono;
    [eapply (AH HA); try eassumption; exists c; exact MIh|].
  intros [u d'] s' RNG' ms' [LE P]. split; [exact LE|]. unfold arm_postA in P |- *.
  destruct P as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & c2 & c3 & c4 & c5 & t3' & t4' & t5' & t6'
                 & X' & hv' & h2' & FR' & fc' & m' & E & F0 & [c' MI'] & REST).
  exists ra', t0', t1', t2', b0, b1, b2, b3, b4, b5, b6, b7, c2, c3, c4, c5, t3', t4', t5', t6', X', hv', h2', FR', fc', m'.
  split; [exact E|]. split; [exact F0|].
  split; [exists c'; exact (LibRepAP.MemInvAc_closeA _ _ _ _ _ _ _ _ _ _ _ _ _ MI')| exact REST].
Qed.

Section MutI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation ZSA := (z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  #[local] Abbreviation ZKDA := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKIA := (zkillD_inf (amallocD RESV) afreeD).
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).
  (* the serializers' models and the exit kit: any (I1 gives ZArmsModel.ZSD, ZArmsModel.ZSI, ASpMachI3.EKA) *)
  Variable zsd : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zsi : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable ek : mem -> Prop.

  (* the laws of the representation at a fixed header map: one laid lemma each *)
  Local Ltac lawH HA :=
    first [ exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_frame_sA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_beginA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_emptyA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_staticsA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_fa_readyA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_noneA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_someA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_hp_nzA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepA.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full HA))
          | exact (LibRepFullA.lib_lawsAH_full HA)
          | exact (LibRepFullA.lr_fileAH_full HA) ].
  (* the ASan layer's laws at the instance (RA-2: one lemma, A_A27_proof's laws27 form) *)
  Local Ltac lawsI :=
    let L := constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.asan_lawsA_r2_I) in
    first [ exact (AsanLawsA_r2.al_gs_frame _ _ L) | exact (AsanLawsA_r2.al_aci_file _ _ L)
          | exact (AsanLawsA_r2.al_aci_buf _ _ L) | exact (AsanLawsA_r2.al_aci_rseg _ _ L)
          | exact (AsanLawsA_r2.al_aci_bufh _ _ L) | exact (AsanLawsA_r2.al_aci_dslc _ _ L)
          | exact (AsanLawsA_r2.al_aci_errno _ _ L) | exact (AsanLawsA_r2.al_aci_gotstd _ _ L)
          | exact (AsanLawsA_r2.al_aci_stdc _ _ L) | exact (AsanLawsA_r2.al_aci_auxv _ _ L)
          | exact (AsanLawsA_r2.al_aci_ssp _ _ L) ].
  (* the instance's facts that do not name the representation *)
  Local Ltac factI :=
    first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.frame_hb_AI_of _)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA _)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtMemsetArtA.rtms_heapA _)
          | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6aP.vsnprintf_run6a_proof
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanFwrite6a.fwrite_run6a_ok _ _)
          | ASpMachI3.discI ].
  Local Ltac inst HA := first [ lawH HA | lawsI | factI ].

  (** the two destructors at a fixed header map (ASpMachI3's KD_I / KI_I, through A_ksiteL.kill_stmtAH_of_x) *)
  Lemma KD_H : forall HA F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA (LIBH HA) LibRepA.hpA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_DEFLATE_END
      (ZKDA z ds) pv F i d.
  Proof.
    intros HA F d i z ds pv H. eapply A_ksiteL.kill_stmtAH_of_x.
    eapply ZdKillA6.kill_def_A; [inst HA .. | exact H].
  Qed.
  Lemma KI_H : forall HA F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA (LIBH HA) LibRepA.hpA AI GSZ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hclearA.A_INFLATE_END
      (ZKIA z st) pv F i d.
  Proof.
    intros HA F d i z st pv H. eapply A_ksiteL.kill_stmtAH_of_x.
    eapply ZiKillA2.kill_inf_A; [inst HA .. | exact H].
  Qed.

  (** the four sites at a fixed header map *)
  Lemma NOTE_H : forall HA, A_nsiteSo.note_siteAo_stmt (LIBH HA) LibRepA.hpA AI GSZ.
  Proof. intros HA. eapply A_nsiteo.note_siteAo; inst HA. Qed.
  Lemma REPORT_H : forall HA, A_rsiteSo.report_siteAo_stmt (LIBH HA) LibRepA.hpA AI GSZ.
  Proof. intros HA. eapply A_rsiteAo.report_siteAo; first [exact (NOTE_H HA) | inst HA]. Qed.
  Lemma HGET_H : forall HA, A_hgetS.hget_siteA_stmt (LIBH HA) LibRepA.hpA AI GSZ.
  Proof. intros HA. eapply A_hgsiteA.hget_siteA; inst HA. Qed.
  Lemma HPUT_H : forall HA, A_hsiteS.hput_siteA_stmt (LIBH HA) LibRepA.hpA AI GSZ ZKDA ZKIA.
  Proof. intros HA. eapply A_hsiteA.hput_siteA; first [exact (KD_H HA) | exact (KI_H HA) | inst HA]. Qed.

  (* the contract's statement stays folded while the top's hypotheses are given (the twin's finding: eapply
     unfolded arm_stmtA's statement while matching, about 190 s) *)
  Local Opaque ArmStmtAS.arm_stmtAxTS.

  (** (b) arm 27 at every fixed header map; r2: the three inlined-read closes by A_inlrdA at the map *)
  Theorem MUT27_TS_H : forall HA,
    ArmStmtAS.arm_stmtAxTS RESV ZSA ZKDA ZKIA zsd zsi (LIBH HA) LibRepA.hpA AI GSZ ek 27%N.
  Proof.
    ltac2:(KReplay.run1z (kr_t_MutI ()) [] "##2fp%1p'2g0000S10g000NQ10O1pB1000g0010p,2rcp,4RESVg002Gg003WS11g004_S12g005e!sL/O2S13g006lS14!s?$O1g0081g0096O6g00:?Q11Q12Q13Q!sJ+O4g00;L!s@8p,3zsd!s+$ig00<Yg00=mg00?Ag00@Ug00Abf0O5S15g00BnS16g00D=S17!tQ,ENS18p,2ekg00Fjg00H?S19f0O1Q!sV$IXS1:f0O1O3S1;g00K4Q!sF+Q!sA,<g00LF!t#$Q!t/+Q18g00MeS1=!u-+S1>g00O@!sQ5Q!sL0?g00P_!sLC@g00R=!sLAg00S\!sIDU<!sIDV]!sIDX!slEY[g00[Cf0!wG$\W!vm6g00]l!soD_J!sID`i!sIDbHg00d!{;%g00eJ!sC'2g00fd!tu&h8!s/&iN!s/&jb!u/9l7!s>9mL!s>9na!tq&5!s?$!tw0;Q1<Q1>Q1?Q1@O:g0108!sTO1M!sTLOWi202HApB0120o").
Qed.

  (** arm 27 at librepA, the contract's TS form *)
  Theorem MUT27_TS : ArmStmtAS.arm_stmtAxTS RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI GSZ ek 27%N.
  Proof. apply arm_of_HA_TS. exact MUT27_TS_H. Qed.

  (** (c) ROW A_A27's STATEMENT AT THE INSTANCE: with the model's budget and block facts *)
  Theorem MUT27_I : A_A27.A_A27_stmt RESV ZSA ZKDA ZKIA zsd zsi AI GSZ ek.
  Proof.
    unfold A_A27.A_A27_stmt.
    exact (ArmBudAS.arm_stmtAxTSB_of0 RESV ZSA ZKDA ZKIA zsd zsi LIB LibRepA.hpA AI GSZ ek 27%N MUT27_TS
             (BudConcA.bud_keep_mutA RESV zsd zsi) (BlkConcA.blk_keep_mutA RESV zsd zsi)).
  Qed.
End MutI.
