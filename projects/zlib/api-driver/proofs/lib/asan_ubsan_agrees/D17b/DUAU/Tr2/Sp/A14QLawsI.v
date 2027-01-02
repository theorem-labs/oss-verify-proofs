(*                        (claim             ,                     ;                      ;                        (a)): EDITION 1 of
   D17b/DUAU/Tr2/Sp/A14QLawsI.v. PROVISIONAL (      over     byte copies of published, unplaced AU texts, listed in the INDEX row).
   ROW 14's two instance facts for ASpMachI4b (owner             ), the AU r2 role of the A side's DUA Sp/ArmLawsHQA LVM_I /
   NSITE_Q_I, at THE instance (ASpMachI.AI_I, GlobShzTopA.glob_shzTopA, the four reps of LibRepA.librepA):
   - LVM_I : the librepAx model-frame law (AU_A14_proof's Section hypothesis LVM), A's proof word for word:
     LibRepA.ll_vmA of LibRepFullA.lib_lawsAH_full HA.
   - NSITEQ_I : forall HA q, Sites.note_siteA_r2.note_siteA_r2_stmt (AU_A14_proof.librepQA SD SI TR TF HA q) hpA AI GSZ
     (AU_A14_proof's Section hypothesis NSITE_Q), by the placed                           at librep := librepQA: its frame law
     librepQA_frameI and VM law librepQA_vmI are A's ATopKitA.librepQA_frameA / librepQA_vmA (DUA l.211-246) ported to the AU
     names at the instance (AU_A14_proof.librepQA has A's body); its image / callee laws by the placed or     facts.
   No Section hypothesis; no stub. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtMemsetArtA GlobRelroHeapA AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI RelroCellsA A_hsiteA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 note_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A14_proof.
(* the     facts (published, unplaced) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AsanLawsAI FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SmOcc6a CalleeSnp6aP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
  zt zobj).
#[local] Abbreviation SD := ZdRepA.srep_defA.
#[local] Abbreviation SI := ZiRepA.srep_infA.
#[local] Abbreviation TR := ZtRepA.trepA.
#[local] Abbreviation TF := ZtRepA.tfpA.
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.

Section A14QLawsI.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  (** LVM: the model-frame law at a fixed header map (A's ArmLawsHQA.LVM_I, l.109-112) *)
  Lemma LVM_I : forall HA m (d d' : DS) ps LA LBL, LibRepA.librepAx SD SI TR TF m d ps LA LBL HA ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    LibRepA.librepAx SD SI TR TF m d' ps LA LBL HA.
  Proof using. intros HA. exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA)). Qed.

  (** librepQA's frame law at the instance (A's ATopKitA.librepQA_frameA, its LRH premise discharged by the pinned
      library's frame law LibRepA.ll_frameA of LibRepFullA.lib_lawsAH_full HA) *)
  Lemma librepQA_frameI : forall HA q m m' d ps LA LBL, AU_A14_proof.librepQA SD SI TR TF HA q m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> AU_A14_proof.librepQA SD SI TR TF HA q m' d ps LA LBL.
  Proof using.
    intros HA q m m' d ps LA LBL (LR & Q0 & QH & C48 & S48 & (b & Hb & B1 & B2)) K AB.
    split; [exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full HA) m m' d ps LA LBL LR K AB)|].
    split; [exact Q0|]. split; [exact QH|].
    split.
    { eapply A_hsiteA.rw_cells_agreeA; [exact C48|]. intros a Ha. cbn in Ha.
      refine (proj1 (K a _ _)); [lia| right; left; exists b; split; [exact Hb| lia]]. }
    split.
    { eapply A_zallocA.bytes_at_keep; [exact S48|]. intros i Hi. cbn in Hi. destruct i as [|i]; [| lia].
      rewrite Z.add_0_r. unfold Mem.mrd.
      assert (SR : 0 <= shadow_of (q + 48) < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
      assert (KS : m' (Mem.wa (shadow_of (q + 48))) = m (Mem.wa (shadow_of (q + 48)))).
      { refine (proj1 (K (shadow_of (q + 48)) SR _)).
        right; right; right. exists (q + 48). split; [right; exists b; split; [exact Hb| lia]| reflexivity]. }
      rewrite KS. reflexivity. }
    exists b. split; [exact Hb|]. split; lia.
  Qed.

  (** librepQA's VM law (A's ATopKitA.librepQA_vmA, with LVM_I) *)
  Lemma librepQA_vmI : forall HA q m (d d' : DS) ps LA LBL, AU_A14_proof.librepQA SD SI TR TF HA q m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
    AU_A14_proof.librepQA SD SI TR TF HA q m d' ps LA LBL.
  Proof using.
    intros HA q m d d' ps LA LBL (LR & REST) EH ET EB EA. split; [| exact REST].
    exact (LVM_I HA m d d' ps LA LBL LR EH ET EB EA).
  Qed.

  (** NSITE_Q at THE instance: the placed AU note site proof at librep := librepQA, premise by premise (    ) *)
  Lemma NSITEQ_I : forall HA q,
    note_siteA_r2.note_siteA_r2_stmt (AU_A14_proof.librepQA SD SI TR TF HA q) LibRepA.hpA AI GSZ.
  Proof using rc.
    intros HA q. eapply note_siteA_r2_proof.note_siteA_r2_proof.
    1: exact (librepQA_frameI HA q).
    1: exact (librepQA_vmI HA q).
    all: first [ exact AsanLawsAI.asan_lawsA_r2_I
               | exact RelroCellsA.got_std_lawA_ok | exact RelroCellsA.stdc_lawA_ok
               | exact (GlobRelroHeapA.stdout_sho_heapA AI)
               | exact FrameRelA.fake_release_AHI
               | exact (RtMemsetArtA.rtms_heapA AI)
               | exact SmOcc6a.stack_malloc_occ6a_0 | exact SmOcc6a.stack_malloc_occ6a_3
               | exact CalleeSnp6aP.vsnprintf_run6a_proof
               | exact (AsanFwrite6a.fwrite_run6a_ok _ _) ].
  Qed.
End A14QLawsI.
