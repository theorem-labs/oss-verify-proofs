(*                      (                        ; the            ;                   ): D17b/DUAU/Tr2/AsanLawsAIH.v = the AU
   twin of          's ASan                            (            , placed l0bo), the INTERIM ("H") edition of the closed
   AsanLawsAI: the AU LAWS bundle Sites.AsanLawsA_r2.asan_lawsA_r2 (AU, 55cbeabf) at the instance, a LIBRARY text, while the
   AU AInstance tier (AsanW AInstance / AInstanceF / AInstanceM, D6A SfOcc6a) is unplaced. NOTHING BUILT OVER AN H EDITION
   COUNTS AS A DONE ROW OR A PASS; when that tier lands, the closed AsanLawsAI replaces it and every importer re-points.
   Made by            's               from the ASan text, then by hand for the AU record (its fields (10) RTSL and (11)
   GS_SPINE; ACI_GOTSTD / ACI_STDC are not fields, they come from               ) and for the AU homes now placed.
   STAND-INS (Section items; each closes at the instance):
   - AI_I (Variable; closed: AInstanceF.AI_of AInstanceF.AHI_free) and aci_I_eq (Hypothesis; closed: reflexivity);
   - SFREE_I : FrameFreeOccA.stack_free_occ6a (AHEAP AI_I) 5 (closed: AU D6A/SfOcc6a.stack_free_occ6a_5);
   - FFLAG_I : FrameFlagA.fake_flag_a AI_I (closed: the AInstanceF fact);
   - HBFK_I : a live heap block lies apart from the fake region at AI_I (closed: ARepExt.AHEAP_P_hb_fake at AHI_free;
     the ASan text states it as FrameShA.frame_hb_a, which has no AU module: here in its unfolded HEAPFK form).
   CLOSED from placed AU texts: (3) GS_FRAME and (11) GS_SPINE at glob_shzTopA =                            
   (gs_frameTopA, gs_spineTopA); (10) RTSL by D6A/GlobRelroHeapA.rtsl_heapA; (4) - (9), (12), (13) the client image rows of
   AsanW/ADslRanges.drv_img_ranges (        ) through aci_I_eq, by AddrAU name (RULING    ); ACI_GOTSTD / ACI_STDC by
   Sp/RelroCellsA (gotstdI / stdcI). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA ShadowWrA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA ArmStmtA RTlsA SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameFreeOccA GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA RelroLawsA RelroCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Module AL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module ADR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module GT := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.

Section AsanLawsAIH.
  Context {rc : runConstT}.
  Variable AI_I : AMI.AMallocIface.
  Hypothesis aci_I_eq : AMI.aci AI_I = ADR.drv_img_ranges.
  Hypothesis SFREE_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameFreeOccA.stack_free_occ6a (AMI.AHEAP AI_I) 5.
  Hypothesis FFLAG_I : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI_I.
  Hypothesis HBFK_I : forall L RNG st LB m p A n, AMI.AHEAP AI_I L RNG st LB m ->
    In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AFI.FAKESZ <= A.

  (* one drv_img_ranges row covers [P, P + n) (closed text: AInstanceF.AI_of_DRV_CI; here aci_I_eq) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ rewrite aci_I_eq; unfold ADR.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Lemma aci_fileI : AL.aci_file_lawA_r2 AI_I.
  Proof. unfold AL.aci_file_lawA_r2. aci_row (AddrAU.d___stderr_FILE) (addr! (AddrAU.d___stdin_used + 8)). Qed.
  Lemma aci_bufI : AL.aci_buf_lawA_r2 AI_I.
  Proof. unfold AL.aci_buf_lawA_r2. aci_row (AddrAU.d_ofl_lock) (addr! (AddrAU.d_stdin__buf + 0x38)). Qed.
  Lemma aci_rsegI : AL.aci_rseg_lawA_r2 AI_I.
  Proof. unfold AL.aci_rseg_lawA_r2. aci_row (AddrAU.seg0_lo) (AddrAU.seg0_hi + 0x1000). Qed.
  Lemma aci_bufhI : AL.aci_bufh_lawA_r2 AI_I.
  Proof. unfold AL.aci_bufh_lawA_r2. aci_row (AddrAU.d_ofl_lock) (addr! (AddrAU.d_stdin__buf + 0x38)). Qed.
  Lemma aci_dslcI : AL.aci_dslc_lawA_r2 AI_I.
  Proof.
    unfold AL.aci_dslc_lawA_r2.
    aci_row (addr! (AddrAU.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrAU.d__ZZ8logDWARFE3log + 2)).
  Qed.
  Lemma aci_errnoI : AL.aci_errno_lawA_r2 AI_I.
  Proof. unfold AL.aci_errno_lawA_r2. aci_row (addr! (AddrAU.d_builtin_tls + 0x20)) (addr! (AddrAU.d_builtin_tls + 0x28)). Qed.
  Lemma aci_auxvI : AL.aci_auxv_lawA_r2 AI_I.
  Proof. unfold AL.aci_auxv_lawA_r2. aci_row (AddrAU.d___libc) (addr! (AddrAU.d___libc + 0x10)). Qed.
  Lemma aci_sspI : AL.aci_ssp_lawA_r2 AI_I.
  Proof. unfold AL.aci_ssp_lawA_r2. aci_row (AddrAU.d___stack_chk_guard) (addr! (AddrAU.d___stack_chk_guard + 8)). Qed.

  Lemma fake_flagI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI_I.
  Proof. exact FFLAG_I. Qed.

  Lemma gs_frameI : AL.gs_frame_lawA_r2 AI_I GT.glob_shzTopA.
  Proof. unfold AL.gs_frame_lawA_r2. exact (GT.gs_frameTopA AI_I aci_I_eq). Qed.

  Lemma gs_spineI : AL.gs_spine_lawA_r2 GT.glob_shzTopA.
  Proof. unfold AL.gs_spine_lawA_r2. exact GT.gs_spineTopA. Qed.

  Lemma rt_slotsI : AL.rt_slots_lawA_r2 AI_I.
  Proof. unfold AL.rt_slots_lawA_r2. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.rtsl_heapA AI_I). Qed.

  Theorem asan_lawsA_r2_I : AL.asan_lawsA_r2 AI_I GT.glob_shzTopA.
  Proof.
    constructor.
    - exact SFREE_I.
    - exact fake_flagI.
    - exact gs_frameI.
    - exact aci_fileI.
    - exact aci_bufI.
    - exact aci_rsegI.
    - exact aci_bufhI.
    - exact aci_dslcI.
    - exact aci_errnoI.
    - exact rt_slotsI.
    - exact gs_spineI.
    - exact aci_auxvI.
    - exact aci_sspI.
  Qed.

  (** the separate image laws (not fields): Sp/RelroCellsA *)
  Lemma gotstdI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok. Qed.
  Lemma stdcI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok. Qed.

  (** the tops' HEAPFK at the instance (         's heapfkI; my CALL site proof's HEAPFK) *)
  Lemma heapfkI : forall L RNG st LB m p A n, AMI.AHEAP AI_I L RNG st LB m ->
    In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AFI.FAKESZ <= A.
  Proof. exact HBFK_I. Qed.
End AsanLawsAIH.
