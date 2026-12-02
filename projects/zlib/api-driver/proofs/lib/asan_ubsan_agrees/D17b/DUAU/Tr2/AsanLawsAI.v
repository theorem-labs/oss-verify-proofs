(*                      (                        , owner;                    /          , the            ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanLawsAI.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                           (md5                                 , 0 replay lines): module
   paths D17b.DUA -> D17b.DUAU (24 rewrites), AddrA -> AddrAU (6), DAImg -> DAUImg; REVIEW lines decided by hand: REVIEW-RSEG (l.92 of
   the relabel, aci_rsegI's row img_lo / addr! (seg1_lo + 0x1000)) is written in the AU canonical form [AddrAU.seg0_lo,
   AddrAU.seg0_hi + 0x1000), r14's suggestion and the spelling of the placed AU                    edition 2 (the same value; the
   build checks the row by vm_compute); REVIEW-VOCAB ArmStmtA: its Require is cut (0 uses). REQUIRE CUT (                  ): the
   Require list is cut to the used modules: the 9 D17b modules with 0 references in the DUA text's .glob are dropped: DAUImg (Import),
   ShadowA and StdioFilesA (Import), AsanW AImg and AHeapP, ArmStmtA, RTlsA, D6A FrameFreeOccA, Sp RelroLawsA; D6A GlobRelroHeapA is
   added (below). PROOF CHANGE, statements unchanged: the placed AU                    is edition 2 (                  ), whose
   record has (10) rt_slots_lawA_r2 and (11) gs_spine_lawA_r2 where the DUA record has aci_gotstd / aci_stdc (AU keeps those two in
   Sp/RelroLawsA). So asan_lawsA_r2_I's two constructor goals are closed by D6A/GlobRelroHeapA.rtsl_heapA AI and by img_factsI's
   gs_spine field (ASpMachOf.if_gs_spineA), as in my placed AU AsanLawsAIH (rt_slotsI / gs_spineI). Statements SAME: the About of
   every declaration (all nine are Qed theorems) against the DUA text; their proof terms differ by the AU values. The proofs are
   kernel-checked against the AU image (the cold build). The ASan headers follow. *)
(*                      (claim               ,                     ; statements and plan approved          ; api r2         ,
   ASan pin         , lps         ): D17b/DUA/Tr2/AsanLawsAI.v, a NEW r2 text (no 11-15 base): the RA-2 LAWS bundle
   (Sites/AsanLawsA_r2.asan_lawsA_r2, edition 3         , 13 fields) PROVED at THE instance AI := ASpMachI.AI_I (=
   AInstanceF.AI_of AInstanceF.AHI_free), glob_shzA := GlobShzTopA.glob_shzTopA, so that the composition discharges every
   A arm top's LAWS by asan_lawsA_r2_I. Also heapfkI: the A tops' HEAPFK Section hypothesis at AI_I, word for word.
   Fields (RULING    , one copy: the rows ASpMachI already proves are taken from it):
   - gs_frame, file, buf, dslc, errno, gotstd, stdc, auxv: projections of ASpMachI.img_factsI (ASpMachOf.img_factsA's fields
     are the same statements word for word);
   - rseg, bufh, ssp: rows of ADslRanges.drv_img_ranges (AddrA names, RULING    ), by ASpMachI's aci_row step
     (AInstanceF.AI_of_DRV_CI);
   - stack_free: D6A/SfOcc6a.stack_free_occ6a_5 (my                );
   - fake_flag: fake_flagI from fake_flag_AI_of below, the     port of 11-15 D17b/DUA/FrameFlagA.fake_flag_AI_of (       
     l.43-58; r2's FrameFlagA keeps the law only and cut this theorem), at AHI_free;
   - heapfkI from frame_hb_AI_of below, the     port of 11-15 D17b/DUA/FrameShA.frame_hb_AI_of (        l.107-111; r2's
     FrameShA cut it), at AHI_free.
   - frame_geo_AI_of: the     port of 11-15 FrameShA.frame_geo_AI_of (        l.113-117; r2's FrameShA cut it), which
     ASpMachTac's discJ cites (one home for the cut instance theorems the CMACH texts use,    ).
   The     copies keep their 11-15 names and bodies, over r2's D17b/DUA/Tr2/AsanW paths. No Section hypothesis. Symbol plus
   offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep AFake_arep AInstance AInstanceM AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SfOcc6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA ASpMachOf ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
Import ListNotations.
Open Scope Z_scope.

Module AL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AIF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.

Section AsanLawsAI.
  Context {rc : runConstT}.

  (**     copy of 11-15 FrameFlagA.fake_flag_AI_of (        l.43-58), r2 paths *)
  Theorem fake_flag_AI_of : forall FREE, FrameFlagA.fake_flag_a (AIF.AI_of FREE).
  Proof using rc.
    intros FREE L RNG st LB m c F N H Hin.
    rewrite AIF.AI_of_E in H.
    cbn [AMI.aci AIF.AI_of].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_arep.fake_flag_P _ _ _
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceM.aci_I
             (fun iv Hiv => conj (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceM.aci_lo iv Hiv)
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceM.aci_img iv Hiv))
             L RNG st LB m c F N H Hin) as (X1 & X2 & X3 & X4 & X5 & X6).
    pose proof H as (_ & _ & _ & HFK).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstance.AHI
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARep.ah_fake] in HFK.
    pose proof (AFI.afake_lb L LB m c F N HFK Hin)
      as (_ & _ & _ & _ & FLO & FHI & _ & _ & pos & _ & _ & _ & FR).
    exact (conj X1 (conj X2 (conj X3 (conj X4 (conj X5 (conj X6 (conj FR (conj FLO FHI)))))))).
  Qed.

  (**     copy of 11-15 FrameShA.frame_hb_AI_of (        l.107-111), r2 paths *)
  Theorem frame_hb_AI_of : forall FREE, FrameShA.frame_hb_a (AIF.AI_of FREE).
  Proof using rc.
    intros FREE L RNG st LB m p B n H Hin. rewrite AIF.AI_of_E in H.
    exact (AIF.AHI_hb_fake L RNG st LB m p B n H Hin).
  Qed.

  (**     copy of 11-15 FrameShA.frame_geo_AI_of (        l.113-117), r2 paths; ASpMachTac's discJ cites it here *)
  Theorem frame_geo_AI_of : forall FREE, FrameShA.frame_geo_a (AIF.AI_of FREE).
  Proof using rc.
    intros FREE L RNG st LB m H. rewrite AIF.AI_of_E in H.
    exact (AIF.AHI_fake_geo L RNG st LB m H).
  Qed.

  Local Notation AI := ASpMachI.AI_I.
  Local Notation GSZ := GlobShzTopA.glob_shzTopA.

  (* one drv_img_ranges row covers [P, P + n) (ASpMachI's aci_row; constr arguments: AddrA's names are notations) *)
  Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
    exists (lo, hi); split;
      [ apply AIF.AI_of_DRV_CI;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Lemma aci_rsegI : AL.aci_rseg_lawA_r2 AI.
  Proof using rc. unfold AL.aci_rseg_lawA_r2. aci_row (AddrAU.seg0_lo) (AddrAU.seg0_hi + 0x1000). Qed.
  Lemma aci_bufhI : AL.aci_bufh_lawA_r2 AI.
  Proof using rc. unfold AL.aci_bufh_lawA_r2. aci_row (AddrAU.d_ofl_lock) (addr! (AddrAU.d_stdin__buf + 0x38)). Qed.
  Lemma aci_sspI : AL.aci_ssp_lawA_r2 AI.
  Proof using rc. unfold AL.aci_ssp_lawA_r2. aci_row (AddrAU.d___stack_chk_guard) (addr! (AddrAU.d___stack_chk_guard + 8)). Qed.

  Lemma fake_flagI : FrameFlagA.fake_flag_a AI.
  Proof using rc. exact (fake_flag_AI_of AIF.AHI_free). Qed.

  Theorem asan_lawsA_r2_I : AL.asan_lawsA_r2 AI GSZ.
  Proof using rc.
    pose proof ASpMachI.img_factsI as IF.
    constructor.
    - (* SfOcc6a's Section has {fx : FPState} (a Class with no global instance): if its theorem keeps fx as an argument,
         name the instance PropExec.fx0 (either argument order) *)
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
            | exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fx0 _)
            | exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
                       _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.fx0) ].
    - exact fake_flagI.
    - exact (ASpMachOf.if_gs_frameA _ _ IF).
    - exact (ASpMachOf.if_aci_fileA _ _ IF).
    - exact (ASpMachOf.if_aci_bufA _ _ IF).
    - exact aci_rsegI.
    - exact aci_bufhI.
    - exact (ASpMachOf.if_aci_dslcA _ _ IF).
    - exact (ASpMachOf.if_aci_errnoA _ _ IF).
    - (* AU site record ed.2, field (10) rt_slots_lawA_r2 (the DUA record's aci_gotstd here; AU keeps it in Sp/RelroLawsA):
         as my placed AU AsanLawsAIH.rt_slotsI *)
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.rtsl_heapA AI).
    - (* field (11) gs_spine_lawA_r2 (the DUA record's aci_stdc here): img_factsI's gs_spine field *)
      exact (ASpMachOf.if_gs_spineA _ _ IF).
    - exact (ASpMachOf.if_aci_auxvA _ _ IF).
    - exact aci_sspI.
  Qed.

  (** the A tops' HEAPFK at the instance (                 ;         A24LawsI.heapfk24I) *)
  Lemma heapfkI : forall L RNG st LB m p A n, AMI.AHEAP AI L RNG st LB m ->
    In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AFI.FAKESZ <= A.
  Proof using rc. exact (frame_hb_AI_of AIF.AHI_free). Qed.
End AsanLawsAI.
