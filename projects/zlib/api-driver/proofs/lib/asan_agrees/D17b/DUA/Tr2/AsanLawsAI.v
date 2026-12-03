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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AImg AMalloc_iface AFake_iface ADslRanges.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ARep AFake_arep AHeapP AInstance AInstanceM AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA FrameShA ArmStmtA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameFreeOccA SfOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA GlobShzTopA ASpMachOf ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
Import ListNotations.
Open Scope Z_scope.

Module AL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.
Module AMI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.
Module AIF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.
Module AFI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.

Section AsanLawsAI.
  Context {rc : runConstT}.

  (**     copy of 11-15 FrameFlagA.fake_flag_AI_of (        l.43-58), r2 paths *)
  Theorem fake_flag_AI_of : forall FREE, FrameFlagA.fake_flag_a (AIF.AI_of FREE).
  Proof using rc.
    intros FREE L RNG st LB m c F N H Hin.
    rewrite AIF.AI_of_E in H.
    cbn [AMI.aci AIF.AI_of].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_arep.fake_flag_P _ _ _
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceM.aci_I
             (fun iv Hiv => conj (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceM.aci_lo iv Hiv)
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceM.aci_img iv Hiv))
             L RNG st LB m c F N H Hin) as (X1 & X2 & X3 & X4 & X5 & X6).
    pose proof H as (_ & _ & _ & HFK).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstance.AHI
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARep.ah_fake] in HFK.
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
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
        repeat (first [left; reflexivity | right])
      | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].

  Lemma aci_rsegI : AL.aci_rseg_lawA_r2 AI.
  Proof using rc. unfold AL.aci_rseg_lawA_r2. aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000)). Qed.
  Lemma aci_bufhI : AL.aci_bufh_lawA_r2 AI.
  Proof using rc. unfold AL.aci_bufh_lawA_r2. aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)). Qed.
  Lemma aci_sspI : AL.aci_ssp_lawA_r2 AI.
  Proof using rc. unfold AL.aci_ssp_lawA_r2. aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8)). Qed.

  Lemma fake_flagI : FrameFlagA.fake_flag_a AI.
  Proof using rc. exact (fake_flag_AI_of AIF.AHI_free). Qed.

  Theorem asan_lawsA_r2_I : AL.asan_lawsA_r2 AI GSZ.
  Proof using rc.
    pose proof ASpMachI.img_factsI as IF.
    constructor.
    - (* SfOcc6a's Section has {fx : FPState} (a Class with no global instance): if its theorem keeps fx as an argument,
         name the instance PropExec.fx0 (either argument order) *)
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
            | exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.fx0 _)
            | exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
                       _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.fx0) ].
    - exact fake_flagI.
    - exact (ASpMachOf.if_gs_frameA _ _ IF).
    - exact (ASpMachOf.if_aci_fileA _ _ IF).
    - exact (ASpMachOf.if_aci_bufA _ _ IF).
    - exact aci_rsegI.
    - exact aci_bufhI.
    - exact (ASpMachOf.if_aci_dslcA _ _ IF).
    - exact (ASpMachOf.if_aci_errnoA _ _ IF).
    - exact (ASpMachOf.if_aci_gotstdA _ _ IF).
    - exact (ASpMachOf.if_aci_stdcA _ _ IF).
    - exact (ASpMachOf.if_aci_auxvA _ _ IF).
    - exact aci_sspI.
  Qed.

  (** the A tops' HEAPFK at the instance (                 ;         A24LawsI.heapfk24I) *)
  Lemma heapfkI : forall L RNG st LB m p A n, AMI.AHEAP AI L RNG st LB m ->
    In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AFI.FAKESZ <= A.
  Proof using rc. exact (frame_hb_AI_of AIF.AHI_free). Qed.
End AsanLawsAI.
