(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Step RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmFrameKitSA A_hsiteSA LibRepA.
Import ListNotations.
Local Open Scope Z_scope.
Module LK := ArmLocalKitSA.
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.

Section Frame.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).

  Lemma carry F fb R R' d d' s s' m m' c c' sv W (cl : list cell) :
    length sv = 13%nat -> cells_size cl = 8%nat ->
    LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 cl [Z_to_bv 8 0] ->
    fpA F R' -> MemInvAc LR HP AI (arm_ctxA F fb) R' d' s' m' c' ->
    munch W m m' -> wmono segs m m' -> disjoint_from W (ac_s1 F) 224 ->
    disjoint_from W fb 864 -> disjoint_from W (shadow_of fb) 108 ->
    LK.arm_slotA LR HP AI F fb R' d' s' m' c' sv 320 40 cl [Z_to_bv 8 0].
  Proof.
    intros len size (_ & _ & (lo & mid & frame) & rest & value & shadow)
      footprint inv equal writes stack data sh.
    split; [exact footprint|]. split; [exact inv|]. split.
    - exists lo, mid. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA F fb lo mid sv m m' W len frame equal writes stack).
    - unfold LK.dfk_rest2A in rest |- *. rewrite size in rest |- *.
      destruct rest as (header & (before & left) & (after & right) & shleft & shright).
      assert (within : forall a n, fb <= a -> a+n <= fb+864 -> 0 <= n -> disjoint_from W a n).
      { intros. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.disjoint_from_subA W fb 864); assumption. }
      assert (within_shadow : forall a n, shadow_of fb <= a -> a+n <= shadow_of fb+108 -> 0 <= n -> disjoint_from W a n).
      { intros. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.disjoint_from_subA W (shadow_of fb) 108); assumption. }
      assert (moves : forall a xs, rw_cells segs m a xs -> disjoint_from W a (Z.of_nat (cells_size xs)) ->
        rw_cells segs m' a xs) by (intros; eapply rw_cells_transport; eassumption).
      split.
      + split; [apply (moves _ _ header); change (disjoint_from W fb 24); apply within; lia|].
        split; [exists before; apply (moves _ _ left); change (disjoint_from W (fb+32) 288); apply within; lia|].
        split; [exists after; apply (moves _ _ right); change (disjoint_from W (fb+320+8) 536); apply within; lia|].
        split.
        * apply (moves _ _ shleft). change (disjoint_from W (shadow_of fb) 40). apply within_shadow; lia.
        * apply (moves _ _ shright). change (disjoint_from W (shadow_of fb+40+1) 67). apply within_shadow; lia.
      + split.
        * apply (moves _ _ value). rewrite size. apply within; lia.
        * apply (moves _ _ shadow). change (disjoint_from W (shadow_of fb+40) 1). apply within_shadow; lia.
  Qed.
End Frame.
