(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Step Cells Mem Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ShadowWrA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Contract := CompressClientStmtAU.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation segs := psegsAUS.

Section Slot.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Lemma length_slice F fb R d s m c sv cap :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) ->
    LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 [C8 (Z_to_bv 64 cap)] [Z_to_bv 8 0] ->
    Contract.slice_okSAE R m (fb+320) 8.
  Proof.
    intros block (fp & inv & frame & rest & value & cleared).
    pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
    destruct (LK.arm_slot_numA fb block) as (low & high & shadow_low & shadow_high).
    assert (span : LK.slot_okA 320 8 40 8) by (vm_compute; intuition congruence).
    destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 320 8 40 8 span fp inv) as [data sh].
    destruct rest as (_ & _ & _ & _ & tail).
    destruct cleared as [[_ zero] one]. cbn [map cells_bytes cbytes] in zero. rewrite app_nil_r in zero.
    change (wr_at segs m (shadow_of fb+40) 1) in one.
    destruct tail as [_ right]. change (wr_at segs m (shadow_of fb+40+1) 67) in right.
    assert (writable : wr_at segs m (shadow_of fb+40) 8).
    { destruct one as (lo & hi & first). destruct right as (_ & hi' & last).
      split; [exact lo|]. split; [lia|]. intros i range. destruct (Z.eq_dec i 0) as [->|nonzero].
      - apply first. lia.
      - replace (shadow_of fb+40+i) with (shadow_of fb+40+1+(i-1)) by lia. apply last. lia. }
    assert (shadow : forall x, fb+320 <= x < fb+328 -> shadow_of x = shadow_of fb+40).
    { intros. rewrite !shadow_of_div. clear - aligned H. Z.div_mod_to_equations; lia. }
    unfold Contract.slice_okSAE. intros p n begin finish positive.
    assert (start64 : 64*(p/64) = fb+320) by (clear - aligned begin finish positive; Z.div_mod_to_equations; lia).
    assert (end64 : 64*((p+n+63)/64) = fb+384) by (clear - aligned begin finish positive; Z.div_mod_to_equations; lia).
    split.
    - exists 0. split; [left; reflexivity|]. unfold shz_bytes.
      assert (narrow : nshz p n = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
        replace ((p+n-1)/8 - p/8 + 1) with 1 by (clear - aligned begin finish positive; Z.div_mod_to_equations; lia).
        reflexivity. }
      rewrite narrow. cbn [Nat.pred repeat app]. rewrite shadow by lia. exact zero.
    - split.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
        split; [unfold amem_rng; destruct block as [[lo hi]|[lo hi]];[left|right];unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, SHB, HIGHMEM_LO in *;lia|]. split; [lia|].
        exists (fb+320),(fb+384). split; [clear - aligned; Z.div_mod_to_equations; lia|].
        split; [clear - aligned; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [lia|].
        unfold shw. replace (fb+384-(fb+320)) with 64 by lia.
        rewrite nshz_val by lia. rewrite shadow by lia.
        replace ((fb+320+64-1)/8 - (fb+320)/8 + 1) with 8 by (clear - aligned; Z.div_mod_to_equations; lia).
        exact writable.
      + split.
        * eapply (rng_sub R (fb+320) 8); [exact data|lia|lia].
        * unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
          rewrite start64, end64. unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite !Z.shiftr_div_pow2 by lia.
          rewrite shadow_of_div in sh. unfold SHB in sh.
          change (2^3) with 8.
          replace (2147450880 + (fb+320)/8) with (fb/8+2147450880+40) by (Z.div_mod_to_equations; lia).
          replace (2147450880 + (fb+384)/8 - (fb/8+2147450880+40)) with 8 by (Z.div_mod_to_equations; lia).
          exact sh.
  Qed.
End Slot.
