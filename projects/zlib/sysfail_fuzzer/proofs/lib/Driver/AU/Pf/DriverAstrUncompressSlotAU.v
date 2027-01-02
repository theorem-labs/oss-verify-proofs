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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module Contract := ZcStmtSAE.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation segs := psegsAUS.

Section Slot.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  Lemma length_slice : forall RNG (m : mem) FB o k,
    FB mod 64 = 0 -> amem_rng FB 1024 -> (o = 352 /\ k = 44) \/ (o = 384 /\ k = 48) ->
    u8ro segs m (shadow_of FB + k) [Z_to_bv 8 0] ->
    wr_at segs m (shadow_of FB + 40) 16 ->
    rng RNG (FB + o) 8 -> rng RNG (shadow_of FB + 40) 16 ->
    Contract.slice_okSAE RNG m (FB + o) 8.
  Proof.
    intros RNG m FB o k F32 AMB OK U4 MAP RD RS. unfold Contract.slice_okSAE.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 1024 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + k)
      by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47 OK; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 0. split.
      + unfold shz_last_ok. left. reflexivity.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32 OK; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U4.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + o) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB + o - 32 <= R <= FB + o /\ R mod 64 = 0)
        by (subst R; clear - F32 F47 OK; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of FB + 40 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 56)
        by (rewrite !shadow_of_div; clear - RB F32 F47 OK; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with segs.
      assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
        by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi.
      destruct MAP as (_ & _ & writes). replace (shadow_of R+i) with (shadow_of FB+40+(shadow_of R+i-(shadow_of FB+40))) by lia. apply writes. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47 OK; Z.div_mod_to_equations; lia.
  Qed.


  Lemma both F fb R d s m c sv cl (sbs : list byte) :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) ->
    LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl sbs ->
    rw_cells segs m (shadow_of fb+44) [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m (shadow_of fb+48) [C1 (Z_to_bv 8 0)] ->
    length sbs = 5%nat ->
    Contract.slice_okSAE R m (fb+352) 8 /\ Contract.slice_okSAE R m (fb+384) 8.
  Proof.
    intros block (fp & inv & frame & rest & values & shadow) ds ss count. rewrite count in rest.
    pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block) as (_ & bottom & _ & top).
    assert (band : amem_rng fb 1024).
    { unfold amem_rng. destruct block as [[lo hi]|[lo hi]]; [left|right];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, SHB, HIGHMEM_LO in *; lia. }
    destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 352 8 40 16
      ltac:(vm_compute; intuition congruence) fp inv) as [data window].
    destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 384 8 40 16
      ltac:(vm_compute; intuition congruence) fp inv) as [data' _].
    destruct rest as (_ & _ & _ & [_ prefix] & [_ suffix]).
    destruct shadow as [_ inner].
    change (wr_at segs m (shadow_of fb) 44) in prefix.
    rewrite LK.cells_size_mapC1bLK, count in inner. change (wr_at segs m (shadow_of fb+44) 5) in inner.
    change (wr_at segs m (shadow_of fb+44+5) 59) in suffix.
    assert (access : wr_at segs m (shadow_of fb+40) 16).
    { destruct prefix as (low & _ & left). destruct inner as (_ & _ & mid). destruct suffix as (_ & high & right).
      split; [lia|]. split; [lia|]. intros i bound.
      destruct (Z_lt_dec i 4) as [before|after].
      - replace (shadow_of fb+40+i) with (shadow_of fb+(40+i)) by lia. apply left. lia.
      - destruct (Z_lt_dec i 9) as [inside|beyond].
        + replace (shadow_of fb+40+i) with (shadow_of fb+44+(i-4)) by lia. apply mid. lia.
        + replace (shadow_of fb+40+i) with (shadow_of fb+44+5+(i-9)) by lia. apply right. lia. }
    destruct ds as [[_ dbyte] _]. destruct ss as [[_ sbyte] _].
    cbn [cells_bytes cbytes] in dbyte, sbyte. rewrite !app_nil_r in dbyte,sbyte.
    split; [eapply (length_slice R m fb 352 44)|eapply (length_slice R m fb 384 48)];
      first [assumption|left;split;reflexivity|right;split;reflexivity].
  Qed.
End Slot.
