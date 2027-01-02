(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmKeepKitSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PenvKeepAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section MnPenv.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

  

  Definition pv_bytes (a : Z) : Prop :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard <= a
       < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard + 8)
    \/ (AddrAUS.img_lo <= a < (AddrAUS.seg1_lo + 0x1000)).
  Definition pv_shad (a : Z) : Prop :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout <= a
       < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)
    \/ (AddrAUS.img_lo <= a < (AddrAUS.seg1_lo + 0x1000)).

  Lemma penvA_m_keepR : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, pv_bytes a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
    (forall a', pv_shad a' ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a')) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a')) <> None)) ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KCI KCS HP HP'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
     
    assert (KSH : forall lo hi s0,
              ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout
                  <= 8 * (lo / 8)
                /\ hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)
               \/ (AddrAUS.img_lo <= 8 * (lo / 8) /\ hi <= (AddrAUS.seg1_lo + 0x1000))) ->
              0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegsAUS m (Mem.wa s0) <> None -> wview psegsAUS m' (Mem.wa s0) <> None)).
    { intros lo hi s0 HR L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. unfold pv_shad.
      destruct HR as [HR|HR]; [left| right]; Z.div_mod_to_equations; lia. }
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepAS.artcells_ashenvP _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKitSA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        apply (proj1 (KCI a ltac:(left; lia))). }
    split.
    { split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      set (RB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout) in *.
      assert (RV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo RB <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_lo RB
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_lo RB < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_hi RB
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_hi RB <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi RB
                   /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo RB
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo RB mod 8 = 0
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi RB mod 8 = 0)
        by (unfold RB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout; cbn; repeat split;
            first [apply Z.leb_le; reflexivity | apply Z.ltb_lt; reflexivity | reflexivity]).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_lo RB)
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_hi RB) s0
                        ltac:(left; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.wr_at_keepA; [exact WR|]. intros x Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo RB)
                      <= x <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi RB - 1)).
        { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
        destruct (KSH (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo RB)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi RB) x
                    ltac:(left; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Hx') as [E W].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepAS.spine_strs_rsegP as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KCI (a + Z.of_nat i) ltac:(right; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(right; unfold zlength in *; Z.div_mod_to_equations; lia)
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrAUS.img_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrAUS.seg1_lo + 0x1000)).
      { unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      destruct WIN as (WN1 & WN2 & WN3 & WN4).
      split; [lia|]. split; [lia|]. intros i Hi.
      assert (E : shadow_of (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) = shadow_of (64 * (a / 64)) + i).
      { unfold shadow_of at 1. unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) with ((shadow_of (64 * (a / 64)) + i - 2147450880) * 8) by ring.
        rewrite Z.div_mul by lia. lia. }
      destruct (KCS (8 * (shadow_of (64 * (a / 64)) + i - 2147450880)) ltac:(right; lia)) as [_ W1'].
      rewrite E in W1'. apply W1'.
      replace (shadow_of (64 * (a / 64)) + i) with (shadow_of RLO + (shadow_of (64 * (a / 64)) + i - shadow_of RLO)) by ring.
      apply Sw2. lia.
  Qed.
End MnPenv.
