(*           (                 , r2 ASan pin         ,           ): relabel_a1 + repath_a1 + declines_a1; one hand
   relabel, by           's                relabel LIT Allocator::ReInitialize + 0x170 -> AddrA.seg1_lo + 0x1000
   (layout; a1_same_addr EQUAL): the R segment's end page, as PenvKeepA.spine_strs_rsegP states it. *)
(*        (J2-W, main() on ASan, r0,           ): penvA's memory half across main's read phase.          's
   PenvKeepA.penvA_m_keepA asks every client image range kept, but main writes read_stage, errno,          's block and
   dsl_alloc_armed (all client ranges) before target_run. Its proof reads only three ranges: the stack-protector guard,
   stdout's buffer with its redzones (shadow) and the R segment (bytes and shadow). penvA_m_keepR is that proof with
   the keeps asked on those ranges only (the text is PenvKeepA's, with the three range premises in place of the client
   ranges). *)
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
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA A_hsiteA PenvKeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section MnPenv.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the three ranges penvA_m reads. r2 (         ,                  ): the read-only range's end is the LAYOUT bound
      seg1_lo + 0x1000 (the 11-15 literal equals the 11-15 seg1_lo + 0x1000, checked by                      ;
      relabel_a1 had taken it for a code offset inside an ASan allocator function); r2's PenvKeepA.spine_strs_rsegP
      states the same bound *)
  Definition pv_bytes (a : Z) : Prop :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard <= a
       < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard + 8)
    \/ (AddrA.img_lo <= a < (AddrA.seg1_lo + 0x1000)).
  Definition pv_shad (a : Z) : Prop :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout <= a
       < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)
    \/ (AddrA.img_lo <= a < (AddrA.seg1_lo + 0x1000)).

  Lemma penvA_m_keepR : forall m m' L RNG st LB0 L' RNG' st' LB',
    (forall a, pv_bytes a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a', pv_shad a' ->
       m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
       /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)) ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Proof.
    intros m m' L RNG st LB0 L' RNG' st' LB' KCI KCS HP HP'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
    intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP') as RTC'.
    (* a shadow byte of a kept range keeps its byte and its writability *)
    assert (KSH : forall lo hi s0,
              ((OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout
                  <= 8 * (lo / 8)
                /\ hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout)
               \/ (AddrA.img_lo <= 8 * (lo / 8) /\ hi <= (AddrA.seg1_lo + 0x1000))) ->
              0 <= lo -> lo < hi ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad lo <= s0
                <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (hi - 1) ->
              m' (Mem.wa s0) = m (Mem.wa s0) /\ (wview psegs m (Mem.wa s0) <> None -> wview psegs m' (Mem.wa s0) <> None)).
    { intros lo hi s0 HR L0 LH Hs.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in Hs.
      rewrite !Z.shiftr_div_pow2 in Hs by lia. change (2 ^ 3) with 8 in Hs.
      assert (E : shadow_of (8 * (s0 - 2147450880)) = s0).
      { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (8 * (s0 - 2147450880)) with ((s0 - 2147450880) * 8) by ring. rewrite Z.div_mul by lia. lia. }
      rewrite <- E. apply KCS. unfold pv_shad.
      destruct HR as [HR|HR]; [left| right]; Z.div_mod_to_equations; lia. }
    split; [exact (PenvKeepA.artcells_ashenvP _ RTC')|].
    split.
    { exists can. split.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S1|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp in Ha.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' a),
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP a)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI; lia).
        reflexivity.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteA.rw_cells_agreeA; [exact S2|]. intros a Ha.
        cbn [cells_size csize Nat.add] in Ha.
        apply (proj1 (KCI a ltac:(left; lia))). }
    split.
    { split; [| exact LT]. destruct SH as (U & H64 & WR & AB).
      set (RB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout) in *.
      assert (RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo RB <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo RB
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo RB < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi RB
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi RB <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi RB
                   /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo RB
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo RB mod 8 = 0
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi RB mod 8 = 0)
        by (unfold RB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout; cbn; lia).
      split; [| split; [exact H64| split; [| exact AB]]].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
        apply (proj1 (KSH (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_lo RB)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_hi RB) s0
                        ltac:(left; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Hs)).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.wr_at_keepA; [exact WR|]. intros x Hx.
        assert (Hx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo RB)
                      <= x <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi RB - 1)).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
        destruct (KSH (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo RB)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi RB) x
                    ltac:(left; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) Hx') as [E W].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
    pose proof PenvKeepA.spine_strs_rsegP as SB.
    apply Forall_forall. intros [a str] Hp.
    pose proof (proj1 (Forall_forall _ _) STRS _ Hp) as (B & FB & A1 & A2 & U & AW).
    pose proof (proj1 (Forall_forall _ _) SB _ Hp) as (R1 & R2). cbn [fst snd] in *.
    split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact B|]. intros i Hi.
      rewrite length_app in Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb in Hi.
      rewrite length_map in Hi. cbn [length] in Hi. unfold zlength in R2.
      destruct (KCI (a + Z.of_nat i) ltac:(right; lia)) as [E _].
      unfold mrd. rewrite E. reflexivity.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_agree; [exact U|]. intros s0 Hs.
      apply (proj1 (KSH a (a + zlength str + 1) s0
                      ltac:(right; unfold zlength in *; Z.div_mod_to_equations; lia)
                      ltac:(lia) ltac:(unfold zlength in *; lia) Hs)).
    - destruct AW as (AR & AN & RLO & RHI & W1 & W2 & W3 & W4 & SW). split; [exact AR|]. split; [exact AN|].
      exists (64 * (a / 64)), (64 * ((a + (zlength str + 1) + 63) / 64)).
      assert (Wb : RLO <= 64 * (a / 64) /\ 64 * ((a + (zlength str + 1) + 63) / 64) <= RHI) by (Z.div_mod_to_equations; lia).
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      unfold shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wr_at in *. destruct SW as (Sw0 & Sw1 & Sw2).
      unfold zlength in *.
      assert (WIN : shadow_of RLO <= shadow_of (64 * (a / 64))
                    /\ shadow_of (64 * (a / 64))
                       + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                       <= shadow_of RLO + Z.of_nat (nshz RLO (RHI - RLO))
                    /\ AddrA.img_lo <= 8 * (shadow_of (64 * (a / 64)) - 2147450880)
                    /\ 8 * (shadow_of (64 * (a / 64))
                            + Z.of_nat (nshz (64 * (a / 64)) (64 * ((a + (Z.of_nat (length str) + 1) + 63) / 64) - 64 * (a / 64)))
                            - 2147450880) <= (AddrA.seg1_lo + 0x1000)).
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
