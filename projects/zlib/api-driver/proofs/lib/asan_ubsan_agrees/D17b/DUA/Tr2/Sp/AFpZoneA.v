(*         (the release path,                     ;           FIT       ; r0 NEW): an action's footprint fpA (ArmStmtA)
   across AFpZone.fpk, the relation every post above a free gives. Each of fpA's ranges lies apart from the
   secondary-chunk zone's shadow: the stack above ATOP, the image below AIMG_HI, the fake region (client memory) and its
   shadow, the dtls page (client memory), and target_run's frame with V inside the fake region. The last two come from
   the heap at the new footprint (AMalloc_iface.AI_zone: the fake blocks lie in the fake region). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase ALayout AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma shadow_of_shad : forall x, shadow_of x = shad x.
Proof. intros x. unfold shadow_of, shad, SHB, ASHOFF. lia. Qed.

Section FpZoneA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** fpA across fpk, given a heap over the context's fake frames. r2: the heap at ANY footprint and state: AI_zone's
      facts (the dtls page, the fake frames' places) do not read it, so an entry-time heap fact serves *)
  Lemma fpA_fpk : forall F R R' Rx st LB m,
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) Rx st (LB ++ ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R -> fpA F R'.
  Proof.
    intros F R R' Rx st LB m AOK HA FK (P1 & P2 & P3 & P4 & (Q1 & Q2 & Q3) & P6 & P7 & P8 & P9).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA) as (DT & FKZ).
    destruct AOK as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & (c & S11 & S11') & S12 & S13 & S14 & S15 & S16
                     & S17).
    assert (INF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) (ac_fr F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (LB ++ ac_fk F))
      by (apply in_or_app; right; exact S11).
    destruct (FKZ _ _ _ INF) as (Z1 & Z2 & Z3).
    pose proof (S10 _ S11) as FB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    assert (FAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) mod 8 = 0).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake. apply Z.mod_divide; [lia|].
      exists (512 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_V (ac_L F) 406%nat). ring. }
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    assert (M : forall lo n, rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) lo n ->
                             rng R' lo n)
      by (intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; eassumption).
    refine (conj _ (conj _ (conj _ (conj _ (conj (conj _ (conj _ _)) (conj _ (conj _ (conj _ _)))))))).
    - apply M; [exact P1| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop; lia].
    - apply M; [exact P2|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_hi. rewrite shadow_of_shad.
      unfold shad. apply Z.add_le_mono_l. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.shr3_mono. lia.
    - apply M; [exact P3|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_img.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI. lia.
    - apply M; [exact P4|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_low. rewrite !shadow_of_shad.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI.
      (* zlib 1.4,         AddrA.img_hi ([a1115]) is below ABase.AIMG_HI ([a1115]) now, so the two shadow ends are
         two terms: compare them by shr3_mono (at 1.3.1 they were one term and lia closed it).
         r2 (         ): ABase.AIMG_HI := AddrA.img_hi again; the 11-15 literals of this line are the symbol now *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.shr3_mono
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.AddrA.img_hi OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.AddrA.img_hi
                    ltac:(lia)) as SM14.
      unfold shad in *. lia.
    - apply M; [exact Q1| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk; exact S9].
    - apply M; [exact Q2|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; [lia|].
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.shad_end_le _ _).
    - apply M; [exact Q3| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_sclr; exact DT].
    - apply M; [exact P6|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk.
      unfold V_A, A_V_OFF, A_V_SIZE.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_sub; [exact FB| lia| lia].
    - apply M; [exact P7|]. unfold V_A, A_V_OFF, A_V_SIZE.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; rewrite ?shadow_of_shad.
      + unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + unfold nshz. rewrite Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                          Z.div_mod_to_equations; lia).
        unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - apply M; [exact P8|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_sub; [exact S9| lia| lia].
    - apply M; [exact P9|]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; rewrite ?shadow_of_shad;
        unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Lemma fpA_fpk_ok : forall F R R' Rx st LB m,
    actx_okA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) Rx st (LB ++ ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R -> fpA F R'.
  Proof. intros F R R' Rx st LB m AOK. exact (fpA_fpk F R R' Rx st LB m (actx_okA_site F AOK)). Qed.

  (** r2: the same, with the heap taken from MemInvA / MemInvAc at the new footprint (an arm's or the spine's MINV) *)
  Lemma fpA_fpk_minvc : forall librep hp glob_shzA F R R' Rx d s m c,
    actx_siteA F -> MemInvAc librep hp AI glob_shzA F Rx d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R -> fpA F R'.
  Proof.
    intros librep hp glob_shzA F R R' Rx d s m c AOK (LA & LBL & errv & _ & _ & _ & _ & _ & HA & _) FK FP.
    exact (fpA_fpk F R R' _ _ _ _ AOK HA FK FP).
  Qed.

  Lemma fpA_fpk_minv : forall librep hp glob_shzA F R R' Rx d s m,
    actx_okA F -> MemInvA librep hp AI glob_shzA F Rx d s m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) R R' -> fpA F R -> fpA F R'.
  Proof.
    intros librep hp glob_shzA F R R' Rx d s m AOK (c & MC) FK FP.
    exact (fpA_fpk_minvc librep hp glob_shzA F R R' Rx d s m c (actx_okA_site F AOK) MC FK FP).
  Qed.

  (** r1: fpA's parts one by one, for a proof that carries them separately *)
  Lemma stack_zapart : forall F lo n, actx_siteA F -> ac_lo F <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) lo n.
  Proof.
    intros F lo n (S1 & S2 & _) H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_atop. lia.
  Qed.

  Lemma V_zapart : forall F R st LB m,
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R st (LB ++ ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) (V_A F) A_V_SIZE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) (ac_fr F) 2048
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) (shadow_of (ac_fr F)) 256.
  Proof.
    intros F R st LB m AOK HA.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA) as (_ & FKZ).
    destruct AOK as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & (c & S11 & S11') & _).
    assert (INF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) (ac_fr F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (LB ++ ac_fk F))
      by (apply in_or_app; right; exact S11).
    destruct (FKZ _ _ _ INF) as (Z1 & Z2 & Z3).
    pose proof (S10 _ S11) as FB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FB.
    assert (FAL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) mod 8 = 0).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake. apply Z.mod_divide; [lia|].
      exists (512 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_V (ac_L F) 406%nat). ring. }
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    split; [| split; [| split]].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_sub; [exact FB| lia| lia].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; rewrite ?shadow_of_shad.
      + unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + unfold nshz. rewrite Z2Nat.id by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                          Z.div_mod_to_equations; lia).
        unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_ablk.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk_sub; [exact S9| lia| lia].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake; rewrite ?shadow_of_shad;
        unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  (** r1: V's hull shadow (ArmStmtA.vhull_okA's footprint half) lies in the fake region's shadow *)
  Lemma vhull_zapart : forall F R st LB m,
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) R st (LB ++ ac_fk F) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart (ac_L F) (shad (vhullA_lo (V_A F)))
      (shad (vhullA_hi (V_A F)) - shad (vhullA_lo (V_A F))).
  Proof.
    intros F R st LB m AOK HA.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HA) as (_ & FKZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & _ & _ & _ & _ & FL1 & _).
    destruct AOK as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & (c & S11 & S11') & _).
    assert (INF : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) (ac_fr F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (LB ++ ac_fk F))
      by (apply in_or_app; right; exact S11).
    destruct (FKZ _ _ _ INF) as (Z1 & Z2 & Z3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FL1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp.A_minvA.vhullA_in_frame (ac_fr F) 2048 S6 ltac:(lia)
                  ltac:(lia)) as (H1 & _ & _ & H4 & H5).
    unfold V_A. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_fake.
    - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.shr3_mono _ _
                    (Z.le_trans _ _ _ Z1 H1)). unfold shad. lia.
    - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.shr3_mono _ _ (Z.le_trans _ _ _ H5 Z3)).
      unfold shad. lia.
  Qed.

  (** r1: penvA's footprint half (stdout's buffer window, the spine strings' shadow windows) lies in the image's
      shadow, below AIMG_HI's, so it crosses fpk *)
  Lemma penvA_strs_low :
    forallb (fun p => shad (64 * ((fst p + (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (snd p) + 1) + 63) / 64))
                       <=? shad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.A_SPINE_STRS = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma penvA_rng_fpk : forall L R R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L R R' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_rng R'.
  Proof.
    intros L R R' FK (RB & STRS). split.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.rrng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FK| exact RB|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_low.
      apply Z.leb_le. vm_compute. reflexivity.
    - pose proof penvA_strs_low as LOW. rewrite forallb_forall in LOW.
      rewrite Forall_forall in STRS |- *. intros p IN. specialize (LOW p IN). apply Z.leb_le in LOW.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.rng_fpk; [exact FK| exact (STRS p IN)|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_low. lia.
  Qed.

  (** r3 (                 ): a range inside the fake region lies apart from the zone (AI_fakez: the region is client
      memory), so a z_stream in a fake frame crosses fpk *)
  Lemma fake_zapart : forall L R st LB m lo n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L R st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= lo ->
    lo + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 11571200 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart L lo n.
  Proof.
    intros L R st LB m lo n HA H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_fakez AI _ _ _ _ _ HA) as S.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.zapart_sclr.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.sclr in *. lia.
  Qed.
End FpZoneA.
