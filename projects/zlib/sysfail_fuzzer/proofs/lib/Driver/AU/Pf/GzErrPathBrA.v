(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA ShadowWrA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a.
Import ListNotations.
Open Scope Z_scope.

Lemma next8_le : forall x D, D mod 8 = 0 -> x <= D -> x + (- x) mod 8 <= D.
Proof. intros x D HD Hx. Z.div_mod_to_equations. lia. Qed.

Lemma mod16_8 : forall x, x mod 16 = 0 -> x mod 8 = 0.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Lemma mod4096_64 : forall x, x mod 4096 = 0 -> x mod 64 = 0.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Lemma s6a_segs_asegs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs = asegs.
Proof.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS, asegs.
  reflexivity.
Qed.

Section PathBridge.
Context {rc : runConstT}.
Variable AI : AMallocIface.
Hypothesis HT8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.

Lemma gz_heap_hstr_bodyA :
  forall L RNG st LB (m : word -> option byte) p pD (a D nD n lo sp : Z) (s : list Z),
    AHEAP AI L RNG st LB m ->
    In (HB p a (zlength s + 1)) LB ->
    In (HB pD D nD) LB -> pD <> p -> n <= nD ->
    bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) ->
    Forall (fun c => 0 < c < 256) s ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a (zlength s + 1) ->
    ATOP + 8 <= lo ->
    exists slack : list byte,
      bytes_at asegs m a (zb s ++ [Z_to_bv 8 0]) /\ Forall (fun c => 0 < c < 256) s
      /\ bytes_at asegs m (a + zlength s + 1) slack /\ (- (a + zlength s + 1)) mod 8 <= zlength slack
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m a (zlength s + 1)
      /\ rng RNG a (zlength s + 1 + zlength slack)
      /\ 232 <= a /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (zlength s + 1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (zlength s + 1)
      /\ (a + zlength s + 1 + zlength slack <= lo \/ sp <= a)
      /\ (a + zlength s + 1 + zlength slack <= D \/ D + n <= a)
      /\ a + zlength s + 1 + zlength slack <= 2 ^ 47.
Proof.
  intros L RNG st LB m p pD a D nD n lo sp s HAH Hin HinD Hne Hnn Hby Hfa Hshz Hlo.
  destruct (AI_block AI L RNG st LB m p a (zlength s + 1) HAH Hin)
    as (Hn & Hrange & Hrng & _ & _ & _ & _ & RLO & RHI & HR1 & HR2 & HR3 & HR4 & HR5 & HR6).
  destruct (AI_block AI L RNG st LB m pD D nD HAH HinD) as (_ & HrangeD & _).
  destruct (HT8 L RNG st LB m p a (zlength s + 1) HAH Hin) as (bs & Hbs & Hlen & Hrng8).
  assert (Hneq : HB p a (zlength s + 1) <> HB pD D nD) by (intros E; injection E; intros; congruence).
  pose proof (AI_blocks_disjoint AI L RNG st LB m _ _ HAH Hin HinD Hneq) as Hdj. cbn [ab_addr ab_size] in Hdj.
  destruct Hrange as (Hablk & _ & HAtop & _).
  destruct HrangeD as (_ & _ & _ & HDm).
  pose proof (ablk_lin _ _ Hablk) as (HL1 & HL2 & HL3 & HL4).
  assert (Hzs : 0 <= zlength s) by (unfold zlength; lia).
  assert (Hzb : zlength bs = (- (a + zlength s + 1)) mod 8).
  { unfold zlength at 1. rewrite Hlen. replace (a + (zlength s + 1)) with (a + zlength s + 1) by lia. reflexivity. }
  assert (Hb8 : 0 <= zlength bs < 8) by (rewrite Hzb; apply Z.mod_pos_bound; lia).
  assert (H232 : 232 <= AIMG_HI) by (unfold AIMG_HI; vm_compute; intros X; discriminate X).
  exists bs.
  split; [exact Hby|]. split; [exact Hfa|].
  split; [replace (a + zlength s + 1) with (a + (zlength s + 1)) by lia; exact Hbs|].
  split; [rewrite Hzb; lia|].
  split; [exact Hshz|].
  split; [exact Hrng8|].
  split; [lia|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [|split].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng. unfold ablk in Hablk.
      destruct Hablk as [[X1 X2]|[X1 X2]]; [left|right];
        unfold KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *; lia.
    - assert (E : AREQMAX <= 2 ^ 40) by (unfold AREQMAX; vm_compute; intros X; discriminate X). lia.
    - exists RLO, RHI. split; [apply mod4096_64; exact HR1|]. split; [apply mod4096_64; exact HR2|].
      split; [lia|]. split; [lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw. rewrite s6a_segs_asegs.
      replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of RLO) with (shad RLO)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, ASHOFF; lia).
      replace (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz RLO (RHI - RLO))) with (shlen (RHI - RLO)).
      + exact HR6.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (RLO + (RHI - RLO) - 1) with (RHI - 1) by lia.
        rewrite Z2Nat.id; Z.div_mod_to_equations; lia. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
    eapply rng_sub; [exact HR5| |].
    - unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - unfold shad, shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  split; [left; lia|].
  split.
  { destruct Hdj as [Hdj|Hdj]; [left|right; lia].
    rewrite Hzb. apply next8_le; [apply mod16_8; exact HDm| lia]. }
  lia.
Qed.

End PathBridge.
