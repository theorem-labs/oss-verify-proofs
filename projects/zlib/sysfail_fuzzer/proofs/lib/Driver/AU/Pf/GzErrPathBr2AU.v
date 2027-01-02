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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA ShadowWrA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrPathBrA.
Import ListNotations.
Open Scope Z_scope.

 
Lemma bytes_of_knownA : forall segs (m : word -> option byte) (k : nat) a, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall i, (i < k)%nat -> exists b, mrd segs m (wa (a + Z.of_nat i)) = Some b) ->
  exists bs, bytes_at segs m a bs /\ length bs = k.
Proof.
  intros segs m k. induction k as [|k IH]; intros a H0 H1 H.
  - exists []. split; [| reflexivity]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi. lia.
  - destruct (H 0%nat ltac:(lia)) as (b & Hb). rewrite Z.add_0_r in Hb.
    assert (H' : forall i, (i < k)%nat -> exists b', mrd segs m (wa (a + 1 + Z.of_nat i)) = Some b').
    { intros i Hi. destruct (H (S i) ltac:(lia)) as (b' & E). exists b'.
      replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. exact E. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) H') as (bs & (B0 & B1 & B2) & L).
    exists (b :: bs). split; [| cbn [length]; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hb.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. cbn [length] in Hi. lia.
Qed.

 
Lemma heap_byteA : forall (m : word -> option byte) x, AddrAUS.img_hi <= x < 2 ^ 64 -> wview asegs m (wa x) <> None ->
  exists b, mrd asegs m (wa x) = Some b.
Proof.
  intros m x Hx W.
  rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
  rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
  destruct (m (wa x)) as [b|]; [exists b; reflexivity | contradiction].
Qed.

Section PathBridge2.
Context {rc : runConstT}.
Variable AI : AMallocIface.
Hypothesis HT8 : AMallocTail.ablock_tail8 AI.



Lemma ablock_upto8A : forall L RNG st LB (m : word -> option byte) p A n x,
  AHEAP AI L RNG st LB m -> In (HB p A n) LB -> A <= x <= A + n ->
  exists sl, bytes_at asegs m x sl /\ Z.of_nat (length sl) = (- x) mod 8
             /\ rng RNG A (x - A + Z.of_nat (length sl)).
Proof using HT8.
  intros L RNG st LB m p A n x AH Hin Hx.
  pose proof (AI_block AI L RNG st LB m p A n AH Hin) as (Hn & _ & _ & _ & _ & WR & _).
  pose proof (AI_block_bounds AI L RNG st LB m (HB p A n) AH Hin) as (B1 & B2 & B3).
  cbn [ab_addr ab_size] in B1, B2, B3.
  pose proof (@ATOP_hi rc) as AH2.
  assert (IHI : AddrAUS.img_hi <= AIMG_HI) by (apply Z.leb_le; vm_compute; reflexivity).
  destruct (HT8 L RNG st LB m p A n AH Hin) as (bt & BT & LBT & RT).
  destruct WR as (W0 & W1 & W2).
  pose proof (Z.mod_pos_bound (- x) 8 ltac:(lia)) as KB.
  pose proof (Z.mod_pos_bound (- (A + n)) 8 ltac:(lia)) as TB.
  assert (INB : forall j, (j < Z.to_nat (A + n - x))%nat -> exists b, mrd asegs m (wa (x + Z.of_nat j)) = Some b).
  { intros j Hj. apply heap_byteA; [lia|].
    replace (x + Z.of_nat j) with (A + (x - A + Z.of_nat j)) by lia. apply W2. lia. }
  destruct (Z_le_gt_dec (x + (- x) mod 8) (A + n)) as [IN|OUT].
  - destruct (bytes_of_knownA asegs m (Z.to_nat ((- x) mod 8)) x ltac:(lia) ltac:(lia)
                (fun j Hj => INB j ltac:(lia))) as (sl & SB & SL).
    exists sl. split; [exact SB|]. split; [lia|].
    eapply rng_sub; [exact RT | lia | lia].
  - assert (EQ : x + (- x) mod 8 = A + n + (- (A + n)) mod 8) by (clear - OUT Hx; Z.div_mod_to_equations; lia).
    destruct (bytes_of_knownA asegs m (Z.to_nat (A + n - x)) x ltac:(lia) ltac:(lia) INB) as (s1 & SB1 & SL1).
    exists (s1 ++ bt). split.
    + apply bytes_at_app. split; [exact SB1|]. rewrite SL1. replace (x + Z.of_nat (Z.to_nat (A + n - x))) with (A + n)
        by lia. exact BT.
    + rewrite length_app. split; [lia|]. eapply rng_sub; [exact RT | lia | lia].
Qed.

 
Lemma hblk_winA : forall L RNG st LB (m : word -> option byte) p (a n' k : Z),
  AHEAP AI L RNG st LB m -> In (HB p a n') LB -> 0 <= k <= n' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a k
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a k.
Proof.
  intros L RNG st LB m p a n' k HAH Hin Hk.
  destruct (AI_block AI L RNG st LB m p a n' HAH Hin)
    as (Hn & Hrange & Hrng & _ & _ & _ & _ & RLO & RHI & HR1 & HR2 & HR3 & HR4 & HR5 & HR6).
  destruct Hrange as (Hablk & _ & HAtop & _).
  pose proof (ablk_lin _ _ Hablk) as (HL1 & HL2 & HL3 & HL4).
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win. split; [|split].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng. unfold ablk in Hablk.
      destruct Hablk as [[X1 X2]|[X1 X2]]; [left|right];
        unfold KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KLOW, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in *; lia.
    - assert (E : AREQMAX <= 2 ^ 40) by (unfold AREQMAX; vm_compute; intros X; discriminate X). lia.
    - exists RLO, RHI. split; [apply GzErrPathBrA.mod4096_64; exact HR1|]. split; [apply GzErrPathBrA.mod4096_64; exact HR2|].
      split; [lia|]. split; [lia|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw. rewrite GzErrPathBrA.s6a_segs_asegs.
      replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of RLO) with (shad RLO)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, ASHOFF; lia).
      replace (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz RLO (RHI - RLO))) with (shlen (RHI - RLO)).
      + exact HR6.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace (RLO + (RHI - RLO) - 1) with (RHI - 1) by lia.
        rewrite Z2Nat.id; Z.div_mod_to_equations; lia. }
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
    eapply rng_sub; [exact HR5| |].
    - unfold shad. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - unfold shad, shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
Qed.

 
Lemma heap_str_slackA : forall L RNG st LB (m : word -> option byte) p (a n' : Z) (str : list byte),
  AHEAP AI L RNG st LB m -> In (HB p a n') LB -> Z.of_nat (length str) + 1 <= n' ->
  exists slack : list byte,
    bytes_at asegs m (a + Z.of_nat (length str) + 1) slack
    /\ (- (a + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack)
    /\ rng RNG a (Z.of_nat (length str) + 1 + Z.of_nat (length slack))
    /\ a + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= ATOP + 8
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m a (Z.of_nat (length str) + 1)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG a (Z.of_nat (length str) + 1).
Proof using HT8.
  intros L RNG st LB m p a n' str HAH Hin Hk.
  destruct (ablock_upto8A L RNG st LB m p a n' (a + Z.of_nat (length str) + 1) HAH Hin ltac:(lia)) as (sl & SB & SL & SR).
  destruct (hblk_winA L RNG st LB m p a n' (Z.of_nat (length str) + 1) HAH Hin ltac:(lia)) as (AW & WS).
  pose proof (AI_block_bounds AI L RNG st LB m (HB p a n') HAH Hin) as (B1 & B2 & B3).
  cbn [ab_addr ab_size] in B1, B2, B3.
  pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length str) + 1)) 8 ltac:(lia)) as KB.
  exists sl.
  split; [exact SB|].
  split; [lia|].
  split; [replace (Z.of_nat (length str) + 1 + Z.of_nat (length sl))
            with (a + Z.of_nat (length str) + 1 - a + Z.of_nat (length sl)) by lia; exact SR|].
  split; [lia|].
  split; [exact AW | exact WS].
Qed.

 
Lemma gz_heap_hstr_bodyA2 :
  forall L RNG st LB (m : word -> option byte) p pD (a n' D nD n lo sp : Z) (s : list Z),
    AHEAP AI L RNG st LB m ->
    In (HB p a n') LB -> zlength s + 1 <= n' ->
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
Proof using HT8.
  intros L RNG st LB m p pD a n' D nD n lo sp s HAH Hin Hle HinD Hne Hnn Hby Hfa Hshz Hlo.
  assert (Hzs : 0 <= zlength s) by (unfold zlength; lia).
  destruct (ablock_upto8A L RNG st LB m p a n' (a + zlength s + 1) HAH Hin ltac:(lia)) as (sl & SB & SL & SR).
  destruct (hblk_winA L RNG st LB m p a n' (zlength s + 1) HAH Hin ltac:(lia)) as (AW & WS).
  destruct (AI_block AI L RNG st LB m p a n' HAH Hin) as (_ & Hrange & _).
  destruct Hrange as (Hablk & _ & HAtop & _).
  pose proof (ablk_lin _ _ Hablk) as (HL1 & HL2 & HL3 & HL4).
  pose proof (AI_block_bounds AI L RNG st LB m (HB p a n') HAH Hin) as (B1 & B2 & B3).
  cbn [ab_addr ab_size] in B1, B2, B3.
  destruct (AI_block AI L RNG st LB m pD D nD HAH HinD) as (_ & HrangeD & _).
  destruct HrangeD as (_ & _ & _ & HDm).
  assert (Hneq : HB p a n' <> HB pD D nD) by (intros E; injection E; intros; congruence).
  pose proof (AI_blocks_disjoint AI L RNG st LB m _ _ HAH Hin HinD Hneq) as Hdj. cbn [ab_addr ab_size] in Hdj.
  pose proof (Z.mod_pos_bound (- (a + zlength s + 1)) 8 ltac:(lia)) as KB.
  pose proof (@ATOP_hi rc) as AH2.
  assert (H232 : 232 <= AIMG_HI) by (unfold AIMG_HI; vm_compute; intros X; discriminate X).
  exists sl.
  split; [exact Hby|]. split; [exact Hfa|].
  split; [exact SB|].
  split; [unfold zlength in *; lia|].
  split; [exact Hshz|].
  split; [replace (zlength s + 1 + zlength sl) with (a + zlength s + 1 - a + Z.of_nat (length sl)) by (unfold zlength; lia);
          exact SR|].
  split; [lia|].
  split; [exact AW|].
  split; [exact WS|].
  split; [left; unfold zlength in *; lia|].
  split.
  { destruct Hdj as [Hdj|Hdj]; [left|right; lia].
    unfold zlength in *. rewrite SL.
    apply GzErrPathBrA.next8_le; [apply GzErrPathBrA.mod16_8; exact HDm| lia]. }
  unfold zlength in *. lia.
Qed.

End PathBridge2.
