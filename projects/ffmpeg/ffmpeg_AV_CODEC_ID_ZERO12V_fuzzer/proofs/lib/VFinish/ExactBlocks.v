(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO10.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO10.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO10.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: enlarged block ranges by one byte to prove distinct
   addresses even for zero-size live allocations, then exact no-leak from count and preservation. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO10.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Definition padded_block_range (L : layout) (b : sptr * Z) : Z * Z :=
  (loc_addr L (LMem (fst b)), snd b + 1).
Lemma padded_same_group_disjoint s g am i j fi fj :
WF s -> usedX [] s g am -> 0 <= i <= am_last am -> 0 <= j <= am_last am -> i <> j ->
ss_fr (nth_slot am i) = Some fi -> ss_fr (nth_slot am j) = Some fj ->
poff (frame_ptr am i fi) + (fr_n fi + 1) <= poff (frame_ptr am j fj) \/
poff (frame_ptr am j fj) + (fr_n fj + 1) <= poff (frame_ptr am i fi).
Proof.
intros HW Hu Hi Hj Hne Hfi Hfj.
pose proof (block_in_slot s g am i fi HW Hu Hi Hfi) as (A1 & A2 & A3).
pose proof (block_in_slot s g am j fj HW Hu Hj Hfj) as (B1 & B2 & B3).
pose proof (stride_pos _ _ _ _ _ (inv_groups HW g am Hu)) as Sp.
destruct (same_group_starts am i j Hne Sp) as [LE|LE]; unfold IB in *; [left|right]; lia.
Qed.
Lemma padded_other_group_disjoint s g1 a1 i1 f1 g2 a2 i2 f2 :
WF s -> usedX [] s g1 a1 -> usedX [] s g2 a2 -> g1 <> g2 -> prid (am_mem a1) = prid (am_mem a2) ->
0 <= i1 <= am_last a1 -> 0 <= i2 <= am_last a2 ->
ss_fr (nth_slot a1 i1) = Some f1 -> fr_kind f1 = FUser -> ss_fr (nth_slot a2 i2) = Some f2 -> fr_kind f2 = FUser ->
poff (frame_ptr a1 i1 f1) + (fr_n f1 + 1) <= poff (frame_ptr a2 i2 f2) \/
poff (frame_ptr a2 i2 f2) + (fr_n f2 + 1) <= poff (frame_ptr a1 i1 f1).
Proof.
intros HW U1 U2 Hne Hr Hi1 Hi2 F1 K1 F2 K2.
pose proof (block_in_slot s g1 a1 i1 f1 HW U1 Hi1 F1) as (A1 & A2 & A3).
pose proof (block_in_slot s g2 a2 i2 f2 HW U2 Hi2 F2) as (B1 & B2 & B3).
pose proof (slot_in_span [] None U0 s HW g1 a1 i1 U1 Hi1) as [S1 S1'].
pose proof (slot_in_span [] None U0 s HW g2 a2 i2 U2 Hi2) as [S2 S2'].
pose proof (stride_pos _ _ _ _ _ (inv_groups HW g1 a1 U1)) as Sp1.
pose proof (stride_pos _ _ _ _ _ (inv_groups HW g2 a2 U2)) as Sp2.
assert (K : forall ga a ia fa gb b ib fb,
usedX [] s ga a -> usedX [] s gb b -> 0 <= ia <= am_last a -> 0 <= ib <= am_last b ->
ss_fr (nth_slot a ia) = Some fa -> ss_fr (nth_slot b ib) = Some fb -> fr_kind fb = FUser ->
inside [] s a b ->
poff (frame_ptr a ia fa) + (fr_n fa + 1) <= poff (frame_ptr b ib fb) \/
poff (frame_ptr b ib fb) + (fr_n fb + 1) <= poff (frame_ptr a ia fa)).
{ intros ga a ia fa gb b ib fb Ua Ub Hia Hib Fa Fb Kb I.
pose proof (block_in_slot s ga a ia fa HW Ua Hia Fa) as (C1 & C2 & C3).
pose proof (block_in_slot s gb b ib fb HW Ub Hib Fb) as (D1 & D2 & D3).
pose proof (stride_pos _ _ _ _ _ (inv_groups HW gb b Ub)) as Spb.
destruct (inside_slot_start [] None U0 s HW ga a ia gb b Ua Ub Hia I) as (j & fr & Hj & Hfrj & Hkj & Lo & Hi).
destruct (Z.eq_dec j ib) as [->|Hjne]; [rewrite Fb in Hfrj; injection Hfrj as ->; rewrite Kb in Hkj; discriminate|].
destruct (same_group_starts b j ib Hjne Spb) as [LE|LE]; unfold UNIT, IB in *; [left|right]; lia. }
destruct (inv_laminar HW g1 a1 g2 a2 U1 U2 Hne Hr) as [D | [I | I]].
- unfold spans_disjoint in D. unfold IB, UNIT in *. destruct D; [left|right]; lia.
- exact (K g1 a1 i1 f1 g2 a2 i2 f2 U1 U2 Hi1 Hi2 F1 F2 K2 I).
- destruct (K g2 a2 i2 f2 g1 a1 i1 f1 U2 U1 Hi2 Hi1 F2 F1 K1 I); [right|left]; assumption.
Qed.
Theorem padded_user_blocks_disjoint : forall s L,
WF s -> layout_ok L s -> pairwise ranges_disjoint (map (padded_block_range L) (user_blocks s)).
Proof.
intros s L HW HL. destruct HL as (_ & _ & PW & _).
assert (REG : forall g1 a1 i1 f1 g2 a2 i2 f2,
usedX [] s g1 a1 -> usedX [] s g2 a2 -> 0 <= i1 <= am_last a1 -> 0 <= i2 <= am_last a2 ->
ss_fr (nth_slot a1 i1) = Some f1 -> ss_fr (nth_slot a2 i2) = Some f2 ->
prid (am_mem a1) <> prid (am_mem a2) ->
ranges_disjoint (padded_block_range L (frame_ptr a1 i1 f1, fr_n f1)) (padded_block_range L (frame_ptr a2 i2 f2, fr_n f2))).
{ assert (INCL : forall g a i f, usedX [] s g a -> 0 <= i <= am_last a -> ss_fr (nth_slot a i) = Some f ->
exists rg, region_of s (prid (am_mem a)) = Some rg /\ rg_kind rg = RkMap /\ rg_live rg = true /\
range_incl (padded_block_range L (frame_ptr a i f, fr_n f)) (crange L (LMem (SP (prid (am_mem a)) 0), rg_len rg))).
{ intros g a i f U Hi F.
destruct (used_group_region [] None U0 s g a HW U) as (rg & R & K & Lv & O & E & _).
exists rg. split; [exact R|]. split; [exact K|]. split; [exact Lv|].
pose proof (block_in_slot s g a i f HW U Hi F) as (A1 & A2 & A3).
pose proof (slot_in_span [] None U0 s HW g a i U Hi) as [S1 S1'].
unfold padded_block_range, crange, range_incl, loc_addr. cbn [fst snd].
unfold frame_ptr, slot_start in *. destruct (am_mem a) as [k o]. cbn [padd prid poff] in *. unfold IB, UNIT in *. lia. }
intros g1 a1 i1 f1 g2 a2 i2 f2 U1 U2 Hi1 Hi2 F1 F2 Hr.
destruct (INCL g1 a1 i1 f1 U1 Hi1 F1) as (rg1 & R1 & K1 & L1 & I1).
destruct (INCL g2 a2 i2 f2 U2 Hi2 F2) as (rg2 & R2 & K2 & L2 & I2).
pose proof (footprint_region_In s _ _ R1 K1 L1) as In1. pose proof (footprint_region_In s _ _ R2 K2 L2) as In2.
destruct (pairwise_map_In ranges_disjoint (crange L) (footprint s) _ _ PW In1 In2
ltac:(intros E; injection E; intros _ Ek; exact (Hr Ek))) as [D|D].
- eapply ranges_disjoint_incl; [exact D | exact I1 | exact I2].
- apply ranges_disjoint_sym. eapply ranges_disjoint_incl; [exact D | exact I2 | exact I1]. }
unfold user_blocks. rewrite map_flat_map. apply pairwise_flat_map.
- intros [g am] Hg. cbn [snd]. apply (used_metas_usedX s g am HW) in Hg. rewrite map_flat_map. apply pairwise_flat_map.
+ intros i _. destruct (ss_fr (nth_slot am i)) as [fr|]; [destruct (fr_kind fr)|]; cbn; [split; [intros y [] | exact I] | exact I | exact I].
+ intros l1 i l2 j E Hj x y Hx Hy.
assert (Hij : i < j /\ 0 <= i <= am_last am /\ 0 <= j <= am_last am).
{ pose proof (zseq_split _ _ _ _ _ _ E Hj) as Hlt.
assert (Hi : In i (zseq 0 (am_last am + 1))) by (rewrite E; apply in_app_iff; right; left; reflexivity).
assert (Hj' : In j (zseq 0 (am_last am + 1))) by (rewrite E; apply in_app_iff; right; right; exact Hj).
apply In_zseq in Hi. apply In_zseq in Hj'. lia. }
destruct (ss_fr (nth_slot am i)) as [fi|] eqn:Fi; [|destruct Hx]. destruct (fr_kind fi) eqn:Ki; [|destruct Hx]. destruct Hx as [<-|[]].
destruct (ss_fr (nth_slot am j)) as [fj|] eqn:Fj; [|destruct Hy]. destruct (fr_kind fj) eqn:Kj; [|destruct Hy]. destruct Hy as [<-|[]].
unfold padded_block_range, ranges_disjoint, loc_addr. cbn [fst snd].
destruct (padded_same_group_disjoint s g am i j fi fj HW Hg ltac:(lia) ltac:(lia) ltac:(lia) Fi Fj) as [D|D];
unfold frame_ptr, slot_start in *; destruct (am_mem am) as [k o]; cbn [padd poff] in *; [left|right]; lia.
- intros l1 [g1 a1] l2 [g2 a2] E Hin x y Hx Hy. cbn [snd] in Hx, Hy.
apply in_map_iff in Hx as [bx [<- Hx]]. apply in_map_iff in Hy as [by_ [<- Hy]].
pose proof (used_metas_split s l1 g1 a1 l2 g2 a2 (proj1 (inv_keys HW)) E Hin) as Hne.
assert (U1 : usedX [] s g1 a1) by (apply (used_metas_usedX s g1 a1 HW); rewrite E; apply in_app_iff; right; left; reflexivity).
assert (U2 : usedX [] s g2 a2) by (apply (used_metas_usedX s g2 a2 HW); rewrite E; apply in_app_iff; right; right; exact Hin).
apply in_flat_map in Hx as [i1 [Hi1 Hx]]. apply In_zseq in Hi1.
apply in_flat_map in Hy as [i2 [Hi2 Hy]]. apply In_zseq in Hi2.
destruct (ss_fr (nth_slot a1 i1)) as [f1|] eqn:F1; [|destruct Hx]. destruct (fr_kind f1) eqn:K1; [|destruct Hx]. destruct Hx as [<-|[]].
destruct (ss_fr (nth_slot a2 i2)) as [f2|] eqn:F2; [|destruct Hy]. destruct (fr_kind f2) eqn:K2; [|destruct Hy]. destruct Hy as [<-|[]].
destruct (Nat.eq_dec (prid (am_mem a1)) (prid (am_mem a2))) as [Hr|Hr].
+ unfold padded_block_range, ranges_disjoint, loc_addr. cbn [fst snd].
destruct (padded_other_group_disjoint s g1 a1 i1 f1 g2 a2 i2 f2 HW U1 U2 Hne Hr ltac:(lia) ltac:(lia) F1 K1 F2 K2) as [D|D];
unfold frame_ptr, slot_start in *; destruct (am_mem a1) as [k1 o1]; destruct (am_mem a2) as [k2 o2]; cbn [padd poff prid] in *; subst; [left|right]; lia.
+ exact (REG g1 a1 i1 f1 g2 a2 i2 f2 U1 U2 ltac:(lia) ltac:(lia) F1 F2 Hr).
Qed.

From Stdlib Require Import Permutation.

Lemma disjoint_positive_addresses (rs : list (Z * Z)) :
  pairwise ranges_disjoint rs ->
  Forall (fun r => 0 < snd r) rs -> NoDup (map fst rs).
Proof.
induction rs as [|[a n] rs IH]; intros HP Hpos; cbn; [constructor|].
destruct HP as [HD HP]. inversion Hpos as [|r rs' Hn Hrest]; subst.
constructor; [|exact (IH HP Hrest)].
intros Hin. apply in_map_iff in Hin as [[b m] [E Hin]]. cbn in E. subst b.
pose proof (HD (a,m) Hin) as D.
pose proof (proj1 (Forall_forall _ _) Hrest (a,m) Hin) as Hm.
unfold ranges_disjoint in D. cbn in *. lia.
Qed.

Theorem live_block_addresses_nodup s L :
  WF s -> layout_ok L s ->
  NoDup (map (fun b => loc_addr L (LMem (fst b))) (user_blocks s)).
Proof.
intros HW HL.
pose proof (padded_user_blocks_disjoint s L HW HL) as HD.
assert (HP : Forall (fun r => 0 < snd r) (map (padded_block_range L) (user_blocks s))).
{ apply Forall_forall. intros r Hr. apply in_map_iff in Hr as [b [<- Hb]].
  destruct (in_user_blocks_inv s b Hb) as (g & am & i & fr & Hg & Hi & Hfr & Hkind & ->).
  apply (used_metas_usedX s g am HW) in Hg.
  pose proof (block_in_slot s g am i fr HW Hg Hi Hfr) as (_ & _ & Hn).
  unfold padded_block_range. cbn. lia. }
pose proof (disjoint_positive_addresses _ HD HP) as H.
rewrite map_map in H. exact H.
Qed.

Definition live_block_pairs (L : layout) (A : astate) : list (Z * Z) :=
  map (fun b => (loc_addr L (LMem (fst b)), snd b)) (user_blocks A).

Theorem live_block_pairs_nodup A L :
  WF A -> layout_ok L A -> NoDup (live_block_pairs L A).
Proof.
intros HW HL. apply (NoDup_map_inv fst).
unfold live_block_pairs. rewrite map_map. exact (live_block_addresses_nodup A L HW HL).
Qed.

(* Equal multisets of concrete address/size pairs; handles may be renamed. *)
Theorem exact_blocks_of_count_and_preservation L A L' A' :
  WF A -> layout_ok L A ->
  (length (user_blocks A') <= length (user_blocks A))%nat ->
  (forall q k, In (q,k) (user_blocks A) ->
    exists q', In (q',k) (user_blocks A') /\
      loc_addr L' (LMem q') = loc_addr L (LMem q)) ->
  Permutation (live_block_pairs L A) (live_block_pairs L' A').
Proof.
intros HW HL HC Hkeep. apply NoDup_Permutation_bis.
- exact (live_block_pairs_nodup A L HW HL).
- unfold live_block_pairs. rewrite !map_length. exact HC.
- intros x Hx. unfold live_block_pairs in *. apply in_map_iff in Hx as [[q k] [<- Hin]].
  destruct (Hkeep q k Hin) as (q' & Hin' & E).
  apply in_map_iff. exists (q',k). split; [|exact Hin'].
  change ((loc_addr L' (LMem q'), k) = (loc_addr L (LMem q), k)). rewrite E. reflexivity.
Qed.

Print Assumptions live_block_addresses_nodup.
Print Assumptions exact_blocks_of_count_and_preservation.
