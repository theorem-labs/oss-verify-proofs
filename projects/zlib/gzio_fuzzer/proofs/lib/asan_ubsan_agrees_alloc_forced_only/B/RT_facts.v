(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_facts.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 86 of its 246 lines of code are new or changed and 272 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_facts.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_glue_defs R_sec_defs R_depot_defs R_fs_defs RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep I_lkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Facts.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).

Lemma wr_at_stk : forall a n, wr_at bsegs m a n -> 0 <= n -> stk bsegs m a (a + n).
Proof.
  intros a n (H0 & H1 & H) Hn. split; [exact H0|]. split; [lia|]. intros x Hx.
  pose proof (H (x - a) ltac:(lia)) as W. replace (a + (x - a)) with x in W by lia. split; [exact W| exact (wview_mrd_A m _ W)].
Qed.

Lemma wr_at_sub : forall a n a' n', wr_at bsegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at bsegs m a' n'.
Proof. intros a n a' n' (H0 & H1 & H) X1 X2 X3. split; [lia|]. split; [lia|]. intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply H. lia. Qed.

Lemma rta_live_block : forall p n, In (p, n) (live Σ) ->
  p mod 8 = 0 /\ 0 <= n /\ wr_at bsegs m p (ru8 n) /\ bytes_at bsegs m (shad p) (ushadow n) /\ p + ru8 n <= l_ACEIL L.
Proof.
  intros p n Hin.
  destruct (geo_live Σ m HA p n Hin) as [(c & i & Hc & Hn & Hp & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hsn & Hp & X1 & X5)].
  - pose proof (ART_chunk Σ m HA) as (CH & _). pose proof (CH c i (CkAlloc n) Hc Hn) as PC.
    unfold pchunk in PC. cbv beta iota zeta in PC. destruct PC as (WR & _ & _ & PS). unfold pshadow_alloc in PS. destruct PS as (PS1 & _).
    pose proof (live_in_slot Σ m HA c i n Hc Hn) as (Y1 & Y2 & Y3 & Y4).
    pose proof (slot_room c n Hc Y4 Y3) as (R1 & R2).
    pose proof (rz_facts n) as (RZ1 & RZ2).
    pose proof (abeg_mod8 Σ m HA c i Hc) as M1.
    subst p.
    assert (Mp : p_ubeg (l_SB (lay Σ)) c i n mod 8 = 0) by (rewrite <- Y1; lia).
    refine (conj Mp (conj Y4 (conj _ (conj _ _)))).
    + rewrite <- Y1. apply (wr_at_sub _ _ _ _ WR); [lia | lia | unfold ru8; lia].
    + apply bytes_at_app in PS1 as [_ PS1']. rewrite farun_len in PS1'.
      replace (shad (p_ubeg (l_SB (lay Σ)) c i n)) with (shad (p_abeg (l_SB (lay Σ)) c i) + Z.max 0 (rz_size n / 8))
        by (rewrite <- Y1; unfold shad; lia).
      exact PS1'.
    + pose proof (slot_geo Σ m HA c i (CkAlloc n) Hc Hn) as (S1 & S2 & S3 & _). pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
      pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (G1 & G2 & G3 & _).
      rewrite <- Y1. unfold rb, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - destruct (In_nth_error _ _ Hs) as (k & Hk).
    pose proof (ART_chunk Σ m HA) as (_ & CS). pose proof (CS k s Hk) as SC. unfold schunk in SC. cbv beta zeta in SC.
    destruct SC as (_ & WR & _ & _ & _ & _ & BU & _). rewrite Hq in BU. cbv beta iota in BU.
    pose proof (map_geo Σ m HA k s Hk) as (Hn' & G & Hf & M2 & Hroom). destruct G as (G1 & G2 & G3 & G4 & G5).
    subst p. subst n. unfold s_ubeg.
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    + lia.
    + lia.
    + apply (wr_at_sub _ _ _ _ WR); [lia | lia | unfold ru8; lia].
    + exact BU.
    + lia.
Qed.

Lemma rta_acc_live : forall p n, In (p, n) (live Σ) -> wr_at bsegs m p n /\ acc bsegs m p n.
Proof.
  intros p n Hin. destruct (rta_live_block p n Hin) as (M & Hn & Wr & B & _). split.
  - apply (wr_at_sub _ _ _ _ Wr); [lia | unfold ru8; pose proof (Z.div_mod (n + 7) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)); lia | exact Hn].
  - pose proof (rta_live_range Σ m p n HA Hin) as (P0 & _). apply (acc_ushadow bsegs m p n M ltac:(lia) Hn B).
Qed.

Lemma rta_live_slack : forall p n, In (p, n) (live Σ) ->
  exists slack, bytes_at bsegs m (p + n) slack /\ (- (p + n)) mod 8 <= Z.of_nat (length slack) /\ p + n + Z.of_nat (length slack) <= rtA_sp0 Σ - STACK_WIN.
Proof.
  intros p n Hin. destruct (rta_live_block p n Hin) as (M & Hn & Wr & _ & Hc).
  assert (Hr : n <= ru8 n < n + 8) by (unfold ru8; pose proof (Z.div_mod (n + 7) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)); lia).
  pose proof (wr_at_stk _ _ Wr ltac:(lia)) as S. destruct (stk_split bsegs m p (p + n) (p + ru8 n) S ltac:(lia)) as [_ S2].
  destruct (stk_bytes bsegs m _ _ S2 ltac:(lia)) as (bs & Hl & Hb). exists bs. split; [exact Hb|]. rewrite Hl, Z2Nat.id by lia.
  split; [|unfold l_ACEIL, rtA_sp0 in *; lia].
  apply Z.mod_divide in M; [|lia]. destruct M as [q Hq]. subst p.
  assert (E : (- (q * 8 + n)) mod 8 = (- n) mod 8) by (replace (- (q * 8 + n)) with (- n + (- q) * 8) by ring; apply Z.mod_add; lia).
  rewrite E. unfold ru8.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true). lia.
  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Qed.

Lemma rta_acc_stack : forall a n, l_ACEIL L <= a -> a + n <= l_ceil L -> acc bsegs m a n.
Proof.
  intros a n H1 H2 i Hi.
  destruct (ART_wf Σ m HA) as ((SPW & SP16 & _) & _).
  destruct (ART_shadow Σ m HA) as ((BC & B) & _ & _ & _).
  apply (bytes_at_app bsegs) in B. destruct B as (BZ & _).
  assert (HCE : l_ceil L mod 8 = 0) by (unfold l_ceil; change (2 ^ 47) with 140737488355328; Z.div_mod_to_equations; lia).
  assert (HAE : l_ACEIL L mod 8 = 0) by (unfold l_ACEIL, STACK_WIN; Z.div_mod_to_equations; lia).
  set (j := shad (a + i) - shad (l_ACEIL L)).
  assert (Hj : 0 <= j < (l_ceil L - l_ACEIL L) / 8) by (unfold j, shad; Z.div_mod_to_equations; lia).
  exists z8. split.
  - pose proof (bytes_at_nth1 bsegs m (shad (l_ACEIL L)) (zrun ((l_ceil L - l_ACEIL L) / 8)) (Z.to_nat j) z8 BZ) as X.
    rewrite Z2Nat.id in X by lia. unfold j in X.
    replace (shad (l_ACEIL L) + (shad (a + i) - shad (l_ACEIL L))) with (shad (a + i)) in X by lia.
    apply X. unfold zrun. apply nth_error_repeat. lia.
  - left. reflexivity.
Qed.

Lemma rta_live_disj : forall p1 n1 p2 n2 l1 l2, live Σ = l1 ++ (p1, n1) :: l2 -> In (p2, n2) (l1 ++ l2) -> p1 + n1 <= p2 \/ p2 + n2 <= p1.
Proof.
  intros p1 n1 p2 n2 l1 l2 E Hin. pose proof (geo_wf Σ m HA) as (_ & _ & HV & HS & _). destruct HV as (_ & HND & _).
  assert (H1 : In (p1, n1) (live Σ)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (p2, n2) (live Σ)) by (rewrite E; apply in_or_app; apply in_app_or in Hin as [X|X]; [left; exact X | right; right; exact X]).
  assert (Hne : p1 <> p2).
  { intros <-. rewrite E, map_app in HND. cbn [map fst] in HND. apply NoDup_ListNoDup in HND. apply NoDup_remove_2 in HND. apply HND. rewrite <- map_app.
    apply in_map_iff. exists (p1, n2). split; [reflexivity | exact Hin]. }
  destruct (geo_live Σ m HA p1 n1 H1) as [(c & i & Hc & Hn & -> & X1 & X2 & X3 & X4 & X5)|(s & Hs & Hq & Hn' & -> & X1 & X5)];
  destruct (geo_live Σ m HA p2 n2 H2) as [(c' & i' & Hc' & Hn2 & -> & Y1 & Y2 & Y3 & Y4 & Y5)|(s' & Hs' & Hq' & Hn2' & -> & Y1 & Y5)].
  - destruct (Z.eq_dec c c') as [<-|Hcc]; [destruct (Nat.eq_dec i i') as [<-|Hii]|].
    + rewrite Hn in Hn2. injection Hn2 as <-. exfalso. exact (Hne eq_refl).
    + destruct (slot_apart Σ m HA c i c i' _ _ Hc Hc' Hn Hn2 (or_intror Hii)); lia.
    + destruct (slot_apart Σ m HA c i c' i' _ _ Hc Hc' Hn Hn2 (or_introl Hcc)); lia.
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s' Hs') as (_ & _ & Ha & _). unfold apart, s_ubeg, rb, kUserCap in *. rewrite <- Hn2' in Y1.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & Ha & _). unfold apart, s_ubeg, rb, kUserCap in *. rewrite <- Hn' in X1.
    assert (c' * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - destruct HS as (_ & _ & _ & _ & HSP & _). destruct (In_nth_error _ _ Hs) as (k & Hk). destruct (In_nth_error _ _ Hs') as (k' & Hk').
    destruct (Nat.eq_dec k k') as [<-|Hkk].
    + rewrite Hk in Hk'. injection Hk' as <-. exfalso. exact (Hne eq_refl).
    + pose proof (HSP k k' s s' Hk Hk' Hkk) as Ha. unfold apart, s_ubeg in *. rewrite <- Hn' in X1. rewrite <- Hn2' in Y1. lia.
Qed.

Lemma rta_frames_range : forall f k, In (f, k) (frames Σ) ->
  0 < f /\ f + fs_size k <= rtA_sp0 Σ - STACK_WIN /\ (f + fs_size k <= 0x10000 \/ SEGTOP_A <= f)
  /\ forall p n, In (p, n) (live Σ) -> f + fs_size k <= p \/ p + n <= f.
Proof.
  intros f k Hin. destruct (rta_frame_in Σ m f k HA Hin) as (_ & F1 & F2). pose proof (rta_fsb_range Σ m HA) as (B1 & B2).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  split; [lia|]. split; [lia|]. split; [right; lia|].
  intros p n Hp.
  destruct (geo_live Σ m HA p n Hp) as [(c & i & Hc & _ & _ & X1 & X2 & X3 & X4 & X5)|(s & Hs & _ & Hn' & -> & X1 & X5)].
  - pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
    pose proof (geo_apart Σ m HA 0 5 (l_PRB L, 0x2000011000) (l_FSB L, 0xb09000) ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha.
    unfold rb, apart, kUserCap in *. assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
    pose proof (proj1 (Forall_forall _ _) HSF s Hs) as (_ & _ & _ & Ha & _). unfold apart, s_ubeg in *. rewrite <- Hn' in X1. lia.
Qed.

End Facts.

Section Facts2.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).

Lemma busy_slot : forall f k, In (f, k) (frames Σ) ->
  (k = 0 \/ k = 2 \/ k = 1)%nat /\ exists p, 0 <= p < NF (Z.of_nat k) /\ f = frame_addr (l_FSB L) (Z.of_nat k) p
    /\ nth (Z.to_nat p) (fss_flags (fs_of Σ k)) 0 = 1.
Proof.
  intros f k Hin. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & HFr & _).
  exact (proj1 (Forall_forall _ _) HFr (f, k) Hin).
Qed.

Lemma rta_frames_align : forall f k, In (f, k) (frames Σ) -> f mod 64 = 0 /\ SEGTOP_A <= f.
Proof.
  intros f k Hin. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & HFr & _).
  destruct (proj1 (Forall_forall _ _) HFr (f, k) Hin) as (Hk & p & Hp & Hf & _). cbn [fst snd] in *.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  subst f. unfold frame_addr, fsz.
  destruct Hk as [Hk|[Hk|Hk]]; subst k.
  - change (Z.of_nat 0) with 0. change (2 ^ 0) with 1. split; lia.
  - change (Z.of_nat 2) with 2. split; lia.
  - change (Z.of_nat 1) with 1. split; lia.
Qed.

Lemma rta_frames_disj : forall f1 k1 f2 k2 l1 l2, frames Σ = l1 ++ (f1, k1) :: l2 -> In (f2, k2) (l1 ++ l2) ->
  f1 + fs_size k1 <= f2 \/ f2 + fs_size k2 <= f1.
Proof.
  intros f1 k1 f2 k2 l1 l2 E Hin. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & _ & HND & _).
  assert (H1 : In (f1, k1) (frames Σ)) by (rewrite E; apply in_or_app; right; left; reflexivity).
  assert (H2 : In (f2, k2) (frames Σ)) by (rewrite E; apply in_or_app; apply in_app_or in Hin as [X|X]; [left; exact X | right; right; exact X]).
  assert (Hne : (f1, k1) <> (f2, k2)).
  { intros Eq. rewrite E in HND. apply NoDup_ListNoDup in HND. apply NoDup_remove_2 in HND. apply HND. rewrite Eq. exact Hin. }
  destruct (busy_slot f1 k1 H1) as (Hk1 & p1 & Hp1 & -> & _). destruct (busy_slot f2 k2 H2) as (Hk2 & p2 & Hp2 & -> & _).
  assert (Hc1 : Z.of_nat k1 = 0 \/ Z.of_nat k1 = 2 \/ Z.of_nat k1 = 1) by (destruct Hk1 as [ -> | [ -> | -> ] ]; cbn; lia).
  assert (Hc2 : Z.of_nat k2 = 0 \/ Z.of_nat k2 = 2 \/ Z.of_nat k2 = 1) by (destruct Hk2 as [ -> | [ -> | -> ] ]; cbn; lia).
  rewrite !fs_size_fsz. apply (frame_apart _ _ _ _ _ Hc1 Hc2 Hp1 Hp2).
  destruct (Z.eq_dec (Z.of_nat k1) (Z.of_nat k2)) as [Ek|Ek]; [right|left; exact Ek]. intros Ep. apply Hne.
  apply Nat2Z.inj in Ek. subst k2 p2. reflexivity.
Qed.

Lemma rta_fshadow_apart : forall f k, In (f, k) (frames Σ) ->
  (forall p n, In (p, n) (live Σ) -> p + n <= shad f \/ shad (f + fs_size k) <= p)
  /\ (forall f' k', In (f', k') (frames Σ) -> f' + fs_size k' <= shad f \/ shad (f + fs_size k) <= f').
Proof.
  intros f k Hin. split.
  - intros p n Hp. exact (rta_live_fshadow Σ m p n f k HA Hp Hin).
  - intros f' k' Hin'. destruct (rta_frame_in Σ m f k HA Hin) as (_ & F1 & F2). destruct (rta_frame_in Σ m f' k' HA Hin') as (_ & F1' & F2').
    pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    pose proof (rta_sp0_range Σ m HA) as (R1 & R2).
    unfold shad, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, l_ACEIL, rtA_sp0, USTACK_TOP, STACK_WIN in *. lia.
Qed.

Lemma rta_got_lib : ro_cells bsegs m 0xc96e8 [C8 (Z_to_bv 64 0xc86e0)] /\ ro_cells bsegs m 0xc9700 [C8 (Z_to_bv 64 0x624d58)].
Proof.
  pose proof (ART_consts Σ m HA) as C. unfold consts_rep in C.
  destruct C as (_ & _ & _ & _ & _ & _ & _ & IC). unfold icells_rep in IC.
  destruct IC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & G1 & G2 & _).
  split; [exact G1| exact G2].
Qed.

Lemma rta_acc_static_cs : forall r a n, In r CS_ACC -> fst r <= a -> a + n <= snd r -> acc bsegs m a n.
Proof.
  intros r a n Hr H1 H2.
  destruct (ART_shadow Σ m HA) as (_ & _ & _ & SA).
  unfold static_acc in SA. rewrite Forall_forall in SA. pose proof (SA r Hr) as X. cbv beta in X.
  intros i Hi. destruct (X (a - fst r + i) ltac:(lia)) as (b & Hb & Hok).
  exists b. replace (a + i) with (fst r + (a - fst r + i)) by lia. split; assumption.
Qed.

End Facts2.

Lemma cs_acc_cover : forall x, client_static x -> ~ (0xcd330 <= x < 0xce6b0) -> exists r, In r CS_ACC /\ fst r <= x < snd r.
Proof.
  intros x (Hin & Hn) Hg. destruct Hin as (lo & hi & Hin & Hx). unfold CLIENT_STATIC in Hin.
  Ltac pick_r lo hi := exists (lo, hi); split; [unfold CS_ACC; repeat (first [left; reflexivity | right]) | cbn; lia].
  Ltac rt_no lo hi Hn := exfalso; apply Hn; exists lo, hi; split; [unfold RT_STATIC; repeat (first [left; reflexivity | right]) | lia].
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-|]); [..|destruct Hin].
  - destruct (Z_lt_le_dec x 0xc8730); [pick_r 0xc86e0 0xc8730|].
    destruct (Z_lt_le_dec x 0xc8760); [rt_no 0xc8730 0xc8760 Hn|].
    destruct (Z_lt_le_dec x 0xc8800); [pick_r 0xc8760 0xc8800|].
    destruct (Z_lt_le_dec x 0xc8820); [rt_no 0xc8800 0xc8820 Hn|].
    destruct (Z_lt_le_dec x 0xc8840); [pick_r 0xc8820 0xc8840|].
    destruct (Z_lt_le_dec x 0xc8860); [rt_no 0xc8840 0xc8860 Hn|].
    destruct (Z_lt_le_dec x 0xc8880); [pick_r 0xc8860 0xc8880|].
    destruct (Z_lt_le_dec x 0xc88a0); [rt_no 0xc8880 0xc88a0 Hn|].
    destruct (Z_lt_le_dec x 0xc88c0); [pick_r 0xc88a0 0xc88c0|].
    rt_no 0xc88c0 0xc88e0 Hn.
  - destruct (Z_lt_le_dec x 0xcd330); [pick_r 0xccff8 0xcd330|].
    destruct (Z_lt_le_dec x 0xce6b0); [exfalso; lia|].
    pick_r 0xce6b0 0xce718.
  - pick_r 0x5f43d0 0x6043d0.
  - destruct (Z_lt_le_dec x 0x6043f8); [pick_r 0x6043d0 0x6043f8|].
    destruct (Z_lt_le_dec x 0x6043f8); [rt_no 0x6043f8 0x6043f8 Hn|].
    destruct (Z_lt_le_dec x 0x604400); [pick_r 0x6043f8 0x604400|].
    destruct (Z_lt_le_dec x 0x604400); [rt_no 0x604400 0x604400 Hn|].
    destruct (Z_lt_le_dec x 0x604cc0); [pick_r 0x604400 0x604cc0|].
    destruct (Z_lt_le_dec x 0x604cc8); [rt_no 0x604cc0 0x604cc8 Hn|].
    destruct (Z_lt_le_dec x 0x604d10); [pick_r 0x604cc8 0x604d10|].
    destruct (Z_lt_le_dec x 0x604d30); [rt_no 0x604d10 0x604d30 Hn|].
    destruct (Z_lt_le_dec x 0x604d38); [pick_r 0x604d30 0x604d38|].
    destruct (Z_lt_le_dec x 0x604d48); [rt_no 0x604d38 0x604d48 Hn|].
    destruct (Z_lt_le_dec x 0x624fd8); [pick_r 0x604d48 0x624fd8|].
    destruct (Z_lt_le_dec x 0x624fe0); [rt_no 0x624fd8 0x624fe0 Hn|].
    destruct (Z_lt_le_dec x 0x6260c0); [pick_r 0x624fe0 0x6260c0|].
    destruct (Z_lt_le_dec x 0x6260c8); [rt_no 0x6260c0 0x6260c8 Hn|].
    pick_r 0x6260c8 0x6265f8.
Qed.

Lemma rta_acc_static : forall Σ m a n, ART_A Σ m -> 0 <= a ->
  (forall i, 0 <= i < n -> client_static (a + i) /\ ~ (0xcd330 <= a + i < 0xce6b0)) -> acc bsegs m a n.
Proof.
  intros Σ m a n HA Ha H i Hi. destruct (H i Hi) as [H1 H2]. destruct (cs_acc_cover _ H1 H2) as (r & Hr & Hx).
  pose proof (rta_acc_static_cs Σ m HA r (a + i) 1 Hr ltac:(lia) ltac:(lia) 0 ltac:(lia)) as (b & Hb & Ho).
  rewrite Z.add_0_r in Hb, Ho. exists b. split; assumption.
Qed.

Lemma rta_acc_lits : forall Σ m, ART_A Σ m -> Forall (fun r => acc bsegs m (fst r) (snd r)) ACC_LITS.
Proof.
  intros Σ m HA. unfold ACC_LITS.
  repeat (apply Forall_cons; [cbv beta; cbn [fst snd];
    match goal with |- acc _ _ ?a ?n => apply (rta_acc_static_cs Σ m HA (a, a + n)); [unfold CS_ACC; solve [repeat (first [left; reflexivity | right])] | cbn; lia | cbn; lia] end|]).
  apply Forall_nil.
Qed.

