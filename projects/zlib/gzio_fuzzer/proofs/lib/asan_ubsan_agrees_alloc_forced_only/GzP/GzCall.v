(* SPDX-License-Identifier: MIT *)
(** * GzP.GzCall — carrying memory facts across a call

    After a callee returns, what the caller knew about memory survives where the callee's contract says
    memory is unchanged: inside the kept intervals ([GzContracts.keeps]), and above the stack pointer
    outside the client footprint ([GzEnvLaws.law_frame_above]).  Both give pointwise equality, which
    carries [rw_cells] / [bytes_at] / [u8arr] (their writability too: [wview] reads the memory
    pointwise). *)

(* Modified by Theorem Labs, 2026-12. Use the shared retained intervals of a gzip handle. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Retained.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** Machine bytes as model bytes and back. *)
Lemma Z_to_bv8_unsigned : forall (b : byte), Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma gz_bytes_unsigned : forall bs : list byte, gz_bytes (map bv_unsigned bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. unfold gz_bytes in *. cbn [map]. rewrite IH, Z_to_bv8_unsigned.
  reflexivity.
Qed.

Lemma unsigned_bytes_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map bv_unsigned bs).
Proof.
  induction bs as [|b bs IH]; [constructor|]. cbn [map]. constructor; [|exact IH].
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(** Two runs of pairwise disjoint intervals, each interval of one missing each of the other. *)
Lemma ivs_disjoint_app : forall L1 L2, ivs_disjoint L1 -> ivs_disjoint L2 ->
  Forall (fun jv => Forall (fun iv => snd iv <= fst jv \/ snd jv <= fst iv) L1) L2 -> ivs_disjoint (L1 ++ L2).
Proof.
  induction L1 as [|iv L1 IH]; intros L2 H1 H2 H12; cbn [app ivs_disjoint] in *; [exact H2|].
  destruct H1 as [Hiv H1]. split.
  - apply Forall_app. split; [exact Hiv|]. refine (Forall_impl _ _ H12). intros jv Hjv. exact (Forall_inv Hjv).
  - apply IH; [exact H1| exact H2|]. refine (Forall_impl _ _ H12). intros jv Hjv. exact (Forall_inv_tail Hjv).
Qed.

Section Pointwise.
Variable segs : list Segment.

(** [m'] agrees with [m] on [A, A + n). *)
Definition agree_on (m m' : mem) (A n : Z) : Prop :=
  forall x : word, A <= bv_unsigned x < A + n -> m' x = m x.

Lemma bytes_at_agree : forall m m' A bs,
  bytes_at segs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at segs m' A bs.
Proof.
  intros m m' A bs (Ha & Hl & Hb) Hag. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite Hag.
  - apply Hb. exact Hi.
  - rewrite wa_unsigned by lia. lia.
Qed.

Lemma wr_at_agree : forall m m' A n,
  wr_at segs m A n -> agree_on m m' A n -> wr_at segs m' A n.
Proof.
  intros m m' A n (Ha & Hl & Hw) Hag. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hag.
  - specialize (Hw i Hi). unfold wview in Hw. exact Hw.
  - rewrite wa_unsigned by lia. lia.
Qed.

Lemma rw_cells_agree : forall m m' A cs,
  rw_cells segs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> rw_cells segs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] Hag. split; [split; [exact Hwf|]|].
  - eapply bytes_at_agree; [exact Hb|]. rewrite cells_bytes_length by assumption. exact Hag.
  - eapply wr_at_agree; [exact Hw| exact Hag].
Qed.

Lemma u8arr_agree : forall m m' A bs,
  u8arr segs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> u8arr segs m' A bs.
Proof.
  intros m m' A bs [Hb Hw] Hag. split; [eapply bytes_at_agree; eauto| eapply wr_at_agree; eauto].
Qed.

(** Kept intervals agree. *)
Lemma keeps_agree : forall K m m' A n,
  keeps segs K m m' -> (forall x, A <= x < A + n -> ~ outside K x) -> agree_on m m' A n.
Proof. intros K m m' A n. exact (Retained.range outside (fun m x => wview segs m x <> None) K m m' A n). Qed.

(** One interval of [K] covers [A, A + n). *)
Lemma inside_K : forall K A n lo hi,
  In (lo, hi) K -> lo <= A -> A + n <= hi -> forall x, A <= x < A + n -> ~ outside K x.
Proof.
  induction K as [|[lo' hi'] K IH]; intros A n lo hi Hin H1 H2 x Hx Ho; [destruct Hin|].
  destruct Hin as [E|Hin].
  - inversion E; subst lo' hi'. destruct Ho as [Ho _]. apply Ho. lia.
  - destruct Ho as [_ Ho]. exact (IH A n lo hi Hin H1 H2 x Hx Ho).
Qed.

(** [keeps] composes: a function tracks the regions it must leave alone from its entry. *)
Lemma keeps_refl : forall K m, keeps segs K m m.
Proof. intros K m. exact (Retained.refl outside (fun m x => wview segs m x <> None) K m). Qed.

Lemma keeps_trans : forall K m1 m2 m3, keeps segs K m1 m2 -> keeps segs K m2 m3 -> keeps segs K m1 m3.
Proof. intros K m1 m2 m3. exact (Retained.trans outside (fun m x => wview segs m x <> None) K m1 m2 m3). Qed.

Lemma keeps_sub : forall K K' m m', keeps segs K m m' -> (forall x, ~ outside K' x -> ~ outside K x) ->
  keeps segs K' m m'.
Proof. intros K K' m m'. exact (Retained.restrict outside (fun m x => wview segs m x <> None) K K' m m'). Qed.

Lemma munch_keeps : forall W K m m', munch W m m' -> wmono segs m m' ->
  (forall x, ~ outside K x -> outside W x) -> keeps segs K m m'.
Proof. intros W K m m'. exact (Retained.from_writes outside (fun m x => wview segs m x <> None) W K m m'). Qed.

Lemma keeps_agree_iv : forall K m m' A n lo hi, keeps segs K m m' -> In (lo, hi) K -> lo <= A -> A + n <= hi ->
  agree_on m m' A n.
Proof. intros K m m' A n lo hi Hk Hin H1 H2. eapply keeps_agree; [exact Hk|]. eapply inside_K; eauto. Qed.

(** Every interval of [K] misses [lo, hi). *)
Lemma outside_one_of : forall K lo hi, Forall (fun iv => snd iv <= lo \/ hi <= fst iv) K ->
  forall x, ~ outside K x -> outside [(lo, hi)] x.
Proof.
  induction K as [|[a b] K IH]; intros lo hi HF x Hx; cbn in *.
  - exfalso. apply Hx. exact I.
  - apply Forall_cons_iff in HF. destruct HF as [H1 H2]. cbn in H1.
    destruct (Z_le_gt_dec a x); destruct (Z_lt_ge_dec x b).
    + split; [lia| exact I].
    + apply (IH lo hi H2). intros Ho. apply Hx. split; [lia| exact Ho].
    + apply (IH lo hi H2). intros Ho. apply Hx. split; [lia| exact Ho].
    + apply (IH lo hi H2). intros Ho. apply Hx. split; [lia| exact Ho].
Qed.

(** Every interval of [K] lies inside one of [K']. *)
Lemma not_outside_sub : forall K K',
  Forall (fun iv => exists jv, In jv K' /\ fst jv <= fst iv /\ snd iv <= snd jv) K ->
  forall x, ~ outside K x -> ~ outside K' x.
Proof.
  induction K as [|[a b] K IH]; intros K' HF x Hx; cbn in *.
  - exfalso. apply Hx. exact I.
  - apply Forall_cons_iff in HF. destruct HF as [(jv & Hin & H1 & H2) HF]. cbn in H1, H2.
    destruct (Z_le_gt_dec a x); destruct (Z_lt_ge_dec x b).
    + destruct jv as [c d]. cbn in H1, H2. apply (inside_K K' x 1 c d Hin); lia.
    + apply (IH K' HF). intros Ho. apply Hx. split; [lia| exact Ho].
    + apply (IH K' HF). intros Ho. apply Hx. split; [lia| exact Ho].
    + apply (IH K' HF). intros Ho. apply Hx. split; [lia| exact Ho].
Qed.

Lemma outside_mem : forall W lo hi x, In (lo, hi) W -> outside W x -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros lo hi x Hin Ho; [destruct Hin|].
  destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [inversion E; subst; exact H1| exact (IH _ _ _ Hin H2)].
Qed.

Lemma not_outside_in : forall K x, ~ outside K x -> exists lo hi, In (lo, hi) K /\ lo <= x < hi.
Proof.
  induction K as [|[lo hi] K IH]; intros x Hx; cbn in Hx; [exfalso; apply Hx; exact I|].
  destruct (Z_le_gt_dec lo x); destruct (Z_lt_ge_dec x hi).
  - exists lo, hi. split; [left; reflexivity| lia].
  - destruct (IH x) as (a & b & Hin & Hab); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists a, b. split; [right; exact Hin| exact Hab].
  - destruct (IH x) as (a & b & Hin & Hab); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists a, b. split; [right; exact Hin| exact Hab].
  - destruct (IH x) as (a & b & Hin & Hab); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists a, b. split; [right; exact Hin| exact Hab].
Qed.

(** What a write confined to [W] leaves alone. *)
Lemma disj_all_keeps : forall W K m m', munch W m m' -> wmono segs m m' -> disj_all W K -> keeps segs K m m'.
Proof.
  intros W K m m' Hm Hw Hd. apply (munch_keeps W K m m' Hm Hw). intros x Hx.
  destruct (not_outside_in K x Hx) as (lo & hi & Hin & Hlh).
  unfold disj_all in Hd. rewrite Forall_forall in Hd. specialize (Hd _ Hin). cbn [fst snd] in Hd.
  apply (disjoint_outside W lo (hi - lo) x Hd). lia.
Qed.

Lemma disj_all_shrink : forall lo hi lo' hi' K, disj_all [(lo, hi)] K -> lo <= lo' -> hi' <= hi ->
  disj_all [(lo', hi')] K.
Proof.
  intros lo hi lo' hi' K H H1 H2. unfold disj_all in *. refine (Forall_impl _ _ H). intros [a b] Hab.
  cbn [fst snd disjoint_from] in Hab |- *. destruct Hab as [Hab _]. split; [lia| exact I].
Qed.

(** [keeps] of a sublist, of a concatenation. *)
Lemma keeps_incl : forall K K' m m', keeps segs K m m' -> incl K' K -> keeps segs K' m m'.
Proof.
  intros K K' m m' H Hi x Hx. apply H. destruct (not_outside_in _ _ Hx) as (lo & hi & Hin & Hlh).
  exact (inside_K K (bv_unsigned x) 1 lo hi (Hi _ Hin) ltac:(lia) ltac:(lia) (bv_unsigned x) ltac:(lia)).
Qed.

Lemma keeps_app : forall K1 K2 m m', keeps segs K1 m m' -> keeps segs K2 m m' -> keeps segs (K1 ++ K2) m m'.
Proof.
  intros K1 K2 m m' H1 H2 x Hx. destruct (not_outside_in _ _ Hx) as (lo & hi & Hin & Hlh).
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - apply H1. exact (inside_K K1 (bv_unsigned x) 1 lo hi Hin ltac:(lia) ltac:(lia) (bv_unsigned x) ltac:(lia)).
  - apply H2. exact (inside_K K2 (bv_unsigned x) 1 lo hi Hin ltac:(lia) ltac:(lia) (bv_unsigned x) ltac:(lia)).
Qed.

(** Eight unknown bytes are a word. *)
Lemma rw_cells_cb8_c8 : forall m A pre bs post, length bs = 8%nat ->
  rw_cells segs m A (pre ++ CB 8 bs :: post) -> rw_cells segs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre bs post L [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [exact I| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. rewrite le8_le_bytes_to_word by exact L. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

Lemma rw_cells_prefix : forall m A cs1 cs2, rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1.
Proof.
  intros m A cs1 cs2 [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 _].
  rewrite cells_size_app in Hw. destruct Hw as (HA & HN & HW).
  split; [split; [exact W1| exact B1]|]. split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
Qed.

Lemma rw_cells_app_intro : forall m A cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite L1. exact B2.
  - rewrite cells_size_app. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** A store into one cell of a [rw_cells] run, with what it leaves alone. *)
Lemma store_cell : forall m A cs k c c' W,
  rw_cells segs m A cs -> cell_at cs k = Some c -> csize c' = csize c -> cell_wf c' -> mem_inv segs m ->
  inside W (A + Z.of_nat k) (Z.of_nat (csize c)) ->
  rw_cells segs (write_to_mem m (wa (A + Z.of_nat k)) (cbytes c')) A (cell_upd cs k c')
  /\ munch W m (write_to_mem m (wa (A + Z.of_nat k)) (cbytes c'))
  /\ wmono segs m (write_to_mem m (wa (A + Z.of_nat k)) (cbytes c'))
  /\ mem_inv segs (write_to_mem m (wa (A + Z.of_nat k)) (cbytes c')).
Proof.
  intros m A cs k c c' W Hr Hk Hsz Hwf Hmi Hin.
  pose proof (rw_cells_bound segs m A cs Hr) as Hb. pose proof (cell_at_bound _ _ _ Hk) as Hkb.
  split; [eapply rw_cells_write; eauto|].
  split.
  - apply munch_write; [apply munch_refl| lia| |].
    + rewrite cbytes_length by exact Hwf. rewrite Hsz. lia.
    + rewrite cbytes_length by exact Hwf. rewrite Hsz. exact Hin.
  - split; [apply wmono_write, wmono_refl|].
    apply mem_inv_store_cbytes; [exact Hmi| exact Hwf|]. rewrite Hsz.
    eapply rw_cells_store_ok; eauto.
Qed.

End Pointwise.
