(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
Local Open Scope Z_scope.

Section Keep.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

Definition pot_keep (f f' : option G) : Prop :=
  forall g g', f = Some g -> f' = Some g' ->
    g_mode g' = g_mode g
    /\ (g_mode g = GZ_WRITE ->
        s_ain (g_strm g') = s_ain (g_strm g) /\ g_seek g' = g_seek g /\ g_skip g' = g_skip g
        /\ s_z (g_strm g') = s_z (g_strm g) /\ g_size g' = g_size g /\ x_pos (g_x g') = x_pos (g_x g)).

(** A fresh handle: no pending input, no seek's skip, no stream state. *)
Definition pot_fresh (f : option G) : Prop :=
  forall g, f = Some g -> s_ain (g_strm g) = 0 /\ gz_skp g = 0 /\ s_z (g_strm g) = ZNone.

Lemma pot_keep_refl : forall f, pot_keep f f.
Proof. intros f g g' E E'. rewrite E in E'. injection E' as <-. split; [reflexivity | intros _; tauto]. Qed.

(** A write handle's size and position across [pot_keep]. *)
Lemma pot_keep_size : forall (f f' : option G) g g', pot_keep f f' -> f = Some g -> f' = Some g' ->
  g_mode g = GZ_WRITE -> g_mode g' = GZ_WRITE /\ g_size g' = g_size g /\ x_pos (g_x g') = x_pos (g_x g).
Proof.
  intros f f' g g' H E E' W. destruct (H g g' E E') as (EM & HW). destruct (HW W) as (_ & _ & _ & _ & ES & EP).
  rewrite EM. split; [exact W | split; [exact ES | exact EP]].
Qed.

End Keep.

Section Pot.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variables (C K : Z) (phi : DS -> Z).

(** A write handle's potential; 0 for any other handle or none. *)
Definition cr_potw (f : option G) : Z :=
  match f with Some g => if g_mode g =? GZ_WRITE then gz_Phi C K phi g else 0 | None => 0 end.

Lemma cr_potw_none : cr_potw None = 0.
Proof. reflexivity. Qed.

Lemma cr_potw_other : forall g, g_mode g <> GZ_WRITE -> cr_potw (Some g) = 0.
Proof. intros g H. cbn. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma cr_potw_write : forall g, g_mode g = GZ_WRITE -> cr_potw (Some g) = gz_Phi C K phi g.
Proof. intros g H. cbn. rewrite H, Z.eqb_refl. reflexivity. Qed.

(** The same handle, or one of the same mode with no more [gz_Phi], has no more potential. *)

(** [pot_keep]: no more potential, for a live handle that stays live and a NULL one that stays NULL (as
    [GzContracts.gz_step] and the handle relation [gzf] say). *)
Lemma pot_keep_le : forall f f' : option G, pot_keep f f' -> (f' = None -> f = None) ->
  (forall g', f' = Some g' -> exists g, f = Some g) -> cr_potw f' <= cr_potw f.
Proof.
  intros [g|] [g'|] H L1 L2; cbn; try lia.
  - destruct (H g g' eq_refl eq_refl) as (EM & HW). rewrite EM.
    destruct (Z.eqb_spec (g_mode g) GZ_WRITE) as [EW|NW]; [| lia].
    destruct (HW EW) as (E1 & E2 & E3 & E4 & _).
    unfold gz_Phi, gz_pot, gz_pend, gz_skp, gz_phi, gz_ind. rewrite E1, E2, E3, E4. lia.
  - discriminate (L1 eq_refl).
  - destruct (L2 g' eq_refl) as (g & E). discriminate E.
Qed.

(** [pot_fresh]: no potential. *)
Lemma pot_fresh_0 : forall f : option G, pot_fresh f -> cr_potw f = 0.
Proof.
  intros [g|] H; cbn; [| reflexivity]. destruct (H g eq_refl) as (E1 & E2 & E3).
  destruct (g_mode g =? GZ_WRITE); [| reflexivity].
  unfold gz_Phi, gz_pot, gz_pend, gz_phi, gz_ind. rewrite E1, E2, E3. cbn. lia.
Qed.

(** The write APIs' refund is the potential (GzCreditA's [cr_backo], 0 on a non-write handle since fix (B)). *)

Hypothesis HC : 0 <= C.
Hypothesis HK : 0 <= K.
Hypothesis Hphi : forall d, 0 <= phi d.

(** A handle with nonnegative pending input and skip has nonnegative potential, at most its refund ([cr_backo]). *)
Lemma cr_potw_nonneg : forall f : option G,
  (forall g, f = Some g -> 0 <= s_ain (g_strm g) /\ 0 <= g_skip g) -> 0 <= cr_potw f.
Proof using HC HK Hphi.
  intros [g|] H; cbn; [| lia]. destruct (H g eq_refl) as (H1 & H2).
  destruct (g_mode g =? GZ_WRITE); [exact (gz_Phi_nonneg C K phi HC HK Hphi g H1 H2) | lia].
Qed.

Lemma cr_potw_le_back : forall f : option G,
  (forall g, f = Some g -> 0 <= s_ain (g_strm g) /\ 0 <= g_skip g) -> cr_potw f <= cr_backo C K phi f.
Proof using HC HK Hphi.
  intros [g|] H; cbn; [| lia]. destruct (H g eq_refl) as (H1 & H2). unfold cr_back.
  pose proof (gz_Phi_nonneg C K phi HC HK Hphi g H1 H2).
  destruct (g_mode g =? GZ_WRITE); lia.
Qed.

End Pot.
