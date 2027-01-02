(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs.
Local Open Scope Z_scope.

Section Credit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable C : Z.
Variable K : Z.
Variable phi : DS -> Z.
Variable PHI0 : Z.

(** A handle's deflate potential: [phi] of its deflate state, 0 without one. *)
Definition gz_phi (g : G) : Z := match s_z (g_strm g) with ZDef d => phi d | _ => 0 end.

(** A pending seek's zeros. *)
Definition gz_skp (g : G) : Z := if g_seek g =? 0 then 0 else g_skip g.

(** 1 when input is pending. *)
Definition gz_ind (g : G) : Z := if s_ain (g_strm g) =? 0 then 0 else 1.

(** What a handle still has to compress: its pending input, and a pending seek's zeros. *)
Definition gz_pend (g : G) : Z := s_ain (g_strm g) + gz_skp g.

(** A handle's potential in bytes. *)
Definition gz_pot (g : G) : Z := gz_pend g + gz_phi g.

(** A handle's potential in credits: [C] a byte of [gz_pot], [K] more a seek zero, [K] when input is pending. *)
Definition gz_Phi (g : G) : Z := C * gz_pot g + K * gz_skp g + K * gz_ind g.

(** gz_init's part when nothing is allocated yet: its credit and the fresh state's potential. *)
Definition cr_alloc (cri : Z) (g : G) : Z := if g_size g =? 0 then cri + C * PHI0 else 0.

(** Every write-side call's refund: its result's potential. *)
Definition cr_back (g : G) : Z := gz_Phi g.

(** gz_comp once the buffers exist: the potential, and [K] unless input is pending (then the potential holds it). *)
Definition cr_comp (g : G) : Z := gz_Phi g + K * (1 - gz_ind g).

(** A call on [n] new bytes once the buffers exist (gz_zero's [len] zeros): the potential, [C + K] a byte. *)
Definition cr_bytes (g : G) (n : Z) : Z := gz_Phi g + (C + K) * n.

(** The same in general: gz_init's part as well (gz_comp; gz_zero; gz_write, gzfwrite and gzputs at the bytes
    written). *)
Definition cr_compa (cri : Z) (g : G) : Z := cr_alloc cri g + cr_comp g.
Definition cr_bytesa (cri : Z) (g : G) (n : Z) : Z := cr_alloc cri g + cr_bytes g n.

(** gzflush: the potential, its gz_comp's [K], and gz_init's part twice: its gz_zero and its gz_comp may each run
    gz_init as far as their statements say (gz_zero's post does not say that it allocated), though only one does. *)
Definition cr_flusha (cri : Z) (g : G) : Z := cr_alloc cri g + cr_alloc cri g + gz_Phi g + K.

(** gz_zero no longer clears a seek flag before it runs (1.4
    has none: the model's seek is a ghost of [skip <> 0]), and its loop sets [avail_in] to the next zeros BEFORE
    gz_comp and takes them off [skip] only AFTER it.  So gz_comp is charged and refunded on the handle's potential
    WITHOUT the pending seek ([gz_PhiN]: the seek's (C + K) * skip is not gz_comp's to spend or give back: gz_comp
    never changes [skip]), and gz_zero is charged once ([cr_zero]: the potential without the seek, and the seek's
    zeros at C + K each, whatever the ghost says); each of its rounds pays C * k + K from the seek's own share, and
    the k zeros it then takes off [skip] give back (C + K) * k.  With no pending seek every N form is the old one
    ([cr_compN_skp0], [cr_backN_skp0]). *)
Definition gz_PhiN (g : G) : Z := C * (s_ain (g_strm g) + gz_phi g) + K * gz_ind g.
Definition cr_compN (g : G) : Z := gz_PhiN g + K * (1 - gz_ind g).
Definition cr_compaN (cri : Z) (g : G) : Z := cr_alloc cri g + cr_compN g.
Definition cr_backN (g : G) : Z := gz_PhiN g.
Definition cr_zero (g : G) : Z := gz_PhiN g + (C + K) * g_skip g.
Definition cr_zeroa (cri : Z) (g : G) : Z := cr_alloc cri g + cr_zero g.

Definition cr_backo (f : option G) : Z :=
  match f with Some g => if g_mode g =? GZ_WRITE then cr_back g else 0 | None => 0 end.
Definition cr_byteso (cri : Z) (f : option G) (n : Z) : Z :=
  match f with Some g => if g_mode g =? GZ_WRITE then cr_bytesa cri g n else 0 | None => 0 end.
Definition cr_flusho (cri : Z) (f : option G) : Z :=
  match f with Some g => if g_mode g =? GZ_WRITE then cr_flusha cri g else 0 | None => 0 end.

(** The three forms by the handle's mode. *)
Lemma cr_backo_write : forall g, g_mode g = GZ_WRITE -> cr_backo (Some g) = cr_back g.
Proof using. intros g H. unfold cr_backo. rewrite H, Z.eqb_refl. reflexivity. Qed.


Lemma cr_byteso_write : forall cri g n, g_mode g = GZ_WRITE -> cr_byteso cri (Some g) n = cr_bytesa cri g n.
Proof using. intros cri g n H. unfold cr_byteso. rewrite H, Z.eqb_refl. reflexivity. Qed.

Lemma cr_byteso_other : forall cri g n, g_mode g <> GZ_WRITE -> cr_byteso cri (Some g) n = 0.
Proof using. intros cri g n H. unfold cr_byteso. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma cr_flusho_write : forall cri g, g_mode g = GZ_WRITE -> cr_flusho cri (Some g) = cr_flusha cri g.
Proof using. intros cri g H. unfold cr_flusho. rewrite H, Z.eqb_refl. reflexivity. Qed.

Lemma cr_flusho_other : forall cri g, g_mode g <> GZ_WRITE -> cr_flusho cri (Some g) = 0.
Proof using. intros cri g H. unfold cr_flusho. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Hypothesis HC : 0 <= C.
Hypothesis HK : 0 <= K.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.

Lemma gz_phi_nonneg : forall g, 0 <= gz_phi g.
Proof using Hphi. intros g. unfold gz_phi. destruct (s_z (g_strm g)); [lia| apply Hphi| lia]. Qed.

Lemma gz_ind_range : forall g, 0 <= gz_ind g <= 1.
Proof using. intros g. unfold gz_ind. destruct (s_ain (g_strm g) =? 0); lia. Qed.

Lemma gz_skp_nonneg : forall g, 0 <= g_skip g -> 0 <= gz_skp g.
Proof using. intros g H. unfold gz_skp. destruct (g_seek g =? 0); lia. Qed.

Lemma gz_pot_nonneg : forall g, 0 <= s_ain (g_strm g) -> 0 <= g_skip g -> 0 <= gz_pot g.
Proof using Hphi.
  intros g H1 H2. pose proof (gz_phi_nonneg g). pose proof (gz_skp_nonneg g H2). unfold gz_pot, gz_pend. lia.
Qed.

Lemma gz_Phi_nonneg : forall g, 0 <= s_ain (g_strm g) -> 0 <= g_skip g -> 0 <= gz_Phi g.
Proof using HC HK Hphi.
  intros g H1 H2. pose proof (gz_pot_nonneg g H1 H2). pose proof (gz_skp_nonneg g H2). pose proof (gz_ind_range g).
  unfold gz_Phi. nia.
Qed.

(** A handle step that adds [k] to the pending input and keeps the seek and the deflate state. *)
Lemma gz_pot_eq : forall g g' k,
  s_ain (g_strm g') = s_ain (g_strm g) + k -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  s_z (g_strm g') = s_z (g_strm g) -> gz_pot g' = gz_pot g + k.
Proof using. intros g g' k E1 E2 E3 E4. unfold gz_pot, gz_pend, gz_skp, gz_phi. rewrite E1, E2, E3, E4. lia. Qed.

Lemma gz_Phi_eq : forall g g' k,
  s_ain (g_strm g') = s_ain (g_strm g) + k -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  s_z (g_strm g') = s_z (g_strm g) -> gz_Phi g' = gz_Phi g + C * k + K * (gz_ind g' - gz_ind g).
Proof using.
  intros g g' k E1 E2 E3 E4. unfold gz_Phi. rewrite (gz_pot_eq g g' k E1 E2 E3 E4).
  assert (Es : gz_skp g' = gz_skp g) by (unfold gz_skp; rewrite E2, E3; reflexivity). rewrite Es. ring.
Qed.

Lemma cr_alloc_nonneg : forall cri g, 0 <= cri -> 0 <= cr_alloc cri g.
Proof using HC HPHI0. intros cri g Hc. unfold cr_alloc. destruct (g_size g =? 0); nia. Qed.

(** The walks' invariant is [R0 - CT + W <= rt_credit] (entry credit [R0], the call's whole cost [CT], [R0 - CT]
    nonnegative, [W] the work left in credits: the handle's potential and [C + K] for each byte still to come).
    [cr_fit]: a callee charged [X] fits; [cr_after]: after it gives back [Y], the invariant holds with [Y] for
    [X]. *)
Lemma cr_fit : forall R0 CT Rc X A, 0 <= A -> 0 <= R0 - CT -> R0 - CT + (X + A) <= Rc -> X <= Rc.
Proof using. intros R0 CT Rc X A HA H0 H1. lia. Qed.

Lemma cr_after : forall R0 CT Rc R3 X Y A,
  R0 - CT + (X + A) <= Rc -> Rc - X + Y <= R3 -> R0 - CT + (Y + A) <= R3.
Proof using. intros R0 CT Rc R3 X Y A H1 H2. lia. Qed.

(** The invariant with no more work left (a step that moves work between its parts). *)
Lemma cr_less : forall R0 CT Rc W W', W' <= W -> R0 - CT + W <= Rc -> R0 - CT + W' <= Rc.
Proof using. intros R0 CT Rc W W' HW H. lia. Qed.

(** The invariant leaves the credit nonnegative (a callee that costs nothing). *)
Lemma cr_rt : forall R0 CT Rc W, 0 <= W -> 0 <= R0 - CT -> R0 - CT + W <= Rc -> 0 <= Rc.
Proof using. intros R0 CT Rc W HW H0 H. lia. Qed.

(** gz_init's step: it spends at most [cri <= ci], and the fresh state's potential [ph] is at most [PHI0]. *)
Lemma cr_init : forall R0 CT R1 ci cri W ph,
  cri <= ci -> ph <= PHI0 -> ci + C * PHI0 + W <= CT -> R0 - cri <= R1 -> R0 - CT + (W + C * ph) <= R1.
Proof using HC. intros R0 CT R1 ci cri W ph H1 H2 H3 H4. nia. Qed.

(** A round that moves [k] of the bytes to come into [in] (from [s] pending, flag [i]; [k] at least 1, or 0 with
    the flag unchanged): the work left does not grow, and the gz_comp after it is prepaid. *)
Lemma cr_round : forall P R s k i i',
  0 <= s -> 0 <= k -> 0 <= i <= 1 -> 0 <= i' <= 1 -> (k = 0 -> i' <= i) ->
  P + C * (k - s) + K * (i' - i) + (C + K) * (R - k) <= P + (C + K) * R.
Proof using HC HK.
  intros P R s k i i' Hs Hk Hi Hi' H0.
  destruct (Z.eq_dec k 0) as [->|Hk1]; [specialize (H0 eq_refl); nia| nia].
Qed.

(** [cr_round] on handles: [g'] has [k] bytes moved in and [s] of [g]'s pending input dropped. *)
Lemma cr_move : forall g g' s k R, 0 <= s -> 0 <= k ->
  s_ain (g_strm g') = s_ain (g_strm g) + (k - s) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  s_z (g_strm g') = s_z (g_strm g) -> (k = 0 -> gz_ind g' <= gz_ind g) ->
  gz_Phi g' + (C + K) * (R - k) <= gz_Phi g + (C + K) * R.
Proof using HC HK.
  intros g g' s k R Hs Hk E1 E2 E3 E4 H0. rewrite (gz_Phi_eq g g' (k - s) E1 E2 E3 E4).
  apply cr_round; [lia| lia| apply gz_ind_range| apply gz_ind_range| exact H0].
Qed.

(** The API terms are nonnegative (a pure callee before the work: its credit premise). *)
Lemma cr_byteso_nonneg : forall cri g n, 0 <= cri -> 0 <= n -> 0 <= s_ain (g_strm g) -> 0 <= g_skip g ->
  0 <= cr_byteso cri (Some g) n.
Proof using HC HK Hphi HPHI0.
  intros cri g n Hc Hn H1 H2. unfold cr_byteso. destruct (g_mode g =? GZ_WRITE); [| lia]. unfold cr_bytesa, cr_bytes.
  pose proof (cr_alloc_nonneg cri g Hc). pose proof (gz_Phi_nonneg g H1 H2). nia.
Qed.

Lemma cr_flusho_nonneg : forall cri g, 0 <= cri -> 0 <= s_ain (g_strm g) -> 0 <= g_skip g ->
  0 <= cr_flusho cri (Some g).
Proof using HC HK Hphi HPHI0.
  intros cri g Hc H1 H2. unfold cr_flusho. destruct (g_mode g =? GZ_WRITE); [| lia]. unfold cr_flusha.
  pose proof (cr_alloc_nonneg cri g Hc). pose proof (gz_Phi_nonneg g H1 H2). lia.
Qed.

(** gz_init's part of a handle a callee returns: none once the entry handle had its buffers. *)
Lemma cr_alloc_le : forall cri g g1, 0 <= cri -> (g_size g <> 0 -> g_size g1 = g_size g) ->
  cr_alloc cri g1 <= cr_alloc cri g.
Proof using HC HPHI0.
  intros cri g g1 Hc H. unfold cr_alloc.
  destruct (Z.eqb_spec (g_size g) 0) as [E|N]; destruct (Z.eqb_spec (g_size g1) 0) as [E1|N1]; try nia.
  all: exfalso; apply N1; rewrite (H N); exact N.
Qed.

(** gz_comp costs at most its refund's potential and [K] more. *)
Lemma cr_comp_le : forall g, cr_comp g <= cr_back g + K.
Proof using HK. intros g. unfold cr_comp, cr_back. pose proof (gz_ind_range g). nia. Qed.

(** gzflush's gz_comp on its entry handle, a write handle (gzflush returns at once on any other), fits its
    budget. *)
Lemma cr_compa_le_flush : forall cri g, 0 <= cri -> g_mode g = GZ_WRITE -> cr_compa cri g <= cr_flusho cri (Some g).
Proof using HC HK HPHI0.
  intros cri g Hc HW. rewrite (cr_flusho_write cri g HW). unfold cr_compa, cr_comp, cr_flusha.
  pose proof (cr_alloc_nonneg cri g Hc). pose proof (gz_ind_range g). nia.
Qed.

(** An API call that returns its handle unchanged gives back no more than it was charged (on a write handle the
    potential and more; on any other, 0 and 0). *)
Lemma cr_backo_le : forall cri f n, 0 <= cri -> 0 <= n -> cr_backo f <= cr_byteso cri f n.
Proof using HC HK HPHI0.
  intros cri [g|] n Hc Hn; [| cbn; lia]. unfold cr_backo, cr_byteso.
  destruct (g_mode g =? GZ_WRITE); [| lia]. unfold cr_back, cr_bytesa, cr_bytes.
  pose proof (cr_alloc_nonneg cri g Hc). nia.
Qed.


Lemma cr_backo_le_flush : forall cri f, 0 <= cri -> cr_backo f <= cr_flusho cri f.
Proof using HC HK HPHI0.
  intros cri [g|] Hc; [| cbn; lia]. unfold cr_backo, cr_flusho.
  destruct (g_mode g =? GZ_WRITE); [| lia]. unfold cr_back, cr_flusha. pose proof (cr_alloc_nonneg cri g Hc). lia.
Qed.

(** gz_comp on pending input costs just the potential. *)
Lemma cr_comp_pend : forall g, s_ain (g_strm g) <> 0 -> cr_comp g = gz_Phi g.
Proof using. intros g H. unfold cr_comp, gz_ind. rewrite (proj2 (Z.eqb_neq _ 0) H). ring. Qed.

(** The 1.4 N forms (see [gz_PhiN]). *)
Lemma gz_Phi_split : forall g, gz_Phi g = gz_PhiN g + (C + K) * gz_skp g.
Proof using. intros g. unfold gz_Phi, gz_PhiN, gz_pot, gz_pend. ring. Qed.

Lemma gz_PhiN_skp0 : forall g, gz_skp g = 0 -> gz_PhiN g = gz_Phi g.
Proof using. intros g H. rewrite gz_Phi_split, H. ring. Qed.

Lemma cr_compN_skp0 : forall g, gz_skp g = 0 -> cr_compN g = cr_comp g.
Proof using. intros g H. unfold cr_compN, cr_comp. rewrite (gz_PhiN_skp0 g H). reflexivity. Qed.

Lemma cr_compaN_skp0 : forall cri g, gz_skp g = 0 -> cr_compaN cri g = cr_compa cri g.
Proof using. intros cri g H. unfold cr_compaN, cr_compa. rewrite (cr_compN_skp0 g H). reflexivity. Qed.

Lemma cr_backN_skp0 : forall g, gz_skp g = 0 -> cr_backN g = cr_back g.
Proof using. intros g H. exact (gz_PhiN_skp0 g H). Qed.

(** No pending skip at all: every N form is the old one. *)
Lemma gz_skp_skip0 : forall g, g_skip g = 0 -> gz_skp g = 0.
Proof using. intros g H. unfold gz_skp. rewrite H. destruct (g_seek g =? 0); reflexivity. Qed.

(** A counted seek (the ghost set whenever skip <> 0): gz_zero's charge is the potential. *)
Lemma cr_zero_counted : forall g, gz_skp g = g_skip g -> cr_zero g = gz_Phi g.
Proof using. intros g H. unfold cr_zero. rewrite gz_Phi_split, H. reflexivity. Qed.

Lemma cr_zeroa_counted : forall cri g, gz_skp g = g_skip g -> cr_zeroa cri g = cr_alloc cri g + gz_Phi g.
Proof using. intros cri g H. unfold cr_zeroa. rewrite (cr_zero_counted g H). reflexivity. Qed.

(** gz_comp's N charge never exceeds the old one. *)
Lemma cr_compN_le : forall g, 0 <= g_skip g -> cr_compN g <= cr_comp g.
Proof using HC HK.
  intros g Hs. unfold cr_compN, cr_comp. rewrite gz_Phi_split.
  pose proof (gz_skp_nonneg g Hs). nia.
Qed.

(** One zero round: [k] zeros put in [avail_in] (with none pending) cost C * k + K more than the potential without
    the seek, and the seek's share pays it while [k <= skip]. *)
Lemma cr_round14 : forall gN k s, 1 <= k <= s -> gN + C * k + K <= gN + (C + K) * s.
Proof using HC HK. intros gN k s H. nia. Qed.

(** ... and the k zeros taken off [skip] afterwards give back at least what the round cost. *)
Lemma cr_after14 : forall k, 1 <= k -> C * k + K <= (C + K) * k.
Proof using HC HK. intros k H. nia. Qed.

End Credit.
