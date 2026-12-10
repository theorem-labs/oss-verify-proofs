(* free_EMP, part 1: the per-class relation carried through nontrivial_free's recursion.
   [RelX X s s']: for each class c, either every empty group of class c in s' (outside X) was an empty group of
   class c under the same key in s (outside X), or s' has at most one empty group of class c (outside X). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal4b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.

Definition MonoC (X : list sptr) (c : Z) (s s' : astate) : Prop :=
forall q a', usedX X s' q a' -> am_sc a' = c -> gempty a' -> exists a, usedX X s q a /\ am_sc a = c /\ gempty a.
Definition AMOC (X : list sptr) (c : Z) (s : astate) : Prop :=
forall q1 a1 q2 a2, usedX X s q1 a1 -> usedX X s q2 a2 -> am_sc a1 = c -> am_sc a2 = c ->
gempty a1 -> gempty a2 -> q1 = q2.
Definition RelX (X : list sptr) (s s' : astate) : Prop := forall c, MonoC X c s s' \/ AMOC X c s'.

Lemma MonoC_refl X c s : MonoC X c s s.
Proof. intros q a H S E. exists a. auto. Qed.
Lemma MonoC_trans X c s1 s2 s3 : MonoC X c s1 s2 -> MonoC X c s2 s3 -> MonoC X c s1 s3.
Proof.
intros H12 H23 q a3 U3 S3 E3. destruct (H23 q a3 U3 S3 E3) as (a2 & U2 & S2 & E2). exact (H12 q a2 U2 S2 E2).
Qed.
Lemma AMOC_MonoC X c s s' : AMOC X c s -> MonoC X c s s' -> AMOC X c s'.
Proof.
intros HA HM q1 a1 q2 a2 U1 U2 S1 S2 E1 E2.
destruct (HM q1 a1 U1 S1 E1) as (b1 & V1 & T1 & F1). destruct (HM q2 a2 U2 S2 E2) as (b2 & V2 & T2 & F2).
exact (HA q1 b1 q2 b2 V1 V2 T1 T2 F1 F2).
Qed.
Lemma RelX_refl X s : RelX X s s.
Proof. intros c. left. apply MonoC_refl. Qed.
Lemma RelX_pre X s1 s2 s3 : (forall c, MonoC X c s1 s2) -> RelX X s2 s3 -> RelX X s1 s3.
Proof. intros H12 H23 c. destruct (H23 c) as [H|H]; [left; eapply MonoC_trans; eauto | right; exact H]. Qed.
Lemma RelX_post X s1 s2 s3 : RelX X s1 s2 -> (forall c, MonoC X c s2 s3) -> RelX X s1 s3.
Proof.
intros H12 H23 c. destruct (H12 c) as [H|H]; [left; eapply MonoC_trans; eauto | right; eapply AMOC_MonoC; eauto].
Qed.
Lemma RelX_EMP s s' : EMP s -> RelX [] s s' -> EMP s'.
Proof.
intros HE HR q1 a1 q2 a2 L1 L2 Hsc E1 E2.
assert (U1 : usedX [] s' q1 a1) by (apply usedX_nil; exact L1).
assert (U2 : usedX [] s' q2 a2) by (apply usedX_nil; exact L2).
destruct (HR (am_sc a1)) as [HM|HA].
- destruct (HM q1 a1 U1 eq_refl E1) as (b1 & V1 & T1 & F1). destruct (HM q2 a2 U2 (eq_sym Hsc) E2) as (b2 & V2 & T2 & F2).
  apply usedX_nil in V1, V2. eapply HE; [exact V1 | exact V2 | congruence | exact F1 | exact F2].
- exact (HA q1 a1 q2 a2 U1 U2 eq_refl (eq_sym Hsc) E1 E2).
Qed.

(** Mono on lookup_used gives MonoC for a larger exempt list. *)
Lemma lookup_used_usedX X s q a : usedX X s q a -> lookup_used s q = Some a.
Proof. intros H. destruct (usedX_MT _ _ _ _ H) as [M _]. unfold lookup_used. unfold MT in M. rewrite M. reflexivity. Qed.
Lemma usedX_of_lookup X s q a : memb q X = false -> lookup_used s q = Some a -> usedX X s q a.
Proof.
intros N L. apply usedX_intro; [exact N|]. unfold MT. unfold lookup_used in L.
destruct (mlookup (st_metas s) q) as [[| |b]|]; try discriminate. injection L as ->. reflexivity.
Qed.
Lemma Mono_MonoC X Y c s s' : (forall q, memb q Y = false -> memb q X = false) -> Mono s s' ->
forall q a', usedX Y s' q a' -> am_sc a' = c -> gempty a' -> exists a, usedX X s q a /\ am_sc a = c /\ gempty a.
Proof.
intros HXY HM q a' U S E. pose proof (usedX_MT _ _ _ _ U) as [_ N].
destruct (HM q a' (lookup_used_usedX _ _ _ _ U) E) as (a & L & Sa & Ea).
exists a. split; [apply usedX_of_lookup; [apply HXY; exact N | exact L]|]. split; congruence.
Qed.
Lemma memb_cons_false q g X : memb q (g :: X) = false -> memb q X = false.
Proof. rewrite memb_cons. intros H. apply orb_false_elim in H. exact (proj2 H). Qed.

(** gempty and the strip relation. *)
Lemma gempty_strip a b : strip a = strip b -> gempty a -> gempty b.
Proof.
intros E. pose proof (strip_fields _ _ E) as (_ & Av & Fr & La & _). unfold gempty. rewrite <- Av, <- Fr, <- La. tauto.
Qed.

(** The only way a group becomes empty when slot i is freed: its mask plus bit i is the full mask. *)
Lemma gempty_full_mask am b i :
masks_ok am -> 0 <= i <= am_last am -> Z.testbit (am_avail am) i = false -> Z.testbit (am_freed am) i = false ->
am_avail b = am_avail am -> am_last b = am_last am -> am_freed b = Z.lor (am_freed am) (bit i) ->
gempty b -> Z.lor (am_freed am) (am_avail am) + bit i = ones (am_last am).
Proof.
intros (Glast & _ & _ & Gav & Gfrn & _ & Gabove & _) Hi Hab Hfb Av La Fr [_ HE].
assert (Hm : Z.testbit (Z.lor (am_freed am) (am_avail am)) i = false) by (rewrite Z.lor_spec, Hab, Hfb; reflexivity).
rewrite (add_bit_lor _ i ltac:(lia) Hm).
apply bits_inj_nonneg. intros j Hj. rewrite testbit_ones by lia. rewrite !Z.lor_spec, testbit_bit by lia.
  destruct (Z_le_gt_dec j (am_last am)) as [Hle|Hgt].
  - specialize (HE j ltac:(rewrite La; lia)). rewrite Av, Fr, Z.lor_spec, Z.lor_spec, testbit_bit in HE by lia.
    replace ((0 <=? j) && (j <=? am_last am)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
    destruct (Z.testbit (am_freed am) j), (Z.testbit (am_avail am) j), (i =? j); cbn in HE |- *; auto.
  - destruct (Gabove j ltac:(lia)) as [A F]. rewrite A, F.
    replace (i =? j) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (j <=? am_last am) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r. reflexivity.
Qed.

(** Retention: a full-mask group kept by okay_to_free is its own ring successor. *)
Lemma okay_false_next s g am : okay_to_free s g am = false -> am_next am = Some g.
Proof.
unfold okay_to_free. destruct (_ || _); [discriminate|]. destruct (am_maplen am =? 0); [discriminate|].
destruct (am_next am) as [n|]; cbn; [|discriminate]. destruct (sptr_eqb n g) eqn:E; cbn; [|discriminate].
apply sptr_eqb_eq in E. subst. reflexivity.
Qed.

(** Bal4b's sole_others_full for Inv X R. *)
Theorem sole_others_fullX X R U s q am : Inv X R U s -> usedX X s q am -> am_next am = Some q -> 0 <= am_sc am < 48 ->
forall q2 a2, usedX X s q2 a2 -> am_sc a2 = am_sc am -> q2 <> q -> ~ gempty a2.
Proof.
intros HW Uq Hn Hsc q2 a2 U2 Hs2 Hne [H0 HG].
destruct (inv_rings HW) as (_ & HR & _). destruct (HR (am_sc am) Hsc) as (ms & Rg & Mem & Out & _).
assert (Iq : List.In q ms) by (apply (proj2 (Mem q am Uq eq_refl)); rewrite Hn; intros E; injection E as _ E; discriminate).
assert (Lk : alinks X s (am_sc am) q = Some (am_prev am, Some q)).
{ unfold alinks. pose proof Uq as Uq0. unfold usedX in Uq0. rewrite Uq0, Z.eqb_refl, Hn. reflexivity. }
pose proof (ring_self _ _ _ _ _ Rg Iq Lk) as ->.
destruct (Out q2 a2 U2 Hs2) as [A F]; [intros [E|[]]; apply Hne; symmetry; exact E|].
specialize (HG 0 ltac:(lia)). rewrite A, F in HG. discriminate.
Qed.

(** itok with a leaves fact. *)
Lemma itok_leaves_conj {A} (t : itree astate A) (Q P : A -> Prop) : itok t Q -> leaves P t -> itok t (fun a => Q a /\ P a).
Proof.
induction t as [a | q snap k IH | f]; cbn; intros H1 H2.
- split; assumption.
- destruct H1 as [Hr H1]. split; [exact Hr|]. intros z Hz. apply IH; auto.
- exact H1.
Qed.

(** presE for activate_group, and the hint databases of Bal2 (its hints are local). *)
Lemma E_activate h : presE (activate_group h).
Proof. intros s. eapply leaves_mono; [|apply L_activate]. intros r [H _]. exact H. Qed.
#[export] Hint Resolve M_step_seq M_record_seq M_account_bounce M_decay_bounces M_set_usage_of M_new_region
M_upd_region M_get_head M_set_head M_getm M_get_links : presM.
#[export] Hint Resolve E_set_links E_set_prev E_set_next E_queue E_dequeue E_dequeue_head E_free_meta E_activate : presE.
Ltac mstep :=
lazymatch goal with
| |- presM (bind get _) => apply presM_bind_get; intros ?
| |- presM (bind _ _) => apply presM_bind; [ | intros ? ]
| |- presM (ret _) => apply presM_ret
| |- presM get => apply presM_get
| |- presM (fail _) => apply presM_fail
| |- presM (massert _ _) => apply presM_massert
| |- presM (mcheck _ _) => apply presM_mcheck
| |- presM (askz _) => apply presM_askz
| |- presM (ask _) => apply presM_ask
| |- presM (modify _) => apply presM_modify; [ intros ?; reflexivity ]
| |- presM (match ?x with _ => _ end) => destruct x
| |- presM (if ?x then _ else _) => destruct x
| |- presM _ => solve [auto with presM]
| |- leaves ?P (bind (put ?s1) ?k ?s0) => change (leaves P (k tt s1))
| |- leaves ?P (bind get ?k ?s0) => change (leaves P (k s0 s0))
| |- leaves ?P (bind (modify ?f) ?k ?s0) => change (leaves P (k tt (f s0)))
| |- leaves (fun r => st_metas (snd r) = st_metas ?s0) (match ?x with _ => _ end _) => destruct x
| |- leaves (fun r => st_metas (snd r) = st_metas ?s0) ((if ?b then _ else _) _) => destruct b
| |- leaves (fun r => st_metas (snd r) = st_metas ?s0) (bind ?m ?k ?s) =>
eapply (LM_bind s0 m k s); [ cbn; first [reflexivity | assumption | congruence] | | intros ? ? ? ]
| |- leaves (fun r => st_metas (snd r) = st_metas ?s0) (?m ?s) =>
apply (LM_one s0 m s); [ cbn; first [reflexivity | assumption | congruence] | ]
| |- leaves _ (IFail _) => exact I
end.
Ltac mgo := repeat mstep.
Ltac estep :=
lazymatch goal with
| |- presE (bind get _) => apply presE_bind_get; intros ?
| |- presE (bind _ _) => apply presE_bind; [ | intros ? ]
| |- presE (match ?x with _ => _ end) => destruct x
| |- presE (if ?x then _ else _) => destruct x
| |- presE ?m => first [ solve [auto with presE] | apply presM_presE; solve [mgo] ]
| |- leaves ?P (bind get ?k ?s0) => change (leaves P (k s0 s0))
| |- leaves (fun r => Mono ?s0 (snd r)) (match ?x with _ => _ end _) => destruct x
| |- leaves (fun r => Mono ?s0 (snd r)) ((if ?b then _ else _) _) => destruct b
| |- leaves (fun r => Mono ?s0 (snd r)) (bind ?m ?k ?s) =>
eapply (L_presE s0 m k s); [ first [assumption | apply Mono_refl] | | intros ? ? ? ]
| |- leaves (fun r => Mono ?s0 (snd r)) (?m ?s) =>
apply (LE_one s0 m s); [ first [assumption | apply Mono_refl] | ]
| |- leaves _ (IFail _) => exact I
end.
Ltac ego := repeat estep.
