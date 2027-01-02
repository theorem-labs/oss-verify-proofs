(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO04.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO04.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO04.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO04.v: its leaves_mbind, renamed L_bind, without the condition on the answers and with another proof; the rest is new. *)
(* Allocator balance, part 1: empty groups.
   A group is empty when every slot is available or freed. [EMP s]: no two distinct empty groups share a size
   class. [Mono s s']: every group empty in s' was an empty group of the same class, under the same key, in s.
   This file: the framework, and malloc's leaves satisfy Mono (so malloc preserves EMP). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0q YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition gempty (am : ameta) : Prop :=
0 <= am_last am /\ forall i, 0 <= i <= am_last am -> Z.testbit (Z.lor (am_avail am) (am_freed am)) i = true.
Definition EMP (s : astate) : Prop :=
forall q1 a1 q2 a2, lookup_used s q1 = Some a1 -> lookup_used s q2 = Some a2 ->
am_sc a1 = am_sc a2 -> gempty a1 -> gempty a2 -> q1 = q2.
Definition Mono (s s' : astate) : Prop :=
forall q am', lookup_used s' q = Some am' -> gempty am' ->
exists am, lookup_used s q = Some am /\ am_sc am = am_sc am' /\ gempty am.

Lemma Mono_refl s : Mono s s.
Proof. intros q am H HE. exists am. auto. Qed.
Lemma Mono_trans s1 s2 s3 : Mono s1 s2 -> Mono s2 s3 -> Mono s1 s3.
Proof.
intros H12 H23 q a3 L3 E3. destruct (H23 q a3 L3 E3) as (a2 & L2 & S2 & E2).
destruct (H12 q a2 L2 E2) as (a1 & L1 & S1 & E1). exists a1. split; [exact L1|]. split; [congruence | exact E1].
Qed.
Lemma EMP_Mono s s' : EMP s -> Mono s s' -> EMP s'.
Proof.
intros HE HM q1 a1 q2 a2 L1 L2 Hsc E1 E2.
destruct (HM q1 a1 L1 E1) as (b1 & K1 & S1 & F1). destruct (HM q2 a2 L2 E2) as (b2 & K2 & S2 & F2).
eapply HE; [exact K1 | exact K2 | congruence | exact F1 | exact F2].
Qed.
Lemma lookup_used_metas s s' : st_metas s' = st_metas s -> forall q, lookup_used s' q = lookup_used s q.
Proof. intros E q. unfold lookup_used. rewrite E. reflexivity. Qed.
Lemma Mono_metas s s' : st_metas s' = st_metas s -> Mono s s'.
Proof. intros E q am L HE. rewrite (lookup_used_metas s s' E) in L. exists am. auto. Qed.

(** * mlookup after mupdate *)
Lemma sptr_eqb_true p q : sptr_eqb p q = true <-> p = q.
Proof.
destruct p as [r o], q as [r' o']. cbn. rewrite andb_true_iff, Nat.eqb_eq, Z.eqb_eq.
split; [intros [-> ->]; reflexivity | intros E; injection E as -> ->; auto].
Qed.
Lemma sptr_eqb_refl p : sptr_eqb p p = true.
Proof. apply sptr_eqb_true. reflexivity. Qed.
Lemma mlookup_mupdate l p x q :
mlookup (mupdate l p x) q = if sptr_eqb q p then Some x else mlookup l q.
Proof.
induction l as [|[k y] t IH]; cbn; [reflexivity|].
destruct (sptr_eqb p k) eqn:Epk.
- apply sptr_eqb_true in Epk. subst k. cbn. destruct (sptr_eqb q p); reflexivity.
- cbn. rewrite IH. destruct (sptr_eqb q k) eqn:Eqk; [|reflexivity].
apply sptr_eqb_true in Eqk. subst k. destruct (sptr_eqb q p) eqn:Eqp; [|reflexivity].
apply sptr_eqb_true in Eqp. subst p. rewrite sptr_eqb_refl in Epk. discriminate.
Qed.
Definition upd (s : astate) (p : sptr) (x : mslot) : astate := set_metas (mupdate (st_metas s) p x) s.
Lemma lookup_used_upd s p x q :
lookup_used (upd s p x) q = if sptr_eqb q p then match x with MUsed am => Some am | _ => None end else lookup_used s q.
Proof. unfold lookup_used, upd. cbn [st_metas set_metas]. rewrite mlookup_mupdate. destruct (sptr_eqb q p); reflexivity. Qed.
Lemma Mono_upd s p x :
(forall am', x = MUsed am' -> gempty am' -> exists am, lookup_used s p = Some am /\ am_sc am = am_sc am' /\ gempty am) ->
Mono s (upd s p x).
Proof.
intros H q am' L HE. rewrite lookup_used_upd in L. destruct (sptr_eqb q p) eqn:E.
- apply sptr_eqb_true in E. subst q. destruct x as [| |a]; try discriminate. injection L as <-. exact (H a eq_refl HE).
- exists am'. auto.
Qed.
Lemma Mono_upd_nonused s p x : (forall am, x <> MUsed am) -> Mono s (upd s p x).
Proof. intros H. apply Mono_upd. intros am' E. exfalso. exact (H am' E). Qed.
Lemma Mono_upd_ne s p am' : ~ gempty am' -> Mono s (upd s p (MUsed am')).
Proof. intros H. apply Mono_upd. intros a E HE. exfalso. injection E as <-. exact (H HE). Qed.
Lemma Mono_upd_same s p am am' : lookup_used s p = Some am -> am_sc am' = am_sc am ->
(gempty am' -> gempty am) -> Mono s (upd s p (MUsed am')).
Proof. intros L S G. apply Mono_upd. intros a E HE. injection E as <-. exists am. auto. Qed.

(** * Bits *)
Lemma testbit_sub_lowbit a i : Z.testbit (a - lowbit a) i = true -> Z.testbit a i = true.
Proof.
unfold lowbit. rewrite Z.sub_nocarry_ldiff.
- rewrite Z.ldiff_spec. intros H. apply andb_true_iff in H. apply H.
- apply Z.bits_inj'. intros n Hn. rewrite Z.ldiff_spec, !Z.land_spec, Z.bits_0.
destruct (Z.testbit a n), (Z.testbit (- a) n); reflexivity.
Qed.
Lemma gempty_take am : gempty (am_set_avail (am_avail am - lowbit (am_avail am)) am) -> gempty am.
Proof.
unfold gempty, am_set_avail. cbn. intros [H0 H]. split; [exact H0|]. intros i Hi.
specialize (H i Hi). rewrite Z.lor_spec in H |- *. apply orb_true_iff in H. apply orb_true_iff.
destruct H as [H|H]; [left; apply testbit_sub_lowbit; exact H | right; exact H].
Qed.
Lemma Mono_take s p am : lookup_used s p = Some am ->
Mono s (upd s p (MUsed (am_set_avail (am_avail am - lowbit (am_avail am)) am))).
Proof. intros L. eapply Mono_upd_same; [exact L | reflexivity | apply gempty_take]. Qed.
Lemma odd_ones_m1 k : 0 <= k -> Z.odd (ones k - 1) = false.
Proof.
intros Hk. unfold ones. replace (2 ^ (k + 1) - 1 - 1) with (2 * (2 ^ k - 1)).
- rewrite Z.odd_mul. reflexivity.
- rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma odd_ones_diff c a : 0 <= a -> 0 <= c -> Z.odd (ones c - ones a) = false.
Proof.
intros Ha Hc. unfold ones. replace (2 ^ (c + 1) - 1 - (2 ^ (a + 1) - 1)) with (2 * (2 ^ c - 2 ^ a)).
- rewrite Z.odd_mul. reflexivity.
- rewrite !Z.pow_add_r by lia. lia.
Qed.
Lemma install_nonempty prv nxt mem cnt aidx sc ml sl :
(aidx < 0 -> cnt - 1 < 0) ->
~ gempty (mkAMeta prv nxt mem (ones aidx - 1) (ones (cnt - 1) - ones aidx) (cnt - 1) sc ml aidx sl).
Proof.
intros Ha [H0 H]. cbn in H0, H. specialize (H 0 ltac:(lia)).
assert (0 <= aidx) by (destruct (Z.ltb_spec aidx 0); lia).
rewrite Z.lor_spec, !Z.bit0_odd in H. rewrite odd_ones_m1, odd_ones_diff in H by lia. discriminate.
Qed.
Lemma direct_nonempty mem ml sl : ~ gempty (mkAMeta None None mem 0 0 0 63 ml 0 sl).
Proof. intros [_ H]. specialize (H 0 ltac:(cbn; lia)). cbn in H. discriminate. Qed.

(** * leaves combinators and the presE family *)
Lemma L_bind {A B} (P : A * astate -> Prop) (Q : B * astate -> Prop) (m : M A) (f : A -> M B) s :
leaves P (m s) -> (forall a s', P (a, s') -> leaves Q (f a s')) -> leaves Q (bind m f s).
Proof.
intros Hm Hf. unfold bind. eapply leaves_ibind; [exact Hm|]. intros [a s'] H. exact (Hf a s' H).
Qed.
Definition presE {A} (m : M A) : Prop := forall s, leaves (fun r => Mono s (snd r)) (m s).
Definition presM {A} (m : M A) : Prop := forall s, leaves (fun r => st_metas (snd r) = st_metas s) (m s).
Lemma presM_presE {A} (m : M A) : presM m -> presE m.
Proof. intros H s. eapply leaves_mono; [|apply H]. intros [a s'] E. apply Mono_metas. exact E. Qed.
Lemma presE_bind {A B} (m : M A) (k : A -> M B) : presE m -> (forall a, presE (k a)) -> presE (bind m k).
Proof.
intros Hm Hk s. eapply L_bind; [apply Hm|]. intros a s' H1. eapply leaves_mono; [|apply Hk].
intros [b s2] H2. cbn in *. eapply Mono_trans; [exact H1 | exact H2].
Qed.
Lemma presM_bind {A B} (m : M A) (k : A -> M B) : presM m -> (forall a, presM (k a)) -> presM (bind m k).
Proof.
intros Hm Hk s. eapply L_bind; [apply Hm|]. intros a s' H1. eapply leaves_mono; [|apply Hk].
intros [b s2] H2. cbn in *. congruence.
Qed.
Lemma presE_bind_get {B} (k : astate -> M B) : (forall s, leaves (fun r => Mono s (snd r)) (k s s)) -> presE (bind get k).
Proof. intros H s. exact (H s). Qed.
Lemma presM_bind_get {B} (k : astate -> M B) : (forall s, leaves (fun r => st_metas (snd r) = st_metas s) (k s s)) -> presM (bind get k).
Proof. intros H s. exact (H s). Qed.
Lemma presM_ret {A} (a : A) : presM (ret a). Proof. intros s. reflexivity. Qed.
Lemma presM_get : presM get. Proof. intros s. reflexivity. Qed.
Lemma presM_fail {A} f : presM (@fail A f). Proof. intros s. exact I. Qed.
Lemma presM_massert b x : presM (massert b x). Proof. intros s. destruct b; [reflexivity | exact I]. Qed.
Lemma presM_mcheck b x : presM (mcheck b x). Proof. intros s. destruct b; [reflexivity | exact I]. Qed.
Lemma presM_modify f : (forall s, st_metas (f s) = st_metas s) -> presM (modify f). Proof. intros H s. apply H. Qed.
Lemma presM_askz q : presM (askz q). Proof. intros s. cbn. intros z _. reflexivity. Qed.
Lemma presM_ask q : presM (ask q). Proof. intros s. cbn. intros z _. reflexivity. Qed.
Lemma presE_upd_get {A} (k : astate -> option (sptr * mslot)) (a : A) :
(forall s, match k s with Some (p, x) => Mono s (upd s p x) | None => True end) ->
presE (fun s => match k s with Some (p, x) => IRet (a, upd s p x) | None => IFail (FModel 0) end).
Proof. intros H s. specialize (H s). destruct (k s) as [[p x]|]; [exact H | exact I]. Qed.

Lemma LM_bind {A B} s0 (m : M A) (k : A -> M B) s : st_metas s = st_metas s0 -> presM m ->
(forall a s', st_metas s' = st_metas s0 -> leaves (fun r => st_metas (snd r) = st_metas s0) (k a s')) ->
leaves (fun r => st_metas (snd r) = st_metas s0) (bind m k s).
Proof. intros H0 Hm Hk. eapply L_bind; [apply Hm|]. intros a s' H1. apply Hk. cbn in H1. congruence. Qed.
Lemma LM_one {A} s0 (m : M A) s : st_metas s = st_metas s0 -> presM m ->
leaves (fun r => st_metas (snd r) = st_metas s0) (m s).
Proof. intros H0 Hm. eapply leaves_mono; [|apply Hm]. intros [a s'] H. cbn in *. congruence. Qed.
Create HintDb presM.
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

Lemma M_step_seq : presM step_seq. Proof. unfold step_seq. intros s. cbn. destruct (st_seq s =? 255); reflexivity. Qed.
Lemma M_record_seq sc : presM (record_seq sc). Proof. unfold record_seq. destruct (bounce_idx sc); intros s; reflexivity. Qed.
Lemma M_account_bounce sc : presM (account_bounce sc).
Proof. unfold account_bounce. destruct (bounce_idx sc); intros s; cbn; [destruct (_ && _)|]; reflexivity. Qed.
Lemma M_decay_bounces sc : presM (decay_bounces sc).
Proof. unfold decay_bounces. destruct (bounce_idx sc); intros s; cbn; [destruct (_ =? 0)|]; reflexivity. Qed.
Lemma M_set_usage_of sc v : presM (set_usage_of sc v). Proof. intros s. reflexivity. Qed.
Lemma M_new_region k len : presM (new_region k len). Proof. intros s. reflexivity. Qed.
Lemma M_upd_region r f : presM (upd_region r f). Proof. intros s. reflexivity. Qed.
Lemma M_get_head h : presM (get_head h). Proof. intros s. destruct h; reflexivity. Qed.
Lemma M_set_head h v : presM (set_head h v). Proof. intros s. destruct h; reflexivity. Qed.
Lemma M_getm p : presM (getm p). Proof. unfold getm. intros s. cbn. destruct (mlookup (st_metas s) p) as [[| |]|]; cbn; auto. Qed.
Lemma M_get_links p : presM (get_links p). Proof. unfold get_links. intros s. cbn. destruct (mlookup (st_metas s) p); cbn; auto. Qed.
#[local] Hint Resolve M_step_seq M_record_seq M_account_bounce M_decay_bounces M_set_usage_of M_new_region
M_upd_region M_get_head M_set_head M_getm M_get_links : presM.
Lemma M_area_from_brk : presM area_from_brk.
Proof. unfold area_from_brk. intros s. cbn. destruct (_ && _); [|reflexivity]. destruct (st_brk s); mgo. Qed.
Lemma M_area_from_mmap : presM area_from_mmap.
Proof. unfold area_from_mmap. intros s. cbn. destruct (_ =? 0); [|reflexivity]. mgo. Qed.
Lemma M_open_area nu : presM (open_area nu).
Proof. unfold open_area. intros s. cbn. mgo. Qed.
#[local] Hint Resolve M_area_from_brk M_area_from_mmap M_open_area : presM.

(** * Steps that write metas *)
Lemma E_setslot_nonused p x : (forall am, x <> MUsed am) -> presE (setslot p x).
Proof. intros H s. apply Mono_upd_nonused. exact H. Qed.
Lemma E_set_links p pr nx : presE (set_links p pr nx).
Proof.
intros s. unfold set_links, bind, get. cbn. destruct (mlookup (st_metas s) p) as [x|] eqn:E; [|exact I].
cbn. apply Mono_upd. intros am' Ex HE. destruct x as [a b| |a]; cbn in Ex; try discriminate.
injection Ex as <-. exists a. unfold lookup_used. rewrite E. split; [reflexivity|]. split; [reflexivity|].
destruct HE as [H0 H]. split; [exact H0|]. exact H.
Qed.
Lemma E_set_prev p pr : presE (set_prev p pr).
Proof. unfold set_prev. apply presE_bind; [apply presM_presE, M_get_links | intros; apply E_set_links]. Qed.
Lemma E_set_next p nx : presE (set_next p nx).
Proof. unfold set_next. apply presE_bind; [apply presM_presE, M_get_links | intros; apply E_set_links]. Qed.
Lemma L_presE {A B} s0 (m : M A) (k : A -> M B) s :
Mono s0 s -> presE m -> (forall a s', Mono s0 s' -> leaves (fun r => Mono s0 (snd r)) (k a s')) ->
leaves (fun r => Mono s0 (snd r)) (bind m k s).
Proof. intros H0 Hm Hk. eapply L_bind; [apply Hm|]. intros a s' H1. apply Hk. eapply Mono_trans; eauto. Qed.
Lemma LE_one {A} s0 (m : M A) s : Mono s0 s -> presE m -> leaves (fun r => Mono s0 (snd r)) (m s).
Proof. intros H0 Hm. eapply leaves_mono; [|apply Hm]. intros [a s'] H. cbn in *. eapply Mono_trans; eauto. Qed.
Create HintDb presE.
#[local] Hint Resolve E_set_links E_set_prev E_set_next : presE.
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
Lemma E_queue h m : presE (queue h m). Proof. unfold queue. ego. Qed.
Lemma E_dequeue h m : presE (dequeue h m).
Proof. unfold dequeue. ego. Qed.
Lemma E_dequeue_head h : presE (dequeue_head h).
Proof. unfold dequeue_head. apply presE_bind; [apply presM_presE, M_get_head|]. intros [m|]; [|apply presM_presE; mgo].
apply presE_bind; [apply E_dequeue | intros; apply presM_presE; mgo]. Qed.
#[local] Hint Resolve E_queue E_dequeue E_dequeue_head : presE.
Lemma E_free_meta m : presE (free_meta m).
Proof. unfold free_meta. apply presE_bind; [apply E_setslot_nonused; discriminate | intros; apply E_queue]. Qed.
#[local] Hint Resolve E_free_meta : presE.
Lemma E_alloc_meta : presE alloc_meta.
Proof.
unfold alloc_meta. apply presE_bind; [apply presM_presE; mgo|]. intros _.
apply presE_bind; [apply E_dequeue_head|]. intros [m|]; [apply presM_presE; mgo|].
apply presE_bind_get. intros s.
eapply L_bind; [apply presM_presE; destruct (0 <? st_avail_meta_count s); mgo|]. intros ok s1 H1. cbn [snd] in H1.
destruct (negb ok); [cbn; exact H1|].
cbn. eapply Mono_trans; [exact H1|].
match goal with |- Mono _ (set_metas (mupdate _ ?p ?y) ?x) =>
apply (Mono_trans s1 x); [apply Mono_metas; reflexivity | apply (Mono_upd_nonused x p y); discriminate] end.
Qed.
#[local] Hint Resolve E_alloc_meta : presE.

(** activate_group: Mono, and the returned mask is the group's avail field afterwards. *)
Definition ActP (s : astate) (m : sptr) (r : Z * astate) : Prop :=
Mono s (snd r) /\ exists am, lookup_used (snd r) m = Some am /\ am_avail am = fst r.
Lemma L_getm {B} (Q : B * astate -> Prop) p (k : ameta -> M B) s :
(forall am, lookup_used s p = Some am -> leaves Q (k am s)) -> leaves Q (bind (getm p) k s).
Proof.
intros H. unfold getm, bind, get. cbn. unfold lookup_used in H.
destruct (mlookup (st_metas s) p) as [[| |am]|]; cbn; try exact I. apply H. reflexivity.
Qed.
Lemma L_activate m s : leaves (ActP s m) (activate_group m s).
Proof.
unfold activate_group. apply L_getm. intros am L.
unfold massert. destruct (am_avail am =? 0) eqn:Ea; [|exact I]. apply Z.eqb_eq in Ea.
unfold bind, ret, setm, modify. cbn [ibind leaves]. unfold ActP. cbn [fst snd].
split.
- eapply Mono_upd_same; [exact L | reflexivity |].
unfold gempty, am_set_avail, am_set_freed. cbn [am_last am_avail am_freed]. intros [H0 H]. split; [exact H0|]. intros i Hi. specialize (H i Hi).
rewrite Ea, Z.lor_0_l. rewrite Z.lor_comm, Z.lor_ldiff_and in H. exact H.
- eexists. split; [unfold lookup_used; cbn [st_metas set_metas]; rewrite mlookup_mupdate, sptr_eqb_refl; reflexivity|]. reflexivity.
Qed.

(** try_avail *)

Lemma L_presM {A B} (Q : B * astate -> Prop) (m : M A) (k : A -> M B) s :
presM m -> (forall a s', st_metas s' = st_metas s -> leaves Q (k a s')) -> leaves Q (bind m k s).
Proof. intros Hm Hk. eapply L_bind; [apply Hm|]. intros a s' E. exact (Hk a s' E). Qed.

Lemma L_ret_Mono {A} s0 (a : A) s : Mono s0 s -> leaves (fun r => Mono s0 (snd r)) (ret a s).
Proof. intros H. exact H. Qed.
Lemma L_take s0 s p am {B} (k : unit -> M B) : Mono s0 s -> lookup_used s p = Some am ->
(forall s', Mono s0 s' -> leaves (fun r => Mono s0 (snd r)) (k tt s')) ->
leaves (fun r => Mono s0 (snd r)) (bind (setm p (am_set_avail (am_avail am - lowbit (am_avail am)) am)) k s).
Proof. intros H0 L Hk. apply Hk. eapply Mono_trans; [exact H0|]. apply Mono_take. exact L. Qed.

Lemma E_try_avail sc : presE (try_avail sc).
Proof.
intros s. unfold try_avail.
apply (L_presM _ _ _ _ (M_get_head _)). intros hd s1 E1. assert (H1 : Mono s s1) by (apply Mono_metas; exact E1). clear E1.
destruct hd as [m0|]; [|exact H1].
apply L_getm. intros am0 L0.
destruct (negb (am_avail am0 =? 0)).
{ apply (L_take s s1 m0 am0); [exact H1 | exact L0 |]. intros s' H'. exact H'. }
apply (L_presE s); [exact H1 | destruct (am_freed am0 =? 0); ego |]. intros om1 s2 H2.
destruct om1 as [m1|]; [|exact H2].
apply L_getm. intros am1 L1.
apply (L_presE s); [exact H2 | destruct (am_freed am1 =? ones (am_last am1)); ego |]. intros m2 s3 H3.
apply L_getm. intros am2 L2. cbv zeta.
eapply (L_bind (fun r => Mono s (snd r))).
{ destruct (Z.land (am_freed am2) (ones (am_aidx am2)) =? 0); [|exact H3].
destruct (negb (osptr_eqb (am_next am2) (Some m2))).
- destruct (am_next am2) as [nx|]; [|exact I]. apply (L_presE s); [exact H3 | ego |]. intros u s4 H4. exact H4.
- unfold bind at 1. cbn. eapply Mono_trans; [exact H3|]. eapply Mono_upd_same; [exact L2 | reflexivity |].
unfold gempty, am_set_aidx; cbn. tauto. }
intros m3 s4 H4.
eapply L_bind; [apply L_activate|]. intros mask s5 [H5 (am5 & L5 & A5)]. cbn [fst snd] in *.
pose proof (Mono_trans _ _ _ H4 H5) as H5'.
destruct (negb (mask =? 0)); [|exact I]. cbn.
apply L_getm. intros am3 L3. rewrite L5 in L3. injection L3 as <-.
apply (L_presM _ _ _ _ (M_decay_bounces _)). intros u s6 E6.
apply L_getm. intros am6 L6. rewrite (lookup_used_metas _ _ E6), L5 in L6. injection L6 as <-.
rewrite <- A5. apply (L_take s s6 m3 am5); [eapply Mono_trans; [exact H5' | apply Mono_metas; exact E6] | rewrite (lookup_used_metas _ _ E6); exact L5 |].
intros s' H'. exact H'.
Qed.
#[local] Hint Resolve E_try_avail : presE.

(** enframe: only a slot changes. *)
Lemma E_enframe g idx n ctr k : presE (enframe g idx n ctr k).
Proof.
intros s. unfold enframe. apply L_getm. intros am L.
apply (L_presM _ _ _ _ (presM_mcheck _ _)). intros u s1 E1.
eapply (L_bind (fun r => st_metas (snd r) = st_metas s1)).
{ destruct (_ =? 0); [reflexivity|]. destruct (ss_hdr (nth_slot am idx)) as [[h3 h16]|]; [reflexivity|].
eapply L_bind; [apply presM_askz|]. intros z s' E. exact E. }
intros off0 s2 E2. cbv zeta.
apply (L_presM _ _ _ _ (presM_massert _ _)). intros u3 s3 E3.
cbn [snd] in E2. assert (E : st_metas s3 = st_metas s) by congruence.
unfold bind at 1, setm, modify. cbn [ibind leaves snd].
apply (Mono_trans s s3); [apply Mono_metas; exact E|].
eapply Mono_upd_same.
- rewrite (lookup_used_metas s s3 E). exact L.
- reflexivity.
- unfold gempty, upd_slot, am_set_slots. cbn [am_last am_avail am_freed]. tauto.
Qed.
#[local] Hint Resolve E_enframe : presE.
Lemma M_mcheck' b x : presM (mcheck b x). Proof. apply presM_mcheck. Qed.

Lemma E_setm_ne p am' : ~ gempty am' -> presE (setm p am').
Proof. intros H s. exact (Mono_upd_ne s p am' H). Qed.
Lemma E_install m sc cnt aidx maplen mem sl : (aidx < 0 -> cnt - 1 < 0) -> presE (install_group m sc cnt aidx maplen mem sl).
Proof.
intros Ha. unfold install_group. apply presE_bind_get. intros s0.
eapply (L_presE s0); [apply Mono_refl | apply presM_presE, M_set_usage_of |]. intros u s1 H1.
eapply (L_presE s0); [exact H1 | apply E_setm_ne, install_nonempty, Ha |]. intros u2 s2 H2.
apply (LE_one s0); [exact H2 | apply E_queue].
Qed.

Lemma E_alloc_both : forall f,
(forall sc req, presE (alloc_slot f sc req)) /\ (forall sc req, presE (alloc_group f sc req)).
Proof.
induction f as [|f IH].
- split; intros sc req s; exact I.
- destruct IH as [IHs IHg]. split; intros sc req.
+ rewrite alloc_slot_S. apply presE_bind; [apply E_try_avail|]. intros first.
destruct (negb (first =? 0)); [apply presM_presE, presM_ret|].
apply presE_bind; [apply IHg|]. intros [g|]; apply presM_presE, presM_ret.
+ cbn [alloc_group]. apply presE_bind; [apply E_alloc_meta|]. intros [m|]; [|apply presM_presE, presM_ret].
apply presE_bind_get. intros s. cbv zeta.
match goal with |- leaves _ ((if ?c then _ else _) _) => destruct c end.
* eapply (L_presE s); [apply Mono_refl | ego |]. intros u1 s1 H1.
eapply (L_presE s); [exact H1 | apply presM_presE, M_step_seq |]. intros u2 s2 H2.
eapply (L_presE s); [exact H2 | apply presM_presE, presM_ask |]. intros ok s3 H3.
destruct (negb ok); [eapply (L_presE s); [exact H3 | apply E_free_meta | intros; assumption]|].
eapply (L_presE s); [exact H3 | apply presM_presE, M_new_region |]. intros r s4 H4.
unfold bind at 1, get. cbn [ibind]. unfold bind at 1, put. cbn [ibind].
eapply (L_presE s); [eapply Mono_trans; [exact H4 | apply Mono_metas; reflexivity] | apply E_install |].
{ cbv zeta. match goal with |- (if ?a <? 0 then _ else _) < 0 -> _ => destruct (Z.ltb_spec a 0); lia end. }
intros u s5 H5. exact H5.
* eapply (L_presE s); [apply Mono_refl | apply IHs |]. intros idx s1 H1.
destruct (idx <? 0); [eapply (L_presE s); [exact H1 | apply E_free_meta | intros; assumption]|].
eapply (L_presE s); [exact H1 | apply presM_presE, M_get_head |]. intros hj s2 H2.
destruct hj as [g|]; [|exact I].
eapply (L_presE s); [exact H2 | apply presM_presE, M_getm |]. intros amg s3 H3.
eapply (L_presE s); [exact H3 | apply presM_presE, presM_mcheck |]. intros u4 s4 H4.
unfold bind at 1, get. cbn [ibind].
eapply (L_presE s); [exact H4 | apply E_enframe |]. intros p s5 H5.
eapply (L_presE s); [exact H5 | apply E_install; lia |]. intros u6 s6 H6. exact H6.
Qed.

Theorem E_malloc n : presE (malloc n).
Proof.
intros s. unfold malloc. destruct (size_overflows n); [apply Mono_refl|].
destruct (MMAP_THRESHOLD <=? n).
- eapply (L_presE s); [apply Mono_refl | apply presM_presE, presM_ask |]. intros ok s1 H1.
destruct (negb ok); [exact H1|].
eapply (L_presE s); [exact H1 | apply presM_presE, M_new_region |]. intros r s2 H2.
eapply (L_presE s); [exact H2 | apply presM_presE, M_step_seq |]. intros u s3 H3.
eapply (L_presE s); [exact H3 | apply E_alloc_meta |]. intros og s4 H4.
destruct og as [g|].
+ unfold bind at 1. cbn [ibind setm modify]. unfold bind at 1, get. cbn [ibind]. unfold bind at 1, put. cbn [ibind].
eapply (L_presE s); [| apply E_enframe |].
{ eapply Mono_trans; [exact H4|]. eapply Mono_trans; [apply Mono_upd_ne, direct_nonempty | apply Mono_metas; reflexivity]. }
intros p s5 H5. exact H5.
+ eapply (L_presE s); [exact H4 | apply presM_presE, presM_ask |]. intros b s5 H5.
eapply (L_presE s); [exact H5 | apply presM_presE, M_upd_region |]. intros u6 s6 H6. exact H6.
- unfold bind at 1, get. cbn [ibind]. cbv zeta.
eapply (L_bind (fun r => Mono s (snd r))).
{ match goal with |- leaves _ (match ?g with _ => _ end s) => destruct g as [gm|] end; [|apply Mono_refl].
apply L_getm. intros am L. destruct (am_avail am =? 0); [apply Mono_refl|].
apply (L_take s s gm am); [apply Mono_refl | exact L |]. intros s' H'. exact H'. }
intros r s1 H1.
eapply (L_bind (fun x => Mono s (snd x))).
{ destruct r as [gi|]; [exact H1|].
eapply (L_presE s); [exact H1 | apply (proj1 (E_alloc_both NEST_FUEL)) |]. intros idx s2 H2.
destruct (idx <? 0); [exact H2|].
eapply (L_presE s); [exact H2 | apply presM_presE, M_get_head |]. intros hd s3 H3.
destruct hd; [exact H3 | exact I]. }
intros gi s2 H2. destruct gi as [[gm idx]|]; [|exact H2].
unfold bind at 1, get. cbn [ibind].
eapply (L_presE s); [exact H2 | apply E_enframe |]. intros p s3 H3. exact H3.
Qed.

Corollary malloc_cpath_Mono n s tr r s' : cpath (malloc n s) tr (r, s') -> Mono s s'.
Proof. intros Hp. exact (leaves_cpath _ _ _ _ (E_malloc n s) Hp). Qed.
Corollary malloc_cpath_EMP n s tr r s' : EMP s -> cpath (malloc n s) tr (r, s') -> EMP s'.
Proof. intros HE Hp. eapply EMP_Mono; [exact HE | eapply malloc_cpath_Mono; exact Hp]. Qed.
End a.
