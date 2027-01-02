(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0t.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0t.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the refused munmap branch keeps the region). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0t.v: its nontrivial_free_spec adapted to track RelX across nontrivial_free in the ZERO12V proof. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal4b Bal5a.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.

(** free_EMP, part 2: nontrivial_free carries RelX. The proof is YO0t's nontrivial_free_spec with RelX added. *)
Lemma usedX_metas X s s' q a : st_metas s' = st_metas s -> (usedX X s' q a <-> usedX X s q a).
Proof. intros E. unfold usedX, MTX, MT. rewrite E. tauto. Qed.
Lemma RelX_metas X s s' : st_metas s' = st_metas s -> RelX X s s'.
Proof. intros E c. left. intros q a U S G. exists a. split; [apply (usedX_metas X s s' q a E); exact U | auto]. Qed.
Lemma gempty_upd_slot am i x : gempty (upd_slot am i x) -> gempty am.
Proof. unfold gempty, upd_slot, am_set_slots. cbn [am_last am_avail am_freed]. tauto. Qed.
Lemma MonoC_upd_same Y c s g a a' : usedX Y s g a -> am_sc a' = am_sc a -> (gempty a' -> gempty a) ->
MonoC Y c s (upd_meta g (MUsed a') s).
Proof.
intros Ua S G q b Ub Sb Eb. apply usedX_upd in Ub. destruct Ub as [(-> & _ & E) | (Hne & Ub)].
- injection E as <-. exists a. split; [exact Ua|]. split; [congruence | apply G; exact Eb].
- exists b. auto.
Qed.
Lemma fin_em (f : Z -> bool) (n : nat) :
(forall i, 0 <= i < Z.of_nat n -> f i = true) \/ exists i, 0 <= i < Z.of_nat n /\ f i = false.
Proof.
induction n as [|n IH]; [left; intros i Hi; lia|].
destruct IH as [H|(i & Hi & Fi)]; [|right; exists i; split; [lia | exact Fi]].
destruct (f (Z.of_nat n)) eqn:E.
- left. intros i Hi. destruct (Z.eq_dec i (Z.of_nat n)) as [->|Hne]; [exact E | apply H; lia].
- right. exists (Z.of_nat n). split; [lia | exact E].
Qed.
Lemma gempty_em a : gempty a \/ ~ gempty a.
Proof.
destruct (Z_lt_le_dec (am_last a) 0) as [Hl|Hl]; [right; intros [H _]; lia|].
destruct (fin_em (fun i => Z.testbit (Z.lor (am_avail a) (am_freed a)) i) (Z.to_nat (am_last a + 1))) as [H|(i & Hi & Fi)].
- left. split; [exact Hl|]. intros i Hi. apply H. lia.
- right. intros [_ H]. rewrite (H i ltac:(lia)) in Fi. discriminate.
Qed.
Lemma RelX_retain X s s1 g am am2 i :
(forall q a', usedX X s1 q a' -> exists a, usedX X s q a /\ strip a' = strip a) ->
strip am2 = strip am ->
(gempty (am_set_freed (Z.lor (am_freed am2) (bit i)) am2) ->
 forall q a, usedX X s q a -> am_sc a = am_sc am -> q <> g -> ~ gempty a) ->
RelX X s (upd_meta g (MUsed (am_set_freed (Z.lor (am_freed am2) (bit i)) am2)) s1).
Proof.
intros Bwd Hst Hsole c. pose proof (strip_fields _ _ Hst) as (_ & _ & _ & _ & Esc & _).
set (nw := am_set_freed (Z.lor (am_freed am2) (bit i)) am2).
assert (Back : forall q a', usedX X (upd_meta g (MUsed nw) s1) q a' -> q <> g ->
  exists a, usedX X s q a /\ am_sc a = am_sc a' /\ (gempty a' -> gempty a)).
{ intros q a' U Hne. apply usedX_upd in U. destruct U as [(E & _) | (_ & U)]; [contradiction|].
  destruct (Bwd q a' U) as (a & Ua & Ea). pose proof (strip_fields _ _ Ea) as (_ & _ & _ & _ & S & _).
  exists a. split; [exact Ua|]. split; [congruence|]. apply gempty_strip. exact Ea. }
assert (Ug : forall a', usedX X (upd_meta g (MUsed nw) s1) g a' -> a' = nw).
{ intros a' U. apply usedX_upd in U. destruct U as [(_ & _ & E) | (Hne & _)]; [injection E as <-; reflexivity | contradiction]. }
destruct (gempty_em nw) as [Hg|Hg].
- destruct (Z.eq_dec c (am_sc am)) as [->|Hc].
  + right. assert (Only : forall q a', usedX X (upd_meta g (MUsed nw) s1) q a' -> am_sc a' = am_sc am -> gempty a' -> q = g).
    { intros q a' U S G. destruct (sptr_eq_dec q g) as [->|Hne]; [reflexivity|]. exfalso.
      destruct (Back q a' U Hne) as (a & Ua & Sa & Ga). apply (Hsole Hg q a Ua ltac:(congruence) Hne). apply Ga. exact G. }
    intros q1 a1 q2 a2 U1 U2 S1 S2 G1 G2. rewrite (Only q1 a1 U1 S1 G1), (Only q2 a2 U2 S2 G2). reflexivity.
  + left. intros q a' U S G. destruct (sptr_eq_dec q g) as [->|Hne].
    * exfalso. rewrite (Ug a' U) in S. subst nw. cbn in S. apply Hc. rewrite <- S. exact Esc.
    * destruct (Back q a' U Hne) as (a & Ua & Sa & Ga). exists a. split; [exact Ua|]. split; [congruence | apply Ga; exact G].
- left. intros q a' U S G. destruct (sptr_eq_dec q g) as [->|Hne].
  + exfalso. rewrite (Ug a' U) in G. exact (Hg G).
  + destruct (Back q a' U Hne) as (a & Ua & Sa & Ga). exists a. split; [exact Ua|]. split; [congruence | apply Ga; exact G].
Qed.
Theorem nontrivial_free_RelX fuel : forall X U s g i am (Q : option (nat * Z) * astate -> Prop),
Inv X (Some (g, i)) U s -> usedX X s g am -> (forall c, 0 <= U c) ->
((am_prev am, am_next am) <> (None, None) -> active_hd s (am_sc am) <> Some g -> am_freed am <> 0) ->
(fneed (am_sc am) <= fuel)%nat ->
(forall r, nf_post X U s r -> RelX X s (snd r) -> Q r) ->
itok (nontrivial_free fuel g i s) Q.
Proof.
induction fuel as [|f IH]; intros X U s g i am Q HI Hu HU HR2g Hf HQ.
{ exfalso. unfold fneed in Hf. destruct (am_sc am <? 48) eqn:E; [apply Z.ltb_lt in E|]; lia. }
pose proof (usedX_MT _ _ _ _ Hu) as [Mg NXg]. pose proof (MT_Some_In_keys _ _ _ Mg) as Kg.
destruct (inv_reserved HI g i eq_refl) as (am' & Hu' & Hi & Hfr & Hal). pose proof (usedX_fun _ _ _ _ _ Hu' Hu) as ->.
pose proof (inv_groups HI g am Hu) as G. pose proof G as ((Glast & Gaidx & Glen & Gav & Gfrn & Gdisj & Gabove & Gavp & Gfra) & Gml & Gsl & Gcl & Gmp & Gns).
assert (Hscr : am_sc am = 63 \/ 0 <= am_sc am < 48) by (destruct Gcl as [(C & _) | (C & _)]; [left | right]; exact C).
cbn fix beta iota delta [nontrivial_free].
mbinds. eapply itok_getm; [exact Mg|]. msimp. mbinds. apply itok_get. msimp. cbn zeta.
set (sc := am_sc am) in *. set (mask := Z.lor (am_freed am) (am_avail am)).
destruct ((mask + bit i =? ones (am_last am)) && okay_to_free s g am) eqn:Hcond.
-
apply andb_prop in Hcond as [Hmask Hok]. apply Z.eqb_eq in Hmask.
pose proof (frameless_of_mask X U s g i am HI Hu Hmask) as Hnofr.
set (U1 := fun c => U c + contrib X s c g).
mbinds.
match goal with |- itok (?mm s) _ =>
assert (STEP1 : itok (mm s) (fun r => let s1 := snd r in
Inv (g :: X) None U1 s1 /\ MT s1 g = Some (MUsed (am_set_links None None am)) /\
st_usage s1 = st_usage s /\ st_regions s1 = st_regions s /\ corr X s s1 /\
(forall q a, usedX (g :: X) s1 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0) /\
(forall q, (forall a, usedX X s q a -> am_sc a <> sc) -> q <> g -> MT s1 q = MT s q) /\ ub_same s s1)) end.
{ destruct (am_next am) as [nx|] eqn:Enx.
- assert (Hsc : 0 <= sc < 48).
{ destruct Hscr as [H63|H]; [|exact H]. exfalso. destruct (inv_rings HI) as (_ & _ & D). destruct (D g am Hu H63) as [_ E]. rewrite Enx in E. discriminate. }
mbinds. apply itok_massert; [apply Z.ltb_lt; lia|]. msimp. mbinds. apply itok_get_head. msimp.
change (nth (Z.to_nat sc) (st_active s) None) with (active_hd s sc).
mbinds. eapply (dequeue_exempt_spec X (Some (g, i)) U s sc g am); [exact HI | exact Hsc | exact Hu | reflexivity | rewrite Enx; intros E; discriminate | exact Hnofr | intros p j E; injection E; auto |].
intros s1 HI1 Sb1 Mg1 EH1 Mo1 Bwd1 Hk1 Hnew1 UB1. msimp. mbinds. apply itok_get_head. msimp.
change (nth (Z.to_nat sc) (st_active s1) None) with (active_hd s1 sc).
pose proof Sb1 as (_&_&_&_&_&_&_&_&_&Eus1&_&_&_&_&Erg1&_&EK1).
assert (C1 : forall q a, usedX (g :: X) s1 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0).
{ intros q a Hq. destruct (Bwd1 q a Hq) as (_ & a0 & H0 & E). pose proof (strip_fields _ _ E) as (Em&_&_&_&_&Eml&_).
exists a0. auto. }
assert (Cr1 : corr X s s1).
{ intros q a Hq. destruct (sptr_eq_dec q g) as [->|Hne].
- pose proof (usedX_MT _ _ _ _ Hq) as [M _]. rewrite Mg1 in M. injection M as <-. exists am.
split; [exact Hu|]. destruct am; split; reflexivity.
- apply C1. apply usedX_cons; assumption. }
assert (POST1 : forall s1', Inv (g :: X) None U1 s1' ->
(exists h x, s1' = upd_meta h x s1 /\ h <> g /\
(exists ah ah', x = MUsed ah' /\ usedX (g :: X) s1 h ah /\ am_sc ah = sc /\ am_mem ah' = am_mem ah /\ am_maplen ah' = am_maplen ah /\
blocks_of h ah' = blocks_of h ah)) \/ s1' = s1 ->
let s1 := s1' in
Inv (g :: X) None U1 s1 /\ MT s1 g = Some (MUsed (am_set_links None None am)) /\
st_usage s1 = st_usage s /\ st_regions s1 = st_regions s /\ corr X s s1 /\
(forall q a, usedX (g :: X) s1 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0) /\
(forall q, (forall a, usedX X s q a -> am_sc a <> sc) -> q <> g -> MT s1 q = MT s q) /\ ub_same s s1).
{ intros s1' HI1' Hcase. cbn zeta. destruct Hcase as [(h & x & -> & Hhg & ah & ah' & -> & Uh & Sh & Emh & Emlh & Ebl) | ->].
- split; [exact HI1'|]. split; [rewrite MT_upd_other by (intros E; exact (Hhg (eq_sym E))); exact Mg1|].
split; [exact Eus1|]. split; [exact Erg1|].
assert (C2 : forall q a, usedX (g :: X) (upd_meta h (MUsed ah') s1) q a ->
exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0).
{ intros q a Hq. apply usedX_upd in Hq. destruct Hq as [(-> & _ & E) | (Hne & Hq)].
- injection E as <-. destruct (C1 h ah Uh) as (a0 & H0 & E0 & F0). exists a0. split; [exact H0|]. split; congruence.
- apply C1. exact Hq. }
split.
{ intros q a Hq. destruct (sptr_eq_dec q g) as [->|Hne].
- pose proof (usedX_MT _ _ _ _ Hq) as [M _]. rewrite MT_upd_other in M by (intros E; exact (Hhg (eq_sym E))).
rewrite Mg1 in M. injection M as <-. exists am. split; [exact Hu|]. destruct am; split; reflexivity.
- apply C2. apply usedX_cons; assumption. }
split; [exact C2|]. split.
{ intros q Hq Hqg. destruct (sptr_eq_dec q h) as [->|Hqh].
+ exfalso. destruct (Bwd1 h ah Uh) as (_ & a0 & H0 & E0). pose proof (strip_fields _ _ E0) as (_&_&_&_&Es&_).
apply (Hq a0 H0). congruence.
+ rewrite MT_upd_other by exact Hqh. apply Mo1; assumption. }
eapply ub_same_trans; [exact UB1|]. apply ub_same_upd_In; [eapply MT_Some_In_keys; exact (proj1 (usedX_MT _ _ _ _ Uh))|].
rewrite (proj1 (usedX_MT _ _ _ _ Uh)). cbn. exact Ebl.
- split; [exact HI1'|]. split; [exact Mg1|]. split; [exact Eus1|]. split; [exact Erg1|]. split; [exact Cr1|]. split; [exact C1|]. split; [exact Mo1 | exact UB1]. }
destruct (osptr_eqb (active_hd s sc) (Some g)) eqn:Ehd.
+ apply osptr_eqb_eq in Ehd. destruct (Hnew1 Ehd) as [Hnone | (h & ah & Hh & Hhg & Uh & Sh & Avh)].
* rewrite Hnone. apply itok_ret. cbn [snd]. apply (POST1 s1 HI1). right. reflexivity.
* rewrite Hh. mbinds. eapply activate_group_spec; [exact HI1 | exact Hsc | exact Uh | exact Sh | exact Hh | exact Avh |].
intros mk s2 HI2 Es2. msimp. apply itok_ret. cbn [snd]. apply (POST1 s2 HI2). left.
eexists h, _. split; [exact Es2|]. split; [exact Hhg|]. eexists ah, _. split; [reflexivity|]. split; [exact Uh|]. split; [exact Sh|].
split; [destruct ah; reflexivity|]. split; [destruct ah; reflexivity|]. apply blocks_of_ext; destruct ah; reflexivity.
+ apply itok_ret. cbn [snd]. apply (POST1 s1 HI1). right. reflexivity.
- apply itok_ret. cbn [snd].
assert (Hp : am_prev am = None).
{ destruct Hscr as [H63|Hsc]; [destruct (inv_rings HI) as (_ & _ & D); exact (proj1 (D g am Hu H63))|].
eapply unlinked_of_next_None; eauto. }
split; [apply (Inv_exempt X (Some (g, i)) U s g am HI Hu Hnofr Hp Enx); intros p j E; injection E; auto|].
split; [rewrite Mg; destruct am; cbn in Hp, Enx |- *; subst; reflexivity|].
split; [reflexivity|]. split; [reflexivity|]. split; [apply corr_refl|]. split.
+ intros q a Hq. apply usedX_cons_inv in Hq as [_ Hq]. exists a. auto.
+ split; [intros; reflexivity | apply ub_same_refl]. }
match goal with |- itok (?mm s) _ => assert (STEP1M : presE mm) end.
{ destruct (am_next am); cbv zeta; ego. }
pose proof (itok_leaves_conj _ _ _ STEP1 (STEP1M s)) as STEP1'. clear STEP1 STEP1M.
revert STEP1'. apply itok_mono. intros [u1 s1] [(HI1 & Mg1 & Eus1 & Erg1 & Cr1 & C1 & Mo1 & UBs1) HM1]. cbn [fst snd] in *. msimp.
mbinds. eapply itok_getm; [exact Mg1|]. msimp.
replace (am_last (am_set_links None None am)) with (am_last am) by (destruct am; reflexivity).
replace (am_maplen (am_set_links None None am)) with (am_maplen am) by (destruct am; reflexivity).
replace (am_mem (am_set_links None None am)) with (am_mem am) by (destruct am; reflexivity).
assert (HU1 : forall c, 0 <= c < 48 -> U1 c = U c + (if sc =? c then am_last am + 1 else 0)).
{ intros c Hc. unfold U1. rewrite (contrib_used X s c g am Hu). reflexivity. }
mbinds.
match goal with |- itok (?mm s1) _ =>
assert (STEP2 : itok (mm s1) (fun r => let s2 := snd r in
Inv (g :: X) None U s2 /\ st_metas s2 = st_metas s1 /\ st_regions s2 = st_regions s /\ st_active s2 = st_active s1)) end.
{ destruct (sc <? 48) eqn:E48.
- apply Z.ltb_lt in E48. apply itok_set_usage_of. cbn zeta.
assert (Hv : am_last am + 1 <= usage_of s sc).
{ rewrite (inv_usage HI sc ltac:(lia)). pose proof (class_sum_ge_contrib X _ U s sc g HI Kg) as Hge.
rewrite (contrib_used X s sc g am Hu) in Hge. fold sc in Hge. rewrite Z.eqb_refl in Hge. pose proof (HU sc). lia. }
pose proof (Inv_set_usage (g :: X) None U1 s1 sc (usage_of s sc - (am_last am + 1)) HI1 ltac:(lia) ltac:(lia)) as HI2.
split; [|split; [reflexivity|split; [exact Erg1|reflexivity]]].
eapply Inv_U_ext; [|exact HI2]. intros c Hc. unfold Uadd. rewrite (HU1 c Hc).
replace (usage_of s1 sc) with (usage_of s sc) by (unfold usage_of; rewrite Eus1; reflexivity).
destruct (c =? sc) eqn:E1; destruct (sc =? c) eqn:E2; try lia;
try (apply Z.eqb_eq in E1; apply Z.eqb_neq in E2; lia); try (apply Z.eqb_neq in E1; apply Z.eqb_eq in E2; lia).
- apply Z.ltb_ge in E48. apply itok_ret. cbn zeta. split; [|split; [reflexivity|split; [exact Erg1|reflexivity]]].
eapply Inv_U_ext; [|exact HI1]. intros c Hc. rewrite (HU1 c Hc).
destruct (sc =? c) eqn:E2; [apply Z.eqb_eq in E2; lia | lia]. }
revert STEP2. apply itok_mono. intros [u2 s2] (HI2 & Em2 & Erg2 & Ea2). cbn [fst snd] in *. msimp.
assert (MT2 : forall q, MT s2 q = MT s1 q) by (intros; unfold MT; rewrite Em2; reflexivity).
assert (EU2 : forall Y q a, usedX Y s2 q a <-> usedX Y s1 q a) by (intros; unfold usedX, MTX; rewrite MT2; tauto).
assert (C2 : forall q a, usedX (g :: X) s2 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0).
{ intros q a Hq. apply EU2 in Hq. apply C1. exact Hq. }
mbinds.
match goal with |- itok (?mm s2) _ =>
assert (STEP3 : itok (mm s2) (fun r => let s4 := snd r in
Inv (g :: X) None U s4 /\ RelX (g :: X) s2 s4 /\ ub_same s s4 /\
(forall q a, usedX (g :: X) s4 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0) /\
match fst r with
| None => True
| Some (k, len) => exists rg, region_of s4 k = Some rg /\ rg_kind rg = RkMap /\ rg_live rg = true /\
rg_len rg = page_round len /\ 0 <= len /\ (forall q a, usedX (g :: X) s4 q a -> 0 < am_maplen a -> prid (am_mem a) <> k)
end)) end.
{ destruct (negb (am_maplen am =? 0)) eqn:Eml.
-
assert (Hml : 0 < am_maplen am) by (destruct (am_maplen am =? 0) eqn:E; [discriminate | apply Z.eqb_neq in E; lia]).
mbinds. eapply step_seq_spec; [exact HI2|]. intros s3 HI3 (Em3 & _ & Er3 & _). msimp.
mbinds. eapply record_seq_spec; [exact HI3|]. intros s4 HI4 (Em4 & _ & Er4 & _). msimp.
apply itok_ret. cbn zeta. cbn [fst snd].
assert (EU4 : forall q a, usedX (g :: X) s4 q a <-> usedX (g :: X) s2 q a) by (intros; unfold usedX, MTX, MT; rewrite Em4, Em3; tauto).
split; [exact HI4|]. split; [apply RelX_metas; rewrite Em4, Em3; reflexivity|]. split.
{ eapply ub_same_trans; [exact UBs1|]. apply ub_same_metas. rewrite Em4, Em3, Em2. reflexivity. }
split; [intros q a Hq; apply C2; apply EU4; exact Hq|].
destruct (Gmp Hml) as (r & rg & Emem & Hr & Hk & Hl & Hlen & _). exists rg. rewrite Emem. cbn [prid].
split; [unfold region_of in *; rewrite Er4, Er3, Erg2; exact Hr|]. split; [exact Hk|]. split; [exact Hl|]. split.
{ rewrite Hlen. unfold PGSZ. rewrite page_round_fixed; [reflexivity|]. unfold PGSZ. apply Z_mod_mult. }
split; [lia|].
intros q a Hq Hqm. apply EU4 in Hq. pose proof (usedX_cons_inv _ _ _ _ _ Hq) as [Hqg _].
destruct (C2 q a Hq) as (a0 & H0 & E0 & F0). rewrite E0. rewrite F0 in Hqm. intros Ep. apply Hqg.
eapply (inv_maps HI q a0 g am H0 Hu Hqm Hml). rewrite Emem. cbn. exact Ep.
-
assert (Hml : am_maplen am = 0) by (destruct (am_maplen am =? 0) eqn:E; [apply Z.eqb_eq in E; exact E | discriminate]).
destruct (Gns Hml) as (N63 & g' & am' & i' & fr' & U' & Hi' & F' & K' & Emem & Hsc' & N63' & Fit).
assert (Hsc : 0 <= sc < 48) by (destruct Hscr as [H|H]; [exfalso; exact (N63 H) | exact H]).
pose proof (inv_groups HI g' am' U') as G'. pose proof G' as (_ & _ & Gsl' & Gcl' & _).
pose proof (Gsl' i' Hi') as (_ & _ & S3'). rewrite F' in S3'. destruct S3' as (Hal' & _ & (_ & _ & _ & _ & FG') & _).
destruct (FG' K') as [Hoff' _].
assert (Hsc'48 : 0 <= am_sc am' < 48) by (destruct Gcl' as [(C & _) | (C & _)]; [exfalso; exact (N63' C) | exact C]).
assert (Hg'g : g' <> g) by (intros ->; pose proof (usedX_fun _ _ _ _ _ U' Hu) as E; rewrite E in Hsc'; lia).
pose proof (usedX_MT _ _ _ _ U') as [Mg' NXg'].
assert (U'2 : usedX (g :: X) s2 g' am').
{ apply EU2. apply usedX_intro.
- rewrite memb_cons, NXg'. replace (sptr_eqb g' g) with false by (symmetry; apply sptr_eqb_neq; exact Hg'g). reflexivity.
- rewrite (Mo1 g'); [exact Mg' | | exact Hg'g]. intros a Ha. pose proof (usedX_fun _ _ _ _ _ Ha U') as ->. lia. }
assert (Eptr : am_mem am = frame_ptr am' i' fr').
{ unfold frame_ptr. rewrite Hoff', Z.mul_0_r, padd_0. exact Emem. }
mbinds. unfold find_frame. mbinds. apply itok_get. msimp.
rewrite Eptr, (find_frame_in_spec (g :: X) None U s2 HI2 g' am' i' fr' U'2 Hi' F'). msimp. apply itok_ret. cbn [fst snd].
mbinds. eapply itok_getm; [exact (proj1 (usedX_MT _ _ _ _ U'2))|]. msimp.
mbinds. apply itok_mcheck; [unfold slot_is_group; rewrite F', K'; reflexivity|]. msimp.
mbinds. eapply (forget_frame_spec (g :: X) U s2 g' i' am' fr'); [exact HI2 | exact U'2 | exact Hi' | exact F' | |].
{ intros c ac Hc Hmlc Emc. pose proof (usedX_cons_inv _ _ _ _ _ Hc) as [Hcg _].
destruct (C2 c ac Hc) as (ac0 & H0 & E0 & _).
eapply (same_mem_contra X _ U s c ac0 g am HI H0 Hu Hcg). rewrite <- E0, Emc. symmetry. exact Emem. }
intros s3 Es3 HI3. msimp.
set (am'' := upd_slot am' i' (mkSlot (ss_hdr (nth_slot am' i')) None)) in Es3.
assert (U'3 : usedX (g :: X) s3 g' am'').
{ rewrite Es3. apply usedX_upd. left. split; [reflexivity|]. split; [|reflexivity].
rewrite memb_cons, NXg'. replace (sptr_eqb g' g) with false by (symmetry; apply sptr_eqb_neq; exact Hg'g). reflexivity. }
pose proof (upd_slot_fields am' i' (mkSlot (ss_hdr (nth_slot am' i')) None)) as (Fm & Fl & Fsc & Fml & Fst & Fex & Fss). fold am'' in Fm, Fl, Fsc, Fml, Fst, Fex, Fss.
eapply (IH (g :: X) U s3 g' i' am''); [exact HI3 | exact U'3 | exact HU | | |].
+
intros Hl Hnh. replace (am_freed am'') with (am_freed am') by (subst am''; destruct am'; reflexivity).
replace (am_prev am'', am_next am'') with (am_prev am', am_next am') in Hl by (subst am''; destruct am'; reflexivity).
rewrite Fsc in Hnh. replace (active_hd s3 (am_sc am')) with (active_hd s2 (am_sc am')) in Hnh by (rewrite Es3; reflexivity).
apply (proj2 (proj2 (ring_facts _ _ _ _ _ _ HI2 U'2 ltac:(lia) ltac:(lia)))); [exact Hl | exact Hnh | intros; discriminate].
+ rewrite Fsc. unfold fneed in Hf |- *. fold sc in Hf.
replace (sc <? 48) with true in Hf by (symmetry; apply Z.ltb_lt; lia).
replace (am_sc am' <? 48) with true by (symmetry; apply Z.ltb_lt; lia). lia.
+ intros [mi s4] (HI4 & Cr4 & UB34 & Hmi) R4. cbn [fst snd] in *. cbn zeta.
assert (C4 : forall q a, usedX (g :: X) s4 q a -> exists a0, usedX X s q a0 /\ am_mem a = am_mem a0 /\ am_maplen a = am_maplen a0).
{ intros q a Hq. destruct (Cr4 q a Hq) as (a3 & H3 & E3 & F3).
rewrite Es3 in H3. apply usedX_upd in H3. destruct H3 as [(-> & _ & E) | (Hne & H2')].
- injection E as <-. destruct (C2 g' am' U'2) as (a0 & H0 & E0 & F0). exists a0. split; [exact H0|]. split; congruence.
- destruct (C2 q a3 H2') as (a0 & H0 & E0 & F0). exists a0. split; [exact H0|]. split; congruence. }
split; [exact HI4|].
split; [apply (RelX_pre _ s2 s3); [|exact R4]; intros c; rewrite Es3;
  apply (MonoC_upd_same _ _ _ g' am' am''); [exact U'2 | exact Fsc | apply gempty_upd_slot]|].
split; [|split; [exact C4 | exact Hmi]].
eapply ub_same_trans; [exact UBs1|]. eapply ub_same_trans; [apply ub_same_metas; exact Em2|]. eapply ub_same_trans; [|exact UB34].
rewrite Es3. apply ub_same_upd_In; [eapply MT_Some_In_keys; exact (proj1 (usedX_MT _ _ _ _ U'2))|].
rewrite (proj1 (usedX_MT _ _ _ _ U'2)). cbn. pose proof (inv_groups HI2 g' am' U'2) as ((_ & _ & Glen' & _) & _).
apply blocks_of_upd_slot_same; [exact Hi' | exact Glen' |]. unfold slotst_block, slot_block. cbn. rewrite F', K'. reflexivity. }
revert STEP3. apply itok_mono. intros [mi s4] (HI4 & R4 & UB4 & C4 & Hmi). cbn [fst snd] in *. msimp.
mbinds. eapply free_meta_spec; [exact HI4 | left; reflexivity |]. intros s5 HI5 Sb5 Ea5 EU5 UB5. msimp.
rewrite (remove_head_notin g X NXg) in HI5, EU5.
apply itok_ret. apply HQ; cycle 1.
{ cbn [snd]. intros c. destruct (R4 c) as [M|A]; [left|right].
  - intros q a' Uq Sq Gq. apply EU5 in Uq. destruct (M q a' Uq Sq Gq) as (a2 & V2 & S2 & G2).
    apply (usedX_metas _ _ _ _ _ Em2) in V2.
    exact (Mono_MonoC X (g :: X) c s s1 (fun q => memb_cons_false q g X) HM1 q a2 V2 S2 G2).
  - intros q1 a1 q2 a2 V1 V2. apply EU5 in V1, V2. apply A; assumption. }
unfold nf_post. cbn [fst snd].
split; [exact HI5|]. split.
{ intros q a Hq. apply EU5 in Hq. apply C4. exact Hq. }
split; [eapply ub_same_trans; [exact UB4 | exact UB5]|].
destruct mi as [[k len]|]; [|exact I].
destruct Hmi as (rg & Hr & Hk & Hl & Hlen & Hlen0 & Hno). exists rg.
pose proof Sb5 as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&Erg5&_).
split; [unfold region_of in *; rewrite Erg5; exact Hr|]. split; [exact Hk|]. split; [exact Hl|]. split; [exact Hlen|]. split; [exact Hlen0|].
intros q a Hq. apply EU5 in Hq. exact (Hno q a Hq).
-
destruct (else_branch_facts X U s g i am HI Hu Hcond) as [Hsc Hstr]. fold sc in Hsc, Hstr.
pose proof (ring_facts X (Some (g, i)) U s g am HI Hu ltac:(lia) ltac:(lia)) as (RF1 & RF2 & RF3). fold sc in RF1, RF2, RF3.
mbinds.
match goal with |- itok (?mm s) _ =>
assert (STEPE : itok (mm s) (fun r => let s1 := snd r in
Inv X (Some (g, i)) U s1 /\
exists am2, MT s1 g = Some (MUsed am2) /\ (am_prev am2, am_next am2) <> (None, None) /\ strip am2 = strip am /\
(forall q a', usedX X s1 q a' -> exists a, usedX X s q a /\ strip a' = strip a) /\ ub_same s s1)) end.
{ destruct (mask =? 0) eqn:Em0.
- apply Z.eqb_eq in Em0.
assert (Hfr0 : am_freed am = 0).
{ subst mask. apply Z.lor_eq_0_iff in Em0. exact (proj1 Em0). }
mbinds. apply itok_massert; [apply Z.ltb_lt; lia|]. msimp. mbinds. apply itok_get_head. msimp.
change (nth (Z.to_nat sc) (st_active s) None) with (active_hd s sc).
destruct (osptr_eqb (active_hd s sc) (Some g)) eqn:Ehd.
+ apply osptr_eqb_eq in Ehd. apply itok_ret. cbn zeta. cbn [snd]. split; [exact HI|]. exists am.
split; [exact Mg|]. split; [|split; [reflexivity | split; [intros q a' Hq; exists a'; auto | apply ub_same_refl]]].
destruct (inv_rings HI) as (_ & A & _). destruct (A sc Hsc) as (ms & Rg & Mem & _).
apply (Mem g am Hu eq_refl). rewrite Ehd in Rg. exact (proj1 (ring_head_In _ _ _ Rg)).
+ assert (Hnh : active_hd s sc <> Some g) by (intros E; rewrite E in Ehd; cbn in Ehd; rewrite sptr_eqb_refl in Ehd; discriminate).
assert (Hunl : am_prev am = None /\ am_next am = None).
{ destruct (am_prev am) eqn:Ep; destruct (am_next am) eqn:En; try (exfalso; apply (HR2g ltac:(discriminate) Hnh); exact Hfr0). auto. }
destruct Hunl as [Hp Hn].
eapply (requeue_spec X U s sc g i am); [exact HI | exact Hsc | exact Hu | reflexivity | exact Hp | exact Hn | exact Hnh |].
intros s1 pr nx HI1 Sb1 Mg1 EH1 Bwd1 UB1. cbn zeta. cbn [snd]. split; [exact HI1|]. exists (am_set_links (Some pr) (Some nx) am).
split; [exact Mg1|]. split; [destruct am; cbn; discriminate|]. split; [destruct am; reflexivity | split; [exact Bwd1 | exact UB1]].
- apply itok_ret. cbn zeta. cbn [snd]. split; [exact HI|]. exists am.
split; [exact Mg|]. split; [|split; [reflexivity | split; [intros q a' Hq; exists a'; auto | apply ub_same_refl]]].
intros HL. destruct (RF1 HL) as [Hav0 Hfr0]. apply Z.eqb_neq in Em0. apply Em0. subst mask. rewrite Hav0, Hfr0. reflexivity. }
revert STEPE. apply itok_mono. intros [u1 s1] (HI1 & am2 & Mg2 & Hl2 & Hst2 & Bwd1 & UB1). cbn [fst snd] in *. msimp.
pose proof (strip_fields _ _ Hst2) as (Emem2 & _ & _ & _ & Esc2 & Eml2 & _).
assert (U2 : usedX X s1 g am2) by (apply usedX_intro; [exact NXg | exact Mg2]).
mbinds. eapply itok_getm; [exact Mg2|]. msimp. mbinds. apply itok_setm'. msimp. apply itok_ret.
apply HQ; cycle 1.
{ cbn [snd]. apply (RelX_retain X s s1 g am am2 i Bwd1 Hst2).
  intros Hg q a Uq Sq Hne.
  assert (Hbits : Z.testbit (am_avail am) i = false /\ Z.testbit (am_freed am) i = false).
  { unfold allocated in Hal. rewrite Z.lor_spec in Hal. destruct (Z.testbit (am_avail am) i), (Z.testbit (am_freed am) i); cbn in Hal; try discriminate. auto. }
  pose proof (strip_fields _ _ Hst2) as (_ & Av2 & Fr2 & La2 & _).
  assert (Hfull : mask + bit i = ones (am_last am)).
  { subst mask. apply (gempty_full_mask am (am_set_freed (Z.lor (am_freed am2) (bit i)) am2) i (proj1 G) Hi (proj1 Hbits) (proj2 Hbits)); [cbn; exact Av2 | cbn; exact La2 | cbn; rewrite Fr2; reflexivity | exact Hg]. }
  rewrite Hfull, Z.eqb_refl in Hcond. cbn in Hcond.
  apply (sole_others_fullX X _ U s g am HI Hu (okay_false_next s g am Hcond) Hsc q a Uq Sq Hne). }
unfold nf_post. cbn [fst snd]. split; [|split; [|split; [|exact I]]].
+ apply (set_freed_Inv X U s1 g i am2 HI1 U2); [rewrite Esc2; exact Hsc | exact Hl2 |].
rewrite Esc2, (strip_stride _ _ Hst2). exact Hstr.
+ intros q a Hq. apply usedX_upd in Hq. destruct Hq as [(-> & _ & E) | (Hne & Hq)].
* injection E as <-. exists am. split; [exact Hu|]. destruct am2, am; cbn in Emem2, Eml2 |- *; subst; auto.
* destruct (Bwd1 q a Hq) as (a0 & H0 & E0). pose proof (strip_fields _ _ E0) as (Em&_&_&_&_&Eml&_). exists a0. auto.
+ eapply ub_same_trans; [exact UB1|]. apply ub_same_upd_In; [eapply MT_Some_In_keys; exact Mg2|]. rewrite Mg2. cbn. apply blocks_of_freed.
Qed.
Print Assumptions nontrivial_free_RelX.
