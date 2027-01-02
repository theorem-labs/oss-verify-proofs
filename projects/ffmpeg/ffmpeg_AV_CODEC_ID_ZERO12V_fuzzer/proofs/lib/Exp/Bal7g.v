(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0v.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0v.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0v.v: its alloc_mutual adapted to establish REL, NRX and XN in the allocator postconditions in the ZERO12V proof. *)
(* Loop-stable allocator budget, part 7: alloc_slot/alloc_group establish REL.
   The proof is YO0v's alloc_mutual with REL, NRX and XN added to the posts (the licence step applies if this moves
   into the repository). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal5a Bal7a Bal7c Bal7d Bal7e Bal7f.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma noFG b : (forall x, In x (am_slots b) -> ss_fr x = None) -> forall i, ~ FG b i.
Proof.
intros H i (fr & E & _). unfold nth_slot in E.
destruct (nth_in_or_default (Z.to_nat i) (am_slots b) slot_junk) as [Hin|Heq].
- rewrite (H _ Hin) in E. discriminate.
- rewrite Heq in E. discriminate.
Qed.
Lemma noFG_new p n mem sc cnt aidx maplen sl : ss_fr sl = None ->
  forall i, ~ FG (am_set_links p n (new_am mem sc cnt aidx maplen sl)) i.
Proof. intros Hs. apply noFG. intros x Hx. cbn in Hx. apply repeat_spec in Hx. subst x. exact Hs. Qed.
Lemma XN_cons m X s : XN (m :: X) s -> XN X s.
Proof. intros H q Hq. apply H. right. exact Hq. Qed.
Lemma isU_RM K s s' q : RM K s s' -> ~ In q K -> isU s q = false -> isU s' q = false.
Proof.
intros (M1 & _) Hq U. pose proof (M1 q Hq) as R. unfold isU in *. destruct (MT s' q) as [[| |b]|] eqn:E; try reflexivity.
destruct (MTrel_used_back _ _ R) as (a & Ea & _). rewrite Ea in U. discriminate.
Qed.
Lemma XN_RM X K s s' : XN X s -> RM K s s' -> (forall q, In q X -> ~ In q K) -> XN X s'.
Proof. intros H HR HK q Hq. exact (isU_RM K s s' q HR (HK q Hq) (H q Hq)). Qed.
Lemma XN_R1' X K s s' : XN X s -> R1 K s s' -> (forall q, In q X -> ~ In q K) -> XN X s'.
Proof. intros H [HR _]. exact (XN_RM X K s s' H HR). Qed.
Lemma not_in_single (m : sptr) X : memb m X = false -> forall q, In q X -> ~ In q [m].
Proof. intros H q Hq [E|[]]. subst q. apply memb_false_notIn in H. exact (H Hq). Qed.

Lemma single_K (P : sptr -> Prop) (m : sptr) : P m -> forall q, In q [m] -> P q.
Proof. intros H q [<-|[]]; exact H. Qed.
Definition slot_post7 (Lb : Z) (X : list sptr) (U : Z -> Z) (s : astate) (sc req : Z) (c : nat) (r : Z * astate) : Prop :=
  slot_post X U s sc req r /\ REL X c Lb s (snd r) /\ NRX X (snd r) /\ XN X (snd r).
Definition group_post7 (Lb : Z) (X : list sptr) (U : Z -> Z) (s : astate) (sc req : Z) (c : nat) (r : option sptr * astate) : Prop :=
  group_post X U s sc req r /\ REL X c Lb s (snd r) /\ NRX X (snd r) /\ XN X (snd r).

Theorem alloc_mutual7 Lb fuel : 2 ^ 20 <= Lb ->
(forall X U s sc req (Q : Z * astate -> Prop),
Inv X None U s -> NRX X s -> XN X s -> 0 <= sc < 48 -> 0 <= req -> req + IB <= class_size sc -> (need sc <= fuel)%nat ->
(forall r, slot_post7 Lb X U s sc req (2 * fuel) r -> Q r) -> itok (alloc_slot fuel sc req s) Q) /\
(forall X U s sc req (Q : option sptr * astate -> Prop),
Inv X None U s -> NRX X s -> XN X s -> 0 <= sc < 48 -> 0 <= req -> req + IB <= class_size sc -> (need sc <= S fuel)%nat ->
active_hd s sc = None ->
(forall r, group_post7 Lb X U s sc req (2 * fuel + 2) r -> Q r) -> itok (alloc_group fuel sc req s) Q).
Proof.
intros HLb.
induction fuel as [|f [IHs IHg]].
{ split; intros X U s sc req Q HI HNR HXN Hsc Hreq Hfit Hf; pose proof (need_ge2 sc); lia. }
split.
-
intros X U s sc req Q HI HNR HXN Hsc Hreq Hfit Hf HQ.
cbn fix beta iota delta [alloc_slot]. mbinds.
apply (itok_with _ _ _ (presR_try_avail sc s)).
eapply try_avail_spec; [exact HI | exact Hsc | |].
+ intros s1 HI1 Hhd1 EH1 UB1 HR1. msimp. cbn [fst snd] in *. cbn [Z.eqb negb]. mbinds.
pose proof (NRX_R1 X [] s s1 HNR HR1 (fun q H => match H with end)) as HNR1.
pose proof (XN_R1' X [] s s1 HXN HR1 (fun q _ H => H)) as HXN1.
eapply IHg; [exact HI1 | exact HNR1 | exact HXN1 | exact Hsc | exact Hreq | exact Hfit | exact Hf | exact Hhd1 |].
intros [og s2] [[HB [UB2 Hpost]] (HREL2 & HNR2 & HXN2)]. msimp. cbn [fst snd] in HB, UB2, Hpost, HREL2, HNR2, HXN2.
assert (RL2 : REL X (2 * S f) Lb s s2) by (eapply REL_c_mono; [|exact (REL_trans _ _ _ _ _ _ _ (REL_R1_0 X Lb s s1 HR1) HREL2)]; lia).
assert (HB' : heads_below s s2 sc) by (intros c Hc; rewrite (HB c Hc); apply EH1; lia).
assert (UB' : ub_same s s2) by (eapply ub_same_trans; [exact UB1 | exact UB2]).
destruct og as [g|].
* apply itok_ret. apply HQ. split; [|exact (conj RL2 (conj HNR2 HXN2))].
unfold group_post, slot_post; cbn [fst snd]; split; [exact HB'|]. split; [exact UB'|]. right. cbn [fst snd]. split; [lia|].
destruct Hpost as (am & H1 & H2 & H3 & H4 & H5 & H6). exists g, am. repeat (split; [assumption|]). exact H6.
* apply itok_ret. apply HQ. split; [|exact (conj RL2 (conj HNR2 HXN2))].
unfold group_post, slot_post; cbn [fst snd]; split; [exact HB'|]. split; [exact UB'|]. left. split; [reflexivity | exact Hpost].
+ intros first s1 (Hnz & g & am & HI1 & Hhd1 & U1 & Sc1 & Str1 & Hidx & EH1 & UB1) HR1. msimp.
destruct (first =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction|]. cbn [negb].
apply itok_ret. apply HQ. split.
2:{ split; [eapply REL_c_mono; [|apply REL_R1_0; exact HR1]; lia|].
    split; [exact (NRX_R1 X [] s s1 HNR HR1 (fun q H => match H with end)) | exact (XN_R1' X [] s s1 HXN HR1 (fun q _ H => H))]. }
unfold group_post, slot_post; cbn [fst snd]; split; [intros c Hc; apply EH1; lia|]. split; [exact UB1|]. right. cbn [fst snd].
split; [lia|]. exists g, am. repeat (split; [assumption|]). split; [lia | lia].
-
intros X U s sc req Q HI HNR HXN Hsc Hreq Hfit Hf Hhd HQ.
pose proof (class_size_bounds sc Hsc) as [S16 Smax].
cbn fix beta iota delta [alloc_group]. mbinds.
apply (itok_with _ _ _ (RM_alloc_meta s)).
eapply itok_mono; [|exact (alloc_meta_ext X None U s HI HNR)].
intros [om s1] Hamx HRM. cbn [fst snd omk] in HRM. destruct om as [m|]; cbn [AMX] in Hamx.
2:{ destruct Hamx as (HI1 & Fr1 & EU1 & UB1 & Hh1 & Hk1). msimp. apply itok_ret.
    assert (R1s : R1 [] s s1) by (split; [exact HRM | exact Hh1]).
    apply HQ. split.
    2:{ split; [eapply REL_c_mono; [|apply REL_R1_0; exact R1s]; lia|].
        split; [exact (NRX_R1 X [] s s1 HNR R1s (fun q H => match H with end)) | exact (XN_R1' X [] s s1 HXN R1s (fun q _ H => H))]. }
    unfold group_post, slot_post; cbn [fst snd]; split; [|split; [exact UB1 | exact HI1]].
    intros c Hc. destruct Fr1 as (EA & _). unfold active_hd. rewrite EA. reflexivity. }
destruct Hamx as (HI1 & NX & Km & Mm & Fr1 & EU1 & UB1 & Hhk). msimp.
assert (Hm0 : isU s m = false).
{ unfold isU. destruct (MT s m) as [[| |a]|] eqn:E; try reflexivity. exfalso.
  assert (Hu : usedX X s m a) by (apply usedX_intro; [exact NX | exact E]).
  apply EU1 in Hu. pose proof (usedX_MT _ _ _ _ Hu) as [_ Hb]. rewrite memb_cons, sptr_eqb_refl in Hb. discriminate. }
assert (Um1 : isU s1 m = false) by (unfold isU; destruct Mm as [E|E]; rewrite E; reflexivity).
pose proof (REL_am X Lb s s1 m HRM Hm0 Mm Hhk) as REL1.
assert (HNR1 : NRX (m :: X) s1).
{ intros q Hq. destruct (sptr_eq_dec q m) as [->|Hn]; [left; reflexivity|]. right. apply HNR.
  apply MTrel_raw_back. rewrite <- Hq. apply (proj1 HRM). intros [E|[]]. apply Hn. symmetry. exact E. }
assert (HXN1 : XN (m :: X) s1).
{ intros q [<-|Hq]; [exact Um1|]. apply (isU_RM [m] s s1 q HRM (not_in_single m X NX q Hq) (HXN q Hq)). }
mbinds. apply itok_get. msimp. cbn zeta.
pose proof Fr1 as (EA1 & EUs1 & _ & Len1 & Emc1).
assert (Hhd1 : active_hd s1 sc = None) by (unfold active_hd; rewrite EA1; exact Hhd).
pose proof (initial_cnt_facts sc (usage_of s1 sc) Hsc) as (Hc0 & Hc0s & Hc026).
set (cnt0 := initial_cnt sc (usage_of s1 sc)) in *.
assert (FRESH : forall q a, usedX (m :: X) s1 q a -> (prid (am_mem a) < length (st_regions s1))%nat).
{ intros q a Hu. apply EU1 in Hu. pose proof (used_group_prid_lt _ _ _ _ q a HI Hu). lia. }
destruct (PGSZ / 2 <? class_size sc * cnt0 + UNIT) eqn:Ebr.
+
set (plan := mmap_plan s1 sc req cnt0 (usage_of s1 sc)).
destruct plan as [cnt needed] eqn:Ep. subst plan. cbn [fst snd].
pose proof (mmap_plan_facts s1 sc req cnt0 (usage_of s1 sc) cnt needed Hsc Hc0 Hc0s Hreq Hfit Hc026 Ep)
as (Hcnt & Hcs & Hc26 & Nmod & N4096 & Nmax & Nfit & Nreq & Npr).
mbinds. apply (itok_with _ _ _ (presR_account_bounce sc s1)).
eapply account_bounce_spec; [exact HI1|]. intros s2 HI2 (Em2 & Ea2 & Er2 & Eu2 & Ec2 & _) HR2. msimp. cbn [fst snd] in *.
mbinds. apply (itok_with _ _ _ (presR_step_seq s2)).
eapply step_seq_spec; [exact HI2|]. intros s3 HI3 (Em3 & Ea3 & Er3 & Eu3 & Ec3 & _) HR3. msimp. cbn [fst snd] in *.
pose proof (R1_trans0 _ _ _ _ HR2 HR3) as HR13.
mbinds. apply itok_ask; [cbn; unfold PGSZ in N4096; clear - N4096 Nmax; lia|]. intros z _. msimp.
assert (EU3 : forall q a, usedX (m :: X) s3 q a <-> usedX (m :: X) s1 q a).
{ intros q a. unfold usedX, MTX, MT. rewrite Em3, Em2. tauto. }
assert (Um3 : isU s3 m = false) by exact (isU_R1 [] s1 s3 m HR13 (fun H => H) Um1).
assert (HXN3 : XN (m :: X) s3) by exact (XN_R1' _ [] s1 s3 HXN1 HR13 (fun q _ H => H)).
assert (REL13 : REL (m :: X) 1 Lb s s3) by exact (REL_trans _ _ _ _ _ _ _ REL1 (REL_R1_0 _ _ _ _ HR13)).
destruct (z =? 0); cbn [negb].
*
mbinds. apply (itok_with _ _ _ (R_free_meta' m s3)).
eapply free_meta_spec; [exact HI3 | left; reflexivity |]. intros s4 HI4 Sb4 Ea4 EU4 UB4 [HR4 (pr & nx & Mf4)]. msimp. cbn [fst snd] in *.
assert (REL4 : REL X 3 Lb s s4).
{ apply (REL_shift m X 2 Lb s s4); [|left; rewrite Mf4; discriminate].
  assert (W4 : isU s4 m = false /\ MT s4 m <> Some MRaw) by (unfold isU; rewrite Mf4; split; [reflexivity | discriminate]).
  exact (REL_trans _ _ _ _ _ _ _ REL13 (REL_R1 (m :: X) [m] Lb s3 s4 HR4 (single_K (fun y => isU s3 y = false) m Um3)
     (single_K (fun y => isU s4 y = false /\ MT s4 y <> Some MRaw) m W4))). }
apply itok_ret. apply HQ. split.
2:{ split; [eapply REL_c_mono; [|exact REL4]; lia|]. split; [exact (NRX_REL _ _ _ _ _ HNR REL4)|].
    exact (XN_R1' X [m] s3 s4 (XN_cons _ _ _ HXN3) HR4 (not_in_single m X NX)). }
unfold group_post, slot_post; cbn [fst snd]; split; [|split].
-- intros c Hc. unfold active_hd. rewrite Ea4, Ea3, Ea2, EA1. reflexivity.
-- eapply ub_same_trans; [exact UB1|]. eapply ub_same_trans; [|exact UB4].
apply ub_same_metas. rewrite Em3, Em2. reflexivity.
-- cbn [fst snd]. rewrite (remove_head_notin m X NX) in HI4. exact HI4.
*
rewrite (page_round_fixed needed Nmod).
mbinds. eapply new_region_spec; [exact HI3 | | reflexivity | unfold PGSZ in N4096; lia]. intros s4 HI4 Es4. msimp.
mbinds. apply itok_get. msimp. mbinds. apply itok_put. msimp.
set (r := length (st_regions s3)).
set (s5 := set_mmap_counter (Z.land (st_mmap_counter s4 + 1) (2 ^ 32 - 1)) s4).
pose proof (inv_ctx HI4) as (_&_&_&_&_&_&_&_&C9&_).
assert (HI5 : Inv (m :: X) None U s5) by (apply Inv_set_mmap_counter; [exact HI4 | apply land32_range; lia]).
assert (EU5 : forall q a, usedX (m :: X) s5 q a <-> usedX (m :: X) s1 q a).
{ intros q a. rewrite <- EU3. unfold usedX, MTX, MT. subst s5 s4. cbn. tauto. }
assert (Hr5 : region_of s5 r = Some (mkRegion RkMap needed [] true)).
{ subst s5 s4 r. unfold region_of. cbn [st_regions set_mmap_counter set_regions]. apply region_of_app_new. }
assert (HR45 : R1 [] s4 s5) by (apply R1_H; reflexivity).
assert (Um5 : isU s5 m = false) by (unfold isU; subst s5 s4; cbn; exact Um3).
set (aidx := if (if cnt - 1 <? (4096 - UNIT) / class_size sc - 1 then cnt - 1 else (4096 - UNIT) / class_size sc - 1) <? 0 then 0
else if cnt - 1 <? (4096 - UNIT) / class_size sc - 1 then cnt - 1 else (4096 - UNIT) / class_size sc - 1).
assert (Haidx : 0 <= aidx <= cnt - 1).
{ subst aidx. destruct (cnt - 1 <? (4096 - UNIT) / class_size sc - 1) eqn:E1; [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1];
(destruct (_ <? 0) eqn:E2; [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]); lia. }
assert (Hml : 1 <= needed / 4096).
{ apply Z.div_le_lower_bound; unfold PGSZ in *; lia. }
assert (Hml' : needed / 4096 * 4096 = needed).
{ pose proof (Z_div_mod_eq_full needed 4096). unfold PGSZ in Nmod. lia. }
mbinds. apply (itok_with _ _ _ (R_install m sc cnt aidx (needed / 4096) (SP r 0) slot_zero s5)).
eapply (install_group_spec X U s5 m sc cnt aidx (needed / 4096) (SP r 0) slot_zero).
-- exact HI5.
-- exact NX.
-- exact Hsc.
-- exact Hcnt.
-- exact Haidx.
-- lia.
-- unfold active_hd. subst s5 s4. cbn [st_active set_mmap_counter set_regions]. rewrite Ea3, Ea2. exact Hhd1.
-- left. split; [reflexivity | lia].
--
right. cbn [am_sc am_last am_maplen new_am]. rewrite new_am_stride.
split; [exact Hsc|]. split; [|split].
++ intros Hlt. destruct ((cnt - 1 =? 0) && negb (needed / 4096 =? 0)) eqn:E.
** apply andb_prop in E as [E _]. apply Z.eqb_eq in E. split; [exact E|]. rewrite new_am_allocated by lia. reflexivity.
** lia.
++ intros H26. right. specialize (Hc26 H26). lia.
++ destruct ((cnt - 1 =? 0) && negb (needed / 4096 =? 0)) eqn:E.
** apply andb_prop in E as [E _]. apply Z.eqb_eq in E. rewrite E. unfold UNIT. lia.
** replace (cnt - 1 + 1) with cnt by lia. exact Hcs.
--
intros _. exists r, (mkRegion RkMap needed [] true). cbn [am_mem am_maplen am_last new_am rg_kind rg_live rg_len].
split; [reflexivity|]. split; [exact Hr5|]. split; [reflexivity|]. split; [reflexivity|].
rewrite new_am_stride. unfold PGSZ. split; [lia|]. split.
{ destruct ((cnt - 1 =? 0) && negb (needed / 4096 =? 0)) eqn:E.
++ apply andb_prop in E as [E _]. apply Z.eqb_eq in E. rewrite E. unfold UNIT. lia.
++ destruct (Z.eq_dec cnt 1) as [->|Hne1].
{ exfalso. cbn [Z.sub Z.eqb] in E. destruct (needed / 4096 =? 0) eqn:E2; [apply Z.eqb_eq in E2; lia | discriminate]. }
replace (cnt - 1 + 1) with cnt by lia. specialize (Nfit ltac:(lia)). lia. }
cbn [am_sc new_am]. intros Hl0 _. specialize (Npr ltac:(lia)). unfold PGSZ in Npr |- *. lia.
-- intros H0. lia.
-- intros q a Hu Hp. exfalso. apply EU5 in Hu. pose proof (FRESH q a Hu). cbn [prid] in Hp. rewrite <- Er2, <- Er3 in H. subst r. lia.
-- intros _ q a Hu _ Hp. apply EU5 in Hu. pose proof (FRESH q a Hu). cbn [prid] in Hp. rewrite <- Er2, <- Er3 in H. subst r. lia.
-- intros s6 HI6 Hhd6 U6 EH6 Er6 Ec6 UB6 HR6. msimp. cbn [fst snd] in *.
pose (b6 := am_set_links (Some m) (Some m) (new_am (SP r 0) sc cnt aidx (needed / 4096) slot_zero)).
pose proof (proj1 (usedX_MT _ _ _ _ U6)) as M6.
assert (REL46 : REL (m :: X) 0 Lb s4 s6).
{ exact (REL_trans _ 0 0 _ _ _ _ (REL_R1_0 _ _ _ _ HR45) (REL_install _ _ s5 s6 m b6 HR6 Um5 M6 (noFG_new (Some m) (Some m) (SP r 0) sc cnt aidx (needed / 4096) slot_zero eq_refl))). }
assert (REL36 : REL (m :: X) 0 Lb s3 s6).
{ eapply (REL_newmap' (m :: X) 0 Lb s3 s4 s6 needed); [rewrite Es4; reflexivity | rewrite Es4; reflexivity
  | rewrite Es4; unfold hand, nareas; reflexivity | lia | exact REL46 |].
  intros rg' _ _ _. exists m, b6. split; [apply usedX_nil_MT; exact M6|]. subst b6. cbn. split; [lia | reflexivity]. }
assert (REL6 : REL X 2 Lb s s6).
{ apply (REL_shift m X 1 Lb s s6); [exact (REL_trans _ _ _ _ _ _ _ REL13 REL36) | left; rewrite M6; discriminate]. }
apply itok_ret. apply HQ. split.
2:{ split; [eapply REL_c_mono; [|exact REL6]; lia|]. split; [exact (NRX_REL _ _ _ _ _ HNR REL6)|].
    assert (HXN5 : XN X s5) by (apply XN_cons with m; intros q Hq; unfold isU; subst s5 s4; cbn; exact (HXN3 q Hq)).
    exact (XN_R1' X [m] s5 s6 HXN5 HR6 (not_in_single m X NX)). }
unfold group_post, slot_post; cbn [fst snd]; split; [|split].
++ intros c Hc. rewrite (EH6 c ltac:(lia) ltac:(lia)). unfold active_hd. subst s5 s4. cbn [st_active set_mmap_counter set_regions].
rewrite Ea3, Ea2, EA1. reflexivity.
++ eapply ub_same_trans; [exact UB1|]. eapply ub_same_trans; [|exact UB6].
apply ub_same_metas. subst s5 s4. cbn. rewrite Em3, Em2. reflexivity.
++ cbn [fst snd]. eexists. split; [exact HI6|]. split; [exact Hhd6|]. split; [exact U6|].
pose proof (links_fields (Some m) (Some m) (new_am (SP r 0) sc cnt aidx (needed / 4096) slot_zero)) as (_ & Ll & Ls & _).
rewrite Ls, Ll. cbn [am_sc am_last new_am]. split; [reflexivity|]. split; [|lia].
rewrite (strip_stride _ (new_am (SP r 0) sc cnt aidx (needed / 4096) slot_zero)) by (unfold strip; reflexivity).
rewrite new_am_stride. destruct ((cnt - 1 =? 0) && negb (needed / 4096 =? 0)); unfold UNIT, IB in *; lia.
+
apply Z.ltb_ge in Ebr.
pose proof (nested_facts sc cnt0 Hsc ltac:(lia) Hc026 Ebr) as NF. cbv zeta in NF.
destruct NF as (H23 & Hc2 & Htot & Hj & Hj48 & Hjfit & Hjlt).
set (total := UNIT + cnt0 * class_size sc - IB) in *. set (j := size_to_class total) in *.
mbinds.
eapply (IHs (m :: X) U s1 j total); [exact HI1 | exact HNR1 | exact HXN1 | exact Hj48 | lia | exact Hjfit | |].
{ pose proof (need_nested sc j H23 ltac:(lia)). lia. }
intros [idx s2] [[HB2 [UB2 Hpost]] (REL2 & HNR2 & HXN2)]. msimp. cbn [fst snd] in HB2, UB2, Hpost, REL2, HNR2, HXN2.
assert (REL12 : REL (m :: X) (1 + 2 * f) Lb s s2) by exact (REL_trans _ _ _ _ _ _ _ REL1 REL2).
assert (Um2 : isU s2 m = false) by exact (HXN2 m (or_introl eq_refl)).
destruct (idx <? 0) eqn:Eneg.
*
apply Z.ltb_lt in Eneg. destruct Hpost as [[_ HI2] | [Hge _]]; [|cbn [fst] in Hge; lia]. cbn [snd] in HI2.
mbinds. apply (itok_with _ _ _ (R_free_meta' m s2)).
eapply free_meta_spec; [exact HI2 | left; reflexivity |]. intros s3 HI3 Sb3 Ea3 EU3 UB3 [HR3 (pr & nx & Mf3)]. msimp. cbn [fst snd] in *.
assert (REL3 : REL X (S (1 + 2 * f + 1)) Lb s s3).
{ apply (REL_shift m X _ Lb s s3); [|left; rewrite Mf3; discriminate].
  assert (W3 : isU s3 m = false /\ MT s3 m <> Some MRaw) by (unfold isU; rewrite Mf3; split; [reflexivity | discriminate]).
  exact (REL_trans _ _ _ _ _ _ _ REL12 (REL_R1 (m :: X) [m] Lb s2 s3 HR3 (single_K (fun y => isU s2 y = false) m Um2)
     (single_K (fun y => isU s3 y = false /\ MT s3 y <> Some MRaw) m W3))). }
apply itok_ret. apply HQ. split.
2:{ split; [eapply REL_c_mono; [|exact REL3]; lia|]. split; [exact (NRX_REL _ _ _ _ _ HNR REL3)|].
    exact (XN_R1' X [m] s2 s3 (XN_cons _ _ _ HXN2) HR3 (not_in_single m X NX)). }
unfold group_post, slot_post; cbn [fst snd]; split; [|split].
-- intros c Hc. pose proof (HB2 c ltac:(lia)) as E. unfold active_hd in E |- *. rewrite Ea3, E, EA1. reflexivity.
-- eapply ub_same_trans; [exact UB1|]. eapply ub_same_trans; [exact UB2 | exact UB3].
-- cbn [fst snd]. rewrite (remove_head_notin m X NX) in HI3. exact HI3.
* apply Z.ltb_ge in Eneg. destruct Hpost as [[Hm1 _] | [_ (g & am & HI2 & Hhd2 & U2 & Sc2 & Str2 & Hidx2)]]; [cbn [fst] in Hm1; lia|].
cbn [fst snd] in HI2, Hhd2, U2, Hidx2, HB2.
mbinds. apply itok_get_head. msimp. change (nth (Z.to_nat j) (st_active s2) None) with (active_hd s2 j). rewrite Hhd2. msimp.
pose proof (inv_groups HI2 g am U2) as G2. pose proof G2 as ((_ & _ & Glen & _) & Gml & _ & Gcl & _).
assert (Hstr : stride_of am = class_size j).
{ destruct Gcl as [(C63 & _) | (_ & _ & C26 & _)]; [lia|]. specialize (C26 ltac:(lia)).
unfold stride_of. rewrite Sc2. destruct C26 as [C|C]; [rewrite C|].
- destruct (am_last am =? 0); reflexivity.
- destruct (am_last am =? 0) eqn:E; [apply Z.eqb_eq in E; lia | reflexivity]. }
mbinds. eapply itok_getm; [exact (proj1 (usedX_MT _ _ _ _ U2))|]. msimp.
mbinds. apply itok_mcheck; [rewrite Hstr; apply Z.eqb_refl|]. msimp.
mbinds. apply itok_get. msimp.
pose proof (inv_ctx HI2) as (_&_&_&_&_&_&_&_&C9&_).
mbinds. eapply (enframe_spec (m :: X) U s2 g idx (class_size j - IB) (st_mmap_counter s2) FGroup am);
[exact HI2 | exact U2 | pose proof (class_size_bounds j Hj48); unfold IB; lia | rewrite Hstr; lia | lia | intros _; rewrite Hstr; reflexivity | intros H63; exfalso; lia
| intros _ _; rewrite Sc2; exact Hhd2 |].
intros off s3 hdr Hoff Hofit Hoff0 Es3 HI3. msimp. specialize (Hoff0 eq_refl). subst off. rewrite Z.mul_0_r, padd_0.
set (am' := upd_slot am idx (mkSlot (Some hdr) (Some (mkFrame 0 (class_size j - IB) FGroup)))) in Es3.
pose proof (upd_slot_fields am idx (mkSlot (Some hdr) (Some (mkFrame 0 (class_size j - IB) FGroup)))) as (Fm & Fl & Fsc & Fml & Fst & Fex & Fss). fold am' in Fm, Fl, Fsc, Fml, Fst, Fex, Fss.
assert (U3 : usedX (m :: X) s3 g am').
{ rewrite Es3. apply usedX_upd. left. pose proof (usedX_MT _ _ _ _ U2) as [_ NXg]. auto. }
assert (Hext1 : group_extent (new_am (slot_start am idx) sc cnt0 (cnt0 - 1) 0 slot_junk) = total).
{ unfold group_extent. rewrite new_am_stride. cbn [am_last new_am Z.eqb andb negb].
destruct (cnt0 - 1 =? 0); cbn [andb]; subst total; (replace (cnt0 - 1 + 1) with cnt0 by lia); lia. }
assert (HR23 : R1 [g] s2 s3) by (rewrite Es3; apply R1_upd).
assert (M2g : MT s2 g = Some (MUsed am)) by exact (proj1 (usedX_MT _ _ _ _ U2)).
assert (M3g : MT s3 g = Some (MUsed am')) by (rewrite Es3; apply MT_upd_same).
assert (Hgm : g <> m) by (intros ->; unfold isU in Um2; rewrite M2g in Um2; discriminate).
assert (Um3 : isU s3 m = false) by (unfold isU; rewrite Es3, MT_upd_other by (intros E; apply Hgm; symmetry; exact E); exact Um2).
mbinds. apply (itok_with _ _ _ (R_install m sc cnt0 (cnt0 - 1) 0 (slot_start am idx) slot_junk s3)).
eapply (install_group_spec X U s3 m sc cnt0 (cnt0 - 1) 0 (slot_start am idx) slot_junk).
-- exact HI3.
-- exact NX.
-- exact Hsc.
-- lia.
-- lia.
-- lia.
-- rewrite Es3. unfold active_hd. cbn. pose proof (HB2 sc ltac:(lia)) as E. unfold active_hd in E. rewrite E, EA1. exact Hhd.
-- right. split; reflexivity.
-- right. cbn [am_sc am_last am_maplen new_am]. rewrite new_am_stride. cbn [Z.eqb andb negb].
replace ((cnt0 - 1 =? 0) && false) with false by (destruct (cnt0 - 1 =? 0); reflexivity).
split; [exact Hsc|]. split; [lia|]. split; [auto|]. replace (cnt0 - 1 + 1) with cnt0 by lia. exact Hc0s.
-- intros H0. cbn in H0. lia.
-- intros _. exists g, am', idx, (mkFrame 0 (class_size j - IB) FGroup). rewrite Fl, Fsc, Fss. cbn [fr_kind fr_n].
split; [exact U3|]. split; [lia|]. split.
{ unfold am'. rewrite nth_slot_upd_slot by (try lia; rewrite Glen; lia). rewrite Z.eqb_refl. reflexivity. }
split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. subst total. unfold UNIT, IB in *. nia.
-- intros q a Hu Hp. rewrite prid_slot_start in Hp. rewrite Es3 in Hu.
assert (Htot2 : 0 < total <= class_size j - IB).
{ pose proof Hjfit as HJ. subst total. unfold UNIT, IB in *. split; [nia | lia]. }
destruct (nested_lam (m :: X) U s2 g idx am hdr (class_size j - IB) q a sc cnt0 HI2 U2 ltac:(rewrite Hstr; reflexivity)
ltac:(rewrite Hext1; exact Htot2) Hu Hp) as [D | [I | P]].
++ left. exact D.
++ right; left. rewrite Es3. exact I.
++ right; right. split; [reflexivity|]. exact P.
-- intros H0. lia.
-- intros s4 HI4 Hhd4 U4 EH4 Er4 Ec4 UB4 HR4. msimp. cbn [fst snd] in *.
pose (b4 := am_set_links (Some m) (Some m) (new_am (slot_start am idx) sc cnt0 (cnt0 - 1) 0 slot_junk)).
pose proof (proj1 (usedX_MT _ _ _ _ U4)) as M4.
assert (REL24 : REL (m :: X) 0 Lb s2 s4).
{ eapply (REL_enf_inst (m :: X) Lb s2 s3 s4 g am idx _ m b4 HR23 M2g M3g ltac:(lia) ltac:(rewrite Glen; lia) HR4 Um3 M4
     (noFG_new (Some m) (Some m) (slot_start am idx) sc cnt0 (cnt0 - 1) 0 slot_junk eq_refl)); subst b4; cbn; reflexivity. }
assert (REL4 : REL X (S (1 + 2 * f + 0)) Lb s s4).
{ apply (REL_shift m X _ Lb s s4); [exact (REL_trans _ _ _ _ _ _ _ REL12 REL24) | left; rewrite M4; discriminate]. }
apply itok_ret. apply HQ. split.
2:{ split; [eapply REL_c_mono; [|exact REL4]; lia|]. split; [exact (NRX_REL _ _ _ _ _ HNR REL4)|].
    assert (NG : forall q, In q X -> ~ In q [g]) by (intros q Hq [E|[]]; subst q; pose proof (XN_cons _ _ _ HXN2 g Hq) as Z; unfold isU in Z; rewrite M2g in Z; discriminate).
    assert (HXN3 : XN X s3) by exact (XN_R1' X [g] s2 s3 (XN_cons _ _ _ HXN2) HR23 NG).
    exact (XN_R1' X [m] s3 s4 HXN3 HR4 (not_in_single m X NX)). }
unfold group_post, slot_post; cbn [fst snd]; split; [|split].
++ intros c Hc. rewrite (EH4 c ltac:(lia) ltac:(lia)). rewrite Es3. unfold active_hd. cbn [st_active upd_meta set_metas].
pose proof (HB2 c ltac:(lia)) as E. unfold active_hd in E. rewrite E, EA1. reflexivity.
++ eapply ub_same_trans; [exact UB1|]. eapply ub_same_trans; [exact UB2|]. eapply ub_same_trans; [|exact UB4].
rewrite Es3. apply ub_same_upd_In; [eapply MT_Some_In_keys; exact (proj1 (usedX_MT _ _ _ _ U2))|].
rewrite (proj1 (usedX_MT _ _ _ _ U2)). cbn. apply blocks_of_upd_slot_same; [lia | exact Glen |].
unfold slotst_block, slot_block. cbn. destruct (inv_reserved HI2 g idx eq_refl) as (am_ & U_ & _ & Hfr_ & _).
pose proof (usedX_fun _ _ _ _ _ U_ U2) as E_. rewrite E_ in Hfr_. rewrite Hfr_. reflexivity.
++ cbn [fst snd]. eexists. split; [exact HI4|]. split; [exact Hhd4|]. split; [exact U4|].
pose proof (links_fields (Some m) (Some m) (new_am (slot_start am idx) sc cnt0 (cnt0 - 1) 0 slot_junk)) as (_ & Ll & Ls & _).
rewrite Ls, Ll. cbn [am_sc am_last new_am]. split; [reflexivity|]. split; [|lia].
rewrite (strip_stride _ (new_am (slot_start am idx) sc cnt0 (cnt0 - 1) 0 slot_junk)) by (unfold strip; reflexivity).
rewrite new_am_stride. cbn [Z.eqb andb negb]. replace ((cnt0 - 1 =? 0) && false) with false by (destruct (cnt0 - 1 =? 0); reflexivity). lia.
Qed.
End a.
Print Assumptions alloc_mutual7.
