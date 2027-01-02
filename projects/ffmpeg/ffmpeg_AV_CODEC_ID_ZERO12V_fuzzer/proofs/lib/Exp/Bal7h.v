(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0y.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0y.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the refused munmap branch keeps the region). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0y.v: its malloc_spec adapted to establish REL in the malloc postcondition in the ZERO12V proof. *)
(* Loop-stable allocator budget, part 8: malloc establishes REL [] between its start and end state.
   The proof is YO0y's malloc_spec with REL added to the post (the licence step applies if this moves into the
   repository). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0y YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal5a Bal7a Bal7c Bal7d Bal7e Bal7f Bal7g.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Ltac geq := unfold geomeq; cbn; repeat split; reflexivity.
Ltac rstep :=
lazymatch goal with
| |- leaves _ (IFail _) => exact I
| |- leaves ?P (bind (bind ?m ?k1) ?k2 ?s) => apply L_bind_assoc
| |- leaves ?P (bind get ?k ?s) => change (leaves P (k s s)); cbv beta
| |- leaves _ (bind (getm ?p) ?k ?s) => apply L_getm'; intros ? ?
| |- leaves _ (bind (massert ?b ?x) ?k ?s) => unfold massert at 1; destruct b; cbv beta iota
| |- leaves _ (bind (mcheck ?b ?x) ?k ?s) => unfold mcheck at 1; destruct b; cbv beta iota
| |- leaves ?P (bind (ret ?a) ?k ?s) => change (leaves P (k a s)); cbv beta
| |- leaves _ (bind (fail _) _ _) => exact I
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (bind (setm ?p ?a') ?k ?s) =>
    first [ eapply (L_setm_same K s0 s p); [assumption | eassumption | geq | reflexivity | intros ? ?]
          | eapply (L_setm_K K s0 s p); [assumption | simpl; tauto | intros ? ?] ]
| |- leaves _ (bind (if ?c then _ else _) _ _) => destruct c
| |- leaves _ (bind (match ?x with _ => _ end) _ _) => destruct x
| |- leaves _ ((if ?c then _ else _) _) => destruct c
| |- leaves _ ((match ?x with _ => _ end) _) => destruct x
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (bind ?m ?k ?s) =>
    eapply (LR_bind K s0 m k s); [assumption | solve [auto with presR] | intros ? ? ?]
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (?m ?s) =>
    apply (LR_one K s0 m s); [assumption | solve [auto with presR]]
end.
Ltac rgo := repeat (cbv zeta; rstep).

Lemma R_kill r s : leaves (fun x => R1 [] s (snd x)) (upd_region r (fun rg => mkRegion RkMap (rg_len rg) [] false) s).
Proof.
unfold upd_region, modify. cbn [leaves snd]. split; [split; [|split]|].
- intros q _. apply MTrel_refl.
- apply le_n.
- apply (MAPS_upd s r (fun rg => mkRegion RkMap (rg_len rg) [] false) (mkRegion RkMap 0 [] false)). intros rg H. discriminate.
- reflexivity.
Qed.
Lemma R_kill' r s : leaves (fun x => R1 [] s (snd x) /\ snd x = set_regions (lupd (st_regions s) r ((fun rg => mkRegion RkMap (rg_len rg) [] false) (nth r (st_regions s) (mkRegion RkMap 0 [] false)))) s)
  (upd_region r (fun rg => mkRegion RkMap (rg_len rg) [] false) s).
Proof. apply leaves_and'; [apply R_kill | reflexivity]. Qed.
Lemma region_kill_dead s r : (r < length (st_regions s))%nat -> forall rg',
  region_of (set_regions (lupd (st_regions s) r ((fun rg => mkRegion RkMap (rg_len rg) [] false) (nth r (st_regions s) (mkRegion RkMap 0 [] false)))) s) r = Some rg' ->
  rg_live rg' = false.
Proof.
intros Hr rg' E. unfold region_of in E. cbn [st_regions set_regions] in E. rewrite nth_error_lupd, Nat.eqb_refl in E.
replace (Nat.ltb r (length (st_regions s))) with true in E by (symmetry; apply Nat.ltb_lt; exact Hr).
injection E as <-. reflexivity.
Qed.

Definition malloc_post7 (Lb : Z) (U : Z -> Z) (s : astate) (n : Z) (r : option sptr * astate) : Prop :=
  malloc_post [] U s n r /\ REL [] 130 Lb s (snd r).

Theorem malloc_spec7 Lb U s n (Q : option sptr * astate -> Prop) :
  2 ^ 20 <= Lb -> (MMAP_THRESHOLD <= n -> page_round (n + IB + UNIT) <= Lb) ->
  Inv [] None U s -> NRX [] s -> 0 <= n ->
  (forall r, malloc_post7 Lb U s n r -> Q r) ->
  itok (malloc n s) Q.
Proof.
intros HLb HLn HI HNR Hn HQ. unfold malloc.
destruct (size_overflows n) eqn:Eov.
{ apply itok_ret. apply HQ. split; [split; [exact HI | apply ub_same_refl] | apply REL_c_mono with 0%nat; [lia | apply REL_refl]]. }
destruct (MMAP_THRESHOLD <=? n) eqn:Eth.
-
apply Z.leb_le in Eth.
mbinds. apply itok_ask; [cbn [req_ok]; unfold size_overflows in Eov; apply Z.leb_gt in Eov; unfold IB, UNIT; lia|]. intros z _. msimp.
destruct (z =? 0); cbn [negb].
{ apply itok_ret. apply HQ. split; [split; [exact HI | apply ub_same_refl] | apply REL_c_mono with 0%nat; [lia | apply REL_refl]]. }
mbinds. eapply new_region_spec; [exact HI | | reflexivity | pose proof (page_round_ge (n + IB + UNIT)); unfold IB, UNIT in *; lia]. intros s1 HI1 Es1. msimp.
set (r := length (st_regions s)).
assert (Hr1 : region_of s1 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)).
{ rewrite Es1. apply region_of_app_new. }
assert (EU1 : forall q a, usedX [] s1 q a <-> usedX [] s q a) by (intros; rewrite Es1; unfold usedX, MTX, MT; cbn; tauto).
assert (NEWM : forall c s', REL [] c Lb s1 s' ->
  (forall rg', region_of s' r = Some rg' -> rg_live rg' = true -> rg_kind rg' = RkMap ->
     exists g a, usedX [] s' g a /\ 0 < am_maplen a /\ prid (am_mem a) = r) -> REL [] c Lb s s').
{ intros c s' HR Hown. eapply (REL_newmap' [] c Lb s s1 s' (page_round (n + IB + UNIT))); [rewrite Es1; reflexivity
  | rewrite Es1; reflexivity | rewrite Es1; unfold hand, nareas; reflexivity | exact (HLn Eth) | exact HR | exact Hown]. }
assert (HNR1 : NRX [] s1) by (intros q Hq; apply HNR; rewrite Es1 in Hq; unfold MT in *; cbn in Hq; exact Hq).
mbinds. apply (itok_with _ _ _ (presR_step_seq s1)).
eapply step_seq_spec; [exact HI1|]. intros s2 HI2 (Em2 & Ea2 & Er2 & Eu2 & Ec2 & _) HR2. msimp. cbn [fst snd] in *.
assert (Hr2 : region_of s2 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)) by (unfold region_of in *; rewrite Er2; exact Hr1).
assert (EU2 : forall q a, usedX [] s2 q a <-> usedX [] s q a) by (intros; rewrite <- EU1; unfold usedX, MTX, MT; rewrite Em2; tauto).
assert (FRESH : forall q a, usedX [] s q a -> (prid (am_mem a) < r)%nat).
{ intros q a Hu. exact (used_group_prid_lt _ _ _ _ q a HI Hu). }
pose proof (page_round_ge (n + IB + UNIT)) as PR1. pose proof (page_round_mod (n + IB + UNIT)) as PR2.
assert (HNR2 : NRX [] s2) by exact (NRX_R1 [] [] s1 s2 HNR1 HR2 (fun q H => match H with end)).
mbinds. apply (itok_with _ _ _ (RM_alloc_meta s2)).
eapply itok_mono; [|exact (alloc_meta_ext [] None U s2 HI2 HNR2)].
intros [og s3] Hamx HRM. cbn [fst snd omk] in HRM. destruct og as [g|]; cbn [AMX] in Hamx.
+ destruct Hamx as (HI3 & NX & Kg & Mg & (Ea3 & Eu3 & Erg3 & Len3 & Ec3) & EU3 & UB3 & Hhk). msimp.
assert (Hm0 : isU s2 g = false).
{ unfold isU. destruct (MT s2 g) as [[| |a]|] eqn:E; try reflexivity. exfalso.
  assert (Hu : usedX [] s2 g a) by (apply usedX_intro; [reflexivity | exact E]).
  apply EU3 in Hu. pose proof (usedX_MT _ _ _ _ Hu) as [_ Hb]. rewrite memb_cons, sptr_eqb_refl in Hb. discriminate. }
pose proof (REL_am [] Lb s2 s3 g HRM Hm0 Mg Hhk) as REL23.
set (maplen := page_round (n + IB + UNIT) / 4096).
assert (Hml : page_round (n + IB + UNIT) = maplen * PGSZ).
{ subst maplen. rewrite Z.mul_comm. unfold PGSZ. pose proof (Z_div_mod_eq_full (page_round (n + IB + UNIT)) 4096). unfold PGSZ in PR2. lia. }
mbinds. change (mkAMeta None None (SP r 0) 0 0 0 63 (page_round (n + IB + UNIT) / 4096) 0 [slot_zero]) with (direct_am r maplen).
eapply install_direct_spec; [exact HI3 | exact NX | apply Erg3; [exact Hr2 | reflexivity] | reflexivity | reflexivity | exact Hml | | |].
{ unfold MMAP_THRESHOLD, IB, UNIT, PGSZ in *. nia. }
{ intros q a Hu Hp. apply EU3, EU2 in Hu. pose proof (FRESH q a Hu). lia. }
intros s4 Es4 HI4 U4 UB4. msimp.
assert (Um3 : isU s3 g = false) by (unfold isU; destruct Mg as [E|E]; rewrite E; reflexivity).
assert (HR34 : R1 [g] s3 s4) by (rewrite Es4; apply R1_upd).
assert (M4 : MT s4 g = Some (MUsed (direct_am r maplen))) by (rewrite Es4; apply MT_upd_same).
assert (NF4 : forall i, ~ FG (direct_am r maplen) i) by (apply noFG; intros x [<-|[]]; reflexivity).
assert (REL34 : REL [g] 0 Lb s3 s4) by exact (REL_install [g] Lb s3 s4 g _ HR34 Um3 M4 NF4).
mbinds. apply itok_get. msimp. mbinds. apply itok_put. msimp.
pose proof (inv_ctx HI4) as (_&_&_&_&_&_&_&_&C9&_).
set (s5 := set_mmap_counter _ s4).
assert (HI5 : Inv [] (Some (g, 0)) U s5) by (apply Inv_set_mmap_counter; [exact HI4 | apply land32_range; lia]).
assert (U5 : usedX [] s5 g (direct_am r maplen)) by (unfold usedX, MTX, MT in *; subst s5; cbn; exact U4).
assert (HR45 : R1 [] s4 s5) by (apply R1_H; reflexivity).
assert (M5 : MT s5 g = Some (MUsed (direct_am r maplen))) by exact (proj1 (usedX_MT _ _ _ _ U5)).
assert (Hstr : stride_of (direct_am r maplen) = maplen * 4096 - UNIT).
{ unfold stride_of, direct_am. cbn [am_last am_maplen am_sc Z.eqb andb].
destruct (maplen =? 0) eqn:E; [apply Z.eqb_eq in E; unfold PGSZ, MMAP_THRESHOLD, UNIT, IB in *; nia | reflexivity]. }
mbinds. eapply (enframe_spec [] U s5 g 0 n _ FUser (direct_am r maplen));
[exact HI5 | exact U5 | exact Hn | rewrite Hstr; unfold PGSZ, UNIT, IB in *; lia | apply land32_range; lia | discriminate | auto
| cbn; lia |].
intros off s6 hdr Hoff Hfit _ Es6 HI6. msimp.
assert (HR56 : R1 [g] s5 s6) by (rewrite Es6; apply R1_upd).
assert (M6 : MT s6 g = Some (MUsed (upd_slot (direct_am r maplen) 0 (mkSlot (Some hdr) (Some (mkFrame off n FUser)))))) by (rewrite Es6; apply MT_upd_same).
assert (REL56 : REL [g] 0 Lb s5 s6).
{ apply (REL_enframe [g] Lb s5 s6 g (direct_am r maplen) 0 _ HR56 M5 M6 ltac:(lia) ltac:(cbn; lia)). intros fr E K. cbn in E. injection E as <-. discriminate. }
assert (REL6 : REL [] 130 Lb s s6).
{ apply REL_c_mono with 2%nat; [lia|]. apply (NEWM 2%nat s6).
  - apply REL_c_mono with (0 + 2)%nat; [lia|]. apply (REL_trans [] 0 2 Lb s1 s2 s6 (REL_R1_0 _ _ _ _ HR2)).
    apply (REL_shift g [] 1 Lb s2 s6); [|left; rewrite M6; discriminate].
    exact (REL_trans _ _ _ _ _ _ _ REL23 (REL_trans _ _ _ _ _ _ _ REL34 (REL_trans _ _ _ _ _ _ _ (REL_R1_0 _ _ _ _ HR45) REL56))).
  - intros rg' _ _ _. exists g, (upd_slot (direct_am r maplen) 0 (mkSlot (Some hdr) (Some (mkFrame off n FUser)))).
    split; [apply usedX_nil_MT; exact M6|]. split; [change (0 < maplen); unfold PGSZ, MMAP_THRESHOLD, IB, UNIT in *; nia | reflexivity]. }
apply itok_ret. apply HQ. split; [|exact REL6]. split; [exact HI6|]. cbn [fst snd].
exists g, (upd_slot (direct_am r maplen) 0 (mkSlot (Some hdr) (Some (mkFrame off n FUser)))), 0, off. split.
{ split; [rewrite Es6; apply usedX_upd; left; auto|]. cbn. split; [lia|]. split; reflexivity. }
rewrite Es6. eapply (enframe_inserts [] (Some (g, 0)) U s s5 g (direct_am r maplen) 0); [exact HI5 | | | cbn; lia | reflexivity | reflexivity | reflexivity].
* eapply ub_same_trans; [| apply ub_same_metas; subst s5; reflexivity]. eapply ub_same_trans; [| exact UB4].
eapply ub_same_trans; [| exact UB3]. apply ub_same_metas. rewrite Em2, Es1. reflexivity.
* unfold usedX, MTX in U5. cbn in U5. exact U5.
+ destruct Hamx as (HI3 & (Ea3 & Eu3 & Erg3 & Len3 & Ec3) & EU3 & UB3 & Hh3 & Hk3). msimp.
assert (REL23 : REL [] 0 Lb s2 s3) by exact (REL_am_none [] Lb s2 s3 HRM Hh3).
mbinds. apply itok_ask.
{ cbn [req_ok]. exists (mkRegion RkMap (page_round (n + IB + UNIT)) [] true). cbn [rg_kind rg_live rg_len].
split; [apply Erg3; [exact Hr2 | reflexivity]|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [unfold IB, UNIT; lia|].
apply Forall_forall. intros [q a] Hin Hml. cbn [snd] in *.
apply (used_metas_iff s3 q a (proj1 (inv_keys HI3))) in Hin.
assert (Hu : usedX [] s q a) by (apply EU2, EU3; exact Hin).
pose proof (FRESH q a Hu). lia. }
intros z' _. msimp.
assert (Hr3 : region_of s3 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)) by (apply Erg3; [exact Hr2 | reflexivity]).
mbinds. apply (itok_with _ _ _ (R_kill' r s3)).
eapply upd_region_kill_spec; [exact HI3 | exact Hr3 | reflexivity | |].
{ intros q a Hu _. apply EU3, EU2 in Hu. pose proof (FRESH q a Hu). lia. }
intros s4 HI4 Em4 _ [HR4 Es4]. msimp. cbn [fst snd] in *.
assert (REL4 : REL [] 130 Lb s s4).
{ apply REL_c_mono with 0%nat; [lia|]. apply (NEWM 0%nat s4).
  - exact (REL_trans [] 0 0 _ _ _ _ (REL_R1_0 _ _ _ _ HR2) (REL_trans [] 0 0 _ _ _ _ REL23 (REL_R1_0 _ _ _ _ HR4))).
  - intros rg' E4 L4 _. exfalso. rewrite Es4 in E4.
    assert (Hlt : (r < length (st_regions s3))%nat) by (apply nth_error_Some; unfold region_of in Hr3; rewrite Hr3; discriminate).
    rewrite (region_kill_dead s3 r Hlt rg' E4) in L4. discriminate. }
apply itok_ret. apply HQ. split; [|exact REL4]. split; [exact HI4 |]. cbn [fst snd].
eapply ub_same_trans; [| apply ub_same_metas; exact Em4]. eapply ub_same_trans; [| exact UB3].
apply ub_same_metas. rewrite Em2, Es1. reflexivity.
-
apply Z.leb_gt in Eth.
pose proof (size_to_class_range n ltac:(lia)) as [Hsc0 Hfit0].
mbinds. apply itok_get. msimp. cbn zeta.
set (sc0 := size_to_class n) in *.
match goal with |- itok (bind (match nth (Z.to_nat ?c) _ _ with _ => _ end) _ _) _ => set (sc := c) end.
assert (Hsc : 0 <= sc < 48 /\ n + IB <= class_size sc).
{ subst sc. destruct (_ && (usage_of s sc0 =? 0)) eqn:E.
- apply andb_prop in E as [E _]. apply andb_prop in E as [E _]. apply andb_prop in E as [E _]. apply andb_prop in E as [E E32].
apply andb_prop in E as [_ E4]. apply Z.ltb_lt in E32.
destruct (_ <=? 12); [|auto]. split; [lia|]. pose proof (class_size_mono sc0 (sc0 + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
- auto. }
destruct Hsc as [Hsc Hfit]. clearbody sc.
change (nth (Z.to_nat sc) (st_active s) None) with (active_hd s sc).
mbinds.
match goal with |- itok (?mm s) ?K =>
assert (FAST : itok (mm s) (fun r => match fst r with
| None => snd r = s
| Some (gm, idx) => exists am, Inv [] (Some (gm, idx)) U (snd r) /\ usedX [] (snd r) gm am /\
n + IB <= stride_of am /\ 0 <= idx <= am_last am /\ am_sc am = sc /\
active_hd (snd r) sc = Some gm /\ ub_same s (snd r) end));
[| assert (FASTL : leaves (fun r => R1 [] s (snd r)) (mm s)) by (pose proof (R1_refl s); rgo)] end.
{ destruct (active_hd s sc) as [gm|] eqn:Ehd; [|apply itok_ret; reflexivity].
destruct (head_used _ _ _ _ sc gm HI Hsc Ehd) as (am & Hu & Hsa).
pose proof (usedX_MT _ _ _ _ Hu) as [Mgm NXgm].
mbinds. eapply itok_getm; [exact Mgm|]. msimp.
destruct (am_avail am =? 0) eqn:Eav; [apply itok_ret; reflexivity|]. apply Z.eqb_neq in Eav.
mbinds. apply itok_setm'. msimp. apply itok_ret. cbn [fst snd].
rewrite <- Hsa in Hsc, Ehd.
destruct (take_bit_Inv [] U s gm am HI Hu Hsc Ehd Eav) as (Hk & Hfirst & Hbit & HI1).
pose proof (inv_groups HI gm am Hu) as ((_ & Gai & _) & _).
eexists. split; [exact HI1|]. split; [apply usedX_upd; left; auto|].
split; [|cbn; split; [lia | split; [exact Hsa | split; [rewrite <- Hsa; exact Ehd |
apply ub_same_upd_In; [eapply MT_Some_In_keys; exact Mgm | rewrite Mgm; cbn; apply blocks_of_avail]]]]].
pose proof (avail_bit_not_undersized [] None U s gm am (ctz32 (lowbit (am_avail am))) HI Hu Hsc ltac:(lia)
ltac:(rewrite Z.lor_spec, Hbit; reflexivity)) as Hus.
rewrite Hsa in Hus. cbn. change (stride_of (am_set_avail (am_avail am - lowbit (am_avail am)) am)) with (stride_of am) || idtac.
replace (stride_of (am_set_avail (am_avail am - lowbit (am_avail am)) am)) with (stride_of am) by (destruct am; reflexivity). lia. }
pose proof (itok_leaves_conj _ _ _ FAST FASTL) as FAST2. clear FAST FASTL.
revert FAST2. apply itok_mono. intros [r s1] [Hfast HR1]. cbn [fst snd] in Hfast, HR1. msimp.
mbinds.
match goal with |- itok (?mm s1) ?K =>
assert (SLOW : itok (mm s1) (fun r => REL [] 128 Lb s1 (snd r) /\ match fst r with
| None => Inv [] None U (snd r) /\ ub_same s (snd r)
| Some (gm, idx) => exists am, Inv [] (Some (gm, idx)) U (snd r) /\ usedX [] (snd r) gm am /\
n + IB <= stride_of am /\ 0 <= idx <= am_last am /\ am_sc am = sc /\
active_hd (snd r) sc = Some gm /\ ub_same s (snd r) end)) end.
{ destruct r as [[gm idx]|].
- apply itok_ret. cbn [fst snd]. split; [apply REL_c_mono with 0%nat; [lia | apply REL_refl] | exact Hfast].
- subst s1. mbinds. destruct (alloc_mutual7 Lb NEST_FUEL HLb) as [AS _].
eapply AS; [exact HI | exact HNR | intros q [] | exact Hsc | exact Hn | exact Hfit | apply need_le_fuel; lia |].
intros [idx s2] [[_ [UB2 Hpost]] (REL2 & _ & _)]. cbn [fst snd] in Hpost, UB2, REL2. msimp.
destruct Hpost as [[-> HI2] | (Hidx & g & am & HI2 & Hhd2 & U2 & Sc2 & Str2 & Hlast)].
+ cbn. split; [exact REL2 | split; [exact HI2 | exact UB2]].
+ destruct (idx <? 0) eqn:E; [apply Z.ltb_lt in E; lia|].
mbinds. apply itok_get_head. msimp. change (nth (Z.to_nat sc) (st_active s2) None) with (active_hd s2 sc). rewrite Hhd2.
apply itok_ret. cbn [fst snd]. split; [exact REL2|]. exists am. repeat (split; [assumption|]). split; [lia | split; [exact Sc2 | split; [exact Hhd2 | exact UB2]]]. }
revert SLOW. apply itok_mono. intros [gi s2] [REL12 Hslow]. cbn [fst snd] in Hslow, REL12. msimp.
assert (REL02 : REL [] 128 Lb s s2) by exact (REL_trans [] 0 128 _ _ _ _ (REL_R1_0 _ _ _ _ HR1) REL12).
destruct gi as [[gm idx]|].
2:{ apply itok_ret. apply HQ. split; [exact Hslow | apply REL_c_mono with 128%nat; [lia | exact REL02]]. }
destruct Hslow as (am & HI2 & U2 & Str2 & Hidx & Sc2 & Hhd2 & UB2).
mbinds. apply itok_get. msimp.
pose proof (inv_ctx HI2) as (_&_&_&_&_&_&_&_&C9&_).
assert (H63 : am_sc am <> 63) by lia.
mbinds. eapply (enframe_spec [] U s2 gm idx n (st_mmap_counter s2) FUser am);
[exact HI2 | exact U2 | exact Hn | unfold IB in *; lia | lia | discriminate | intros H; exfalso; exact (H63 H)
| intros _ _; rewrite Sc2; exact Hhd2 |].
intros off s3 hdr Hoff Hofit _ Es3 HI3. msimp.
pose proof (inv_groups HI2 gm am U2) as ((_ & _ & Glen & _) & _).
assert (REL23 : REL [] 0 Lb s2 s3).
{ apply (REL_enframe [] Lb s2 s3 gm am idx _ ltac:(rewrite Es3; apply R1_upd) (proj1 (usedX_MT _ _ _ _ U2)) ltac:(rewrite Es3; apply MT_upd_same)
    ltac:(lia) ltac:(rewrite Glen; lia)). intros fr E K. cbn in E. injection E as <-. discriminate. }
apply itok_ret. apply HQ. split; [|apply REL_c_mono with (128 + 0)%nat; [lia | exact (REL_trans _ _ _ _ _ _ _ REL02 REL23)]].
split; [exact HI3|]. cbn [fst snd].
exists gm, (upd_slot am idx (mkSlot (Some hdr) (Some (mkFrame off n FUser)))), idx, off. split.
{ split; [rewrite Es3; apply usedX_upd; left; pose proof (usedX_MT _ _ _ _ U2) as [_ NXg]; auto|].
pose proof (upd_slot_fields am idx (mkSlot (Some hdr) (Some (mkFrame off n FUser)))) as (_ & Fl & _ & _ & _ & _ & Fss).
rewrite Fl, Fss. split; [lia|]. split; [|reflexivity].
rewrite nth_slot_upd_slot by (try lia; rewrite Glen; lia). rewrite Z.eqb_refl. reflexivity. }
rewrite Es3. destruct (inv_reserved HI2 gm idx eq_refl) as (am_ & U_ & _ & Hfr_ & _). pose proof (usedX_fun _ _ _ _ _ U_ U2) as E_. rewrite E_ in Hfr_.
eapply (enframe_inserts [] (Some (gm, idx)) U s s2 gm am idx); [exact HI2 | exact UB2 | exact (proj1 (usedX_MT _ _ _ _ U2)) | lia | exact Glen | exact Hfr_ | reflexivity].
Qed.
End a.
Print Assumptions malloc_spec7.
