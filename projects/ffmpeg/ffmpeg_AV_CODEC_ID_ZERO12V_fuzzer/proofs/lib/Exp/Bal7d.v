(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0m.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0m.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0m.v for ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/Reusable/YO0m.v: its leaves_and, renamed leaves_and', with another proof; the rest is new. *)
(* Loop-stable allocator budget, part 4: syntactic facts about install_group, free_meta, enframe, the area code and
   alloc_meta (by walking the code; no allocator invariant). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal7a Bal7c.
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
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (bind (setslot ?p ?x) ?k ?s) =>
    eapply (L_setslot_K K s0 s p); [assumption | simpl; tauto | intros ? ?]
| |- leaves _ (bind (if ?c then _ else _) _ _) => destruct c
| |- leaves _ (bind (match ?x with _ => _ end) _ _) => destruct x
| |- leaves _ ((if ?c then _ else _) _) => destruct c
| |- leaves _ ((match ?x with _ => _ end) _) => destruct x
| |- presR (bind _ _) => apply presR_bind; [ | intros ? ]
| |- presR (if ?c then _ else _) => destruct c
| |- presR (match ?x with _ => _ end) => destruct x
| |- presR _ => solve [auto with presR]
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (bind ?m ?k ?s) =>
    eapply (LR_bind K s0 m k s); [assumption | solve [auto with presR | repeat rstep] | intros ? ? ?]
| |- leaves (fun r => R1 ?K ?s0 (snd r)) (?m ?s) =>
    apply (LR_one K s0 m s); [assumption | solve [auto with presR]]
end.
Ltac rgo := repeat (cbv zeta; rstep).

Lemma R1_self K s : R1 K s s.
Proof. eapply R1_mono; [|apply R1_refl]. intros q []. Qed.
Lemma R_install m sc cnt aidx maplen mem sl s :
  leaves (fun r => R1 [m] s (snd r)) (install_group m sc cnt aidx maplen mem sl s).
Proof. pose proof (R1_self [m] s). unfold install_group. rgo. Qed.
Lemma R_free_meta m s : leaves (fun r => R1 [m] s (snd r)) (free_meta m s).
Proof. pose proof (R1_self [m] s). unfold free_meta. rgo. Qed.
Lemma R_enframe g idx n ctr k s : leaves (fun r => R1 [g] s (snd r)) (enframe g idx n ctr k s).
Proof. pose proof (R1_self [g] s). unfold enframe. rgo. Qed.

(** * Regions: lupd and the area code *)
Lemma nth_error_lupd {X} (l : list X) : forall r v i,
  nth_error (lupd l r v) i = if Nat.eqb i r then (if Nat.ltb r (length l) then Some v else None) else nth_error l i.
Proof.
induction l as [|x t IH]; intros r v i.
- cbn. destruct (Nat.eqb i r); destruct i; reflexivity.
- destruct r as [|r], i as [|i]; cbn; try reflexivity. rewrite IH. reflexivity.
Qed.
Definition fgood (f : region -> region) : Prop :=
  forall rg, rg_live (f rg) = true -> rg_kind (f rg) = RkMap -> rg_live rg = true /\ rg_kind rg = RkMap /\ rg_len (f rg) <= rg_len rg.
Lemma MAPS_upd s r f d : fgood f -> MAPS s (set_regions (lupd (st_regions s) r (f (nth r (st_regions s) d))) s).
Proof.
intros Hf k rg' Hk Hl Hm. unfold region_of in *. cbn [st_regions set_regions] in Hk. rewrite nth_error_lupd in Hk.
destruct (Nat.eqb k r) eqn:E.
- apply Nat.eqb_eq in E. subst k. destruct (Nat.ltb r (length (st_regions s))) eqn:Lt; [|discriminate].
  apply Nat.ltb_lt in Lt. injection Hk as <-. destruct (Hf _ Hl Hm) as (A & B & C).
  exists (nth r (st_regions s) d). split; [apply nth_error_nth'; exact Lt|]. auto.
- exists rg'. auto with zarith.
Qed.
Lemma MAPS_app s rg : rg_kind rg <> RkMap -> MAPS s (set_regions (st_regions s ++ [rg]) s).
Proof.
intros Hk k rg' Hr Hl Hm. unfold region_of in *. cbn [st_regions set_regions] in Hr.
destruct (Nat.lt_ge_cases k (length (st_regions s))) as [Lt|Ge].
- rewrite nth_error_app1 in Hr by exact Lt. exists rg'. auto with zarith.
- rewrite nth_error_app2 in Hr by exact Ge. destruct (k - length (st_regions s))%nat as [|j]; cbn in Hr.
  + injection Hr as <-. contradiction.
  + destruct j; discriminate.
Qed.

Definition G (s s' : astate) : Prop :=
  MAPS s s' /\ st_metas s' = st_metas s /\ st_areas s' = st_areas s /\ st_avail_meta_count s' = st_avail_meta_count s.
Lemma G_refl s : G s s. Proof. split; [apply MAPS_refl | auto]. Qed.
Lemma G_trans s1 s2 s3 : G s1 s2 -> G s2 s3 -> G s1 s3.
Proof. intros (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). split; [eapply MAPS_trans; eauto | split; [congruence | split; congruence]]. Qed.
Lemma G_same s s' : st_metas s' = st_metas s -> st_areas s' = st_areas s -> st_avail_meta_count s' = st_avail_meta_count s ->
  st_regions s' = st_regions s -> G s s'.
Proof. intros E1 E2 E3 E4. split; [apply MAPS_regions; exact E4 | auto]. Qed.
Lemma LG_ret {A} s0 (a : A) s : G s0 s -> leaves (fun r => G s0 (snd r)) (ret a s).
Proof. intros H. exact H. Qed.
Lemma LG_ask {B} s0 q (k : bool -> M B) s : G s0 s -> (forall b, leaves (fun r => G s0 (snd r)) (k b s)) ->
  leaves (fun r => G s0 (snd r)) (bind (ask q) k s).
Proof. intros H Hk. unfold bind at 1, ask. cbn [ibind leaves]. intros z _. apply Hk. Qed.
Lemma LG_modify {B} s0 f (k : unit -> M B) s : G s0 s -> G s (f s) ->
  (forall s', G s0 s' -> leaves (fun r => G s0 (snd r)) (k tt s')) -> leaves (fun r => G s0 (snd r)) (bind (modify f) k s).
Proof. intros H Hf Hk. unfold bind at 1, modify. cbn [ibind]. apply Hk. eapply G_trans; eauto. Qed.
Lemma LG_new_region {B} s0 kd len (k : nat -> M B) s : kd <> RkMap -> G s0 s ->
  (forall s', G s0 s' -> leaves (fun r => G s0 (snd r)) (k (length (st_regions s)) s')) ->
  leaves (fun r => G s0 (snd r)) (bind (new_region kd len) k s).
Proof.
intros Hkd H Hk. unfold bind at 1, new_region. cbn [ibind]. unfold bind at 1, get. cbn [ibind]. unfold bind at 1, put. cbn [ibind].
unfold ret. cbn [ibind]. apply Hk. eapply G_trans; [exact H|]. split; [apply MAPS_app; exact Hkd | auto].
Qed.
Lemma LG_upd_region {B} s0 r f (k : unit -> M B) s : fgood f -> G s0 s ->
  (forall s', G s0 s' -> leaves (fun r => G s0 (snd r)) (k tt s')) -> leaves (fun r => G s0 (snd r)) (bind (upd_region r f) k s).
Proof.
intros Hf H Hk. unfold bind at 1, upd_region, modify. cbn [ibind]. apply Hk. eapply G_trans; [exact H|].
split; [apply MAPS_upd; exact Hf | auto].
Qed.
Lemma LG_area_from_brk s : leaves (fun r => G s (snd r)) (area_from_brk s).
Proof.
pose proof (G_refl s) as H0. unfold area_from_brk. unfold bind at 1, get. cbn [ibind].
destruct (_ && _); [|apply LG_ret; exact H0].
destruct (st_brk s) as [| |r pages].
- apply LG_ask; [exact H0|]. intros _. apply LG_ask; [exact H0|]. intros ok. destruct ok.
  + apply LG_new_region; [discriminate | exact H0 |]. intros s1 H1. apply LG_modify; [exact H1 | apply G_same; reflexivity |].
    intros s2 H2. apply LG_ask; [exact H2|]. intros _. apply LG_ret; exact H2.
  + apply LG_modify; [exact H0 | apply G_same; reflexivity |]. intros s2 H2. apply LG_ret; exact H2.
- apply LG_ret; exact H0.
- apply LG_ask; [exact H0|]. intros ok. destruct ok.
  + apply LG_upd_region; [intros rg Hl Hk; discriminate | exact H0 |]. intros s1 H1.
    apply LG_modify; [exact H1 | apply G_same; reflexivity |]. intros s2 H2. apply LG_ret; exact H2.
  + apply LG_modify; [exact H0 | apply G_same; reflexivity |]. intros s2 H2. apply LG_ret; exact H2.
Qed.
Lemma LG_area_from_mmap s : leaves (fun r => G s (snd r)) (area_from_mmap s).
Proof.
pose proof (G_refl s) as H0. unfold area_from_mmap. unfold bind at 1, get. cbn [ibind].
destruct (_ =? 0); [|apply LG_ret; exact H0]. cbv zeta.
apply LG_ask; [exact H0|]. intros ok. destruct ok; [|apply LG_ret; exact H0].
apply LG_new_region; [discriminate | exact H0 |]. intros s1 H1. apply LG_modify; [exact H1 | apply G_same; reflexivity |].
intros s2 H2. apply LG_ret; exact H2.
Qed.
(** open_area: either nothing changes, or one area is appended and avail_meta_count becomes METAS_PER_AREA. *)
Definition GO (s s' : astate) : Prop :=
  MAPS s s' /\ st_metas s' = st_metas s /\
  ((st_areas s' = st_areas s /\ st_avail_meta_count s' = st_avail_meta_count s) \/
   (exists p, st_areas s' = st_areas s ++ [p] /\ st_avail_meta_count s' = METAS_PER_AREA)).
Lemma LG_open_area nu s : leaves (fun r => GO s (snd r)) (open_area nu s).
Proof.
unfold open_area. unfold bind at 1, get. cbn [ibind]. cbv zeta.
set (p := st_avail_meta_areas s).
assert (FIN : forall s1, G s s1 -> leaves (fun r => GO s (snd r)) (bind (modify (fun s =>
  set_avail_meta_area_count (st_avail_meta_area_count s - 1) (set_avail_meta_areas (padd p 4096) (set_area_tail (Some p)
  (set_area_head (match st_area_head s with None => Some p | h => h end) (set_areas (st_areas s ++ [p])
  (set_avail_meta_count METAS_PER_AREA (set_avail_meta (padd p AREA_HDR) s)))))))) (fun _ => ret true) s1)).
{ intros s1 (A1 & A2 & A3 & A4). unfold bind at 1, modify. cbn [ibind]. unfold ret. cbn [leaves snd].
  split; [eapply MAPS_trans; [exact A1 | apply MAPS_regions; reflexivity]|]. split; [cbn; exact A2|].
  right. exists p. cbn. rewrite A3. split; reflexivity. }
destruct nu.
- unfold bind at 1, ask. cbn [ibind leaves]. intros z _. destruct (negb (negb (z =? 0))); cbn [negb].
  + unfold ret. cbn [leaves snd]. split; [apply MAPS_refl | auto].
  + unfold bind at 1, upd_region. unfold modify at 1. cbn [ibind]. apply FIN. split; [apply (MAPS_upd s (prid p) (fun rg => mkRegion (rg_kind rg) (rg_len rg) (rg_rw rg ++ [poff p]) (rg_live rg)) (mkRegion RkMap 0 [] false)); intros rg Hl Hk; cbn in *; auto with zarith | auto].
- unfold bind at 1, ret. cbn [ibind negb]. unfold bind at 1, ret. cbn [ibind]. apply FIN. apply G_refl.
Qed.
Lemma leaves_and' {A} (P Q : A -> Prop) (t : itree astate A) : leaves P t -> leaves Q t -> leaves (fun a => P a /\ Q a) t.
Proof. induction t as [a|q snap k IH|e]; cbn; auto. Qed.
(** The area code started with avail_meta_count = 0 keeps hand and the metas, and adds no live map region. *)
Lemma LG_new_area s : st_avail_meta_count s = 0 -> 0 <= st_avail_meta_count s ->
  leaves (fun r => MAPS s (snd r) /\ st_metas (snd r) = st_metas s /\ hand (snd r) = hand s)
    ((nu <- area_from_brk ;; rs <- area_from_mmap ;; if rs then open_area nu else ret false) s).
Proof.
intros H0 _. eapply L_bind; [apply LG_area_from_brk|]. intros nu s1 (A1 & A2 & A3 & A4). cbn [snd] in *.
eapply L_bind; [apply LG_area_from_mmap|]. intros rs s2 (B1 & B2 & B3 & B4). cbn [snd] in *.
destruct rs.
- eapply leaves_mono; [|apply LG_open_area]. intros [b s3] (C1 & C2 & C3). cbn [snd] in *.
  split; [eapply MAPS_trans; [eapply MAPS_trans; eauto | exact C1]|]. split; [congruence|].
  unfold hand, nareas. destruct C3 as [(D1 & D2) | (p & D1 & D2)].
  + rewrite D1, D2, B3, B4, A3, A4. reflexivity.
  + rewrite D1, D2, B3, A3, length_app. cbn [length]. rewrite H0. unfold METAS_PER_AREA. lia.
- unfold ret. cbn [leaves snd]. split; [eapply MAPS_trans; eauto|]. split; [congruence|].
  unfold hand, nareas. rewrite B3, B4, A3, A4. reflexivity.
Qed.

(** * alloc_meta, syntactically: outside the returned meta nothing changes kind; metas only grow; no new live map
    region. *)
Definition omk (o : option sptr) : list sptr := match o with Some m => [m] | None => [] end.
Lemma RM_metas s s' : st_metas s' = st_metas s -> MAPS s s' -> RM [] s s'.
Proof. intros E HM. split; [intros q _; unfold MT; rewrite E; apply MTrel_refl|]. split; [unfold keys; rewrite E; lia | exact HM]. Qed.
Lemma RM_alloc_meta s : leaves (fun r => RM (omk (fst r)) s (snd r)) (alloc_meta s).
Proof.
unfold alloc_meta. unfold bind at 1, modify. cbn [ibind].
set (s0 := set_init_done true s).
assert (H0 : R1 [] s s0) by (apply R1_H; reflexivity).
eapply L_bind; [apply presR_dequeue_head|]. intros fm s1 H1. cbn [snd] in H1.
pose proof (proj1 (R1_trans0 [] s s0 s1 H0 H1)) as H01.
destruct fm as [m|].
{ unfold ret. cbn [leaves fst snd omk]. eapply RM_mono; [|exact H01]; intros q []. }
unfold bind at 1, get. cbn [ibind].
eapply (L_bind (fun r => RM [] s (snd r))).
{ destruct (0 <? st_avail_meta_count s1).
  - unfold ret. cbn [leaves snd]. exact H01.
  - eapply L_bind; [apply LG_area_from_brk|]. intros nu s2 (A1 & A2 & _). cbn [snd] in *.
    eapply L_bind; [apply LG_area_from_mmap|]. intros rs s3 (B1 & B2 & _). cbn [snd] in *.
    destruct rs.
    + eapply leaves_mono; [|apply LG_open_area]. intros [b s4] (C1 & C2 & _). cbn [snd] in *.
      exact (RM_trans [] [] _ _ _ H01 (RM_metas s1 s4 ltac:(congruence) (MAPS_trans _ _ _ (MAPS_trans _ _ _ A1 B1) C1))).
    + unfold ret. cbn [leaves snd]. exact (RM_trans [] [] _ _ _ H01 (RM_metas s1 s3 ltac:(congruence) (MAPS_trans _ _ _ A1 B1))). }
intros ok s2 H2. cbn [snd] in H2. destruct (negb ok).
- unfold ret. cbn [leaves fst snd omk]. exact H2.
- unfold bind at 1, get. cbn [ibind]. unfold bind at 1, put. cbn [ibind]. unfold bind at 1, setslot, modify. cbn [ibind].
  unfold ret. cbn [leaves fst snd omk].
  apply (RM_trans [] [st_avail_meta s2] s (set_avail_meta (padd (st_avail_meta s2) META_SIZE) (set_avail_meta_count (st_avail_meta_count s2 - 1) s2))).
  + apply (RM_trans [] [] s s2); [exact H2 | apply RM_metas; [reflexivity | apply MAPS_regions; reflexivity]].
  + exact (proj1 (R1_upd _ _ _)).
Qed.
End a.
