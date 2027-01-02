(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0z.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0z.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0z.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ProofKit/Reusable/YO0z.v: its alloc_meta_spec, renamed alloc_meta_ext, with more in its postcondition. *)
(* Loop-stable allocator budget, part 5: the relation REL that malloc establishes between its start and end state,
   its composition rules, and alloc_meta's richer spec.
   REL X c Lb s s':
   - P1 every used group of s is used in s' with the same geometry;
   - P2 every group frame of s' was a group frame of s (same key and slot) or has its child in s';
   - P3 every live RkMap region of s' was one of s (no longer), or is the region of a mapped group of s' and at most Lb;
   - P4 keys - hand does not decrease;
   - P5 every raw slot of s' was raw in s or is exempt (X);
   - P6 the non-used keys of s' are those of s plus at most c more (a list L), and if hand grew, every non-used key of
     s' is in X or L. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal5a Bal7a Bal7c Bal7d.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition NRX (X : list sptr) (s : astate) : Prop := forall q, MT s q = Some MRaw -> In q X.
Definition XN (X : list sptr) (s : astate) : Prop := forall q, In q X -> isU s q = false.
Definition REL (X : list sptr) (c : nat) (Lb : Z) (s s' : astate) : Prop :=
  (forall q a, usedX [] s q a -> exists a', usedX [] s' q a' /\ geomeq a a') /\
  (forall q a' i, usedX [] s' q a' -> 0 <= i <= am_last a' -> FG a' i -> (exists a, usedX [] s q a /\ FG a i) \/ HasChild s' a' i) /\
  (forall k rg', region_of s' k = Some rg' -> rg_live rg' = true -> rg_kind rg' = RkMap ->
     (exists rg, region_of s k = Some rg /\ rg_live rg = true /\ rg_kind rg = RkMap /\ rg_len rg' <= rg_len rg) \/
     ((exists g a, usedX [] s' g a /\ 0 < am_maplen a /\ prid (am_mem a) = k) /\ rg_len rg' <= Lb)) /\
  (Z.of_nat (length (keys s)) - hand s <= Z.of_nat (length (keys s')) - hand s') /\
  (forall q, MT s' q = Some MRaw -> MT s q = Some MRaw \/ In q X) /\
  (exists L, (length L <= c)%nat /\ (forall q, NU s' q -> NU s q \/ In q L) /\
     (hand s' <= hand s \/ forall q, NU s' q -> In q X \/ In q L)).

(** * Basic facts *)
Lemma In_keys_MT s q : In q (keys s) <-> MT s q <> None.
Proof.
unfold keys, MT. induction (st_metas s) as [|[k x] t IH]; cbn.
- split; [intros []|intros H; exfalso; apply H; reflexivity].
- destruct (sptr_eqb q k) eqn:E.
  + apply sptr_eqb_true in E. subst. split; [discriminate | auto].
  + rewrite <- IH. split; [intros [->|H]; [rewrite sptr_eqb_refl in E; discriminate | exact H] | auto].
Qed.
Lemma MTrel_used_back x b : MTrel x (Some (MUsed b)) -> exists a, x = Some (MUsed a) /\ geomeq a b /\ am_slots b = am_slots a.
Proof.
destruct x as [[pr nx| |a]|]; cbn; intros H.
- destruct H as (? & ? & H). discriminate.
- destruct H as [H|(? & ? & H)]; discriminate.
- destruct H as (b' & E & G & S). injection E as <-. exists a. auto.
- discriminate.
Qed.
Lemma MTrel_raw_back x : MTrel x (Some MRaw) -> x = Some MRaw.
Proof.
destruct x as [[pr nx| |a]|]; cbn; intros H.
- destruct H as (? & ? & H). discriminate.
- reflexivity.
- destruct H as (b' & E & _). discriminate.
- discriminate.
Qed.
Lemma MTrel_used_fwd a y : MTrel (Some (MUsed a)) y -> exists b, y = Some (MUsed b) /\ geomeq a b /\ am_slots b = am_slots a.
Proof. cbn. auto. Qed.
Lemma MTrel_none x y : MTrel x y -> (x = None <-> y = None).
Proof.
destruct x as [[pr nx| |a]|]; cbn; intros H.
- destruct H as (? & ? & ->). split; discriminate.
- destruct H as [->|(? & ? & ->)]; split; discriminate.
- destruct H as (b & -> & _). split; discriminate.
- subst. tauto.
Qed.
Lemma MTrel_NU s s' q : MTrel (MT s q) (MT s' q) -> NU s' q -> NU s q.
Proof.
intros H [K U]. apply In_keys_MT in K. split.
- apply In_keys_MT. intros E. apply K. apply (MTrel_none _ _ H). exact E.
- unfold isU in *. destruct (MT s q) as [[| |a]|] eqn:E; try reflexivity.
  destruct (MTrel_used_fwd a _ H) as (b & E' & _). rewrite E' in U. discriminate.
Qed.
Lemma slot_start_geom a b i : geomeq a b -> slot_start b i = slot_start a i.
Proof. intros (G1 & G2 & G3 & G4). unfold slot_start, stride_of. rewrite G1, G2, G3, G4. reflexivity. Qed.
Lemma FG_slots a b i : am_slots b = am_slots a -> FG b i -> FG a i.
Proof. intros E (fr & H1 & H2). exists fr. unfold nth_slot in *. rewrite <- E. auto. Qed.
Lemma isU_used s q a : usedX [] s q a -> isU s q = true.
Proof. intros H. unfold isU. rewrite (proj1 (usedX_MT _ _ _ _ H)). reflexivity. Qed.
Lemma isU_false s q : isU s q = false -> forall a, ~ usedX [] s q a.
Proof. intros H a Ha. rewrite (isU_used _ _ _ Ha) in H. discriminate. Qed.

(** * Composition *)
Lemma REL_refl X Lb s : REL X 0 Lb s s.
Proof.
split; [intros q a H; exists a; split; [exact H | apply geomeq_refl]|].
split; [intros q a i H _ F; left; exists a; auto|].
split; [intros k rg H1 H2 H3; left; exists rg; auto with zarith|].
split; [lia|]. split; [auto|].
exists []. split; [cbn; lia|]. split; [auto | left; lia].
Qed.
Lemma REL_trans X c1 c2 Lb s1 s2 s3 : REL X c1 Lb s1 s2 -> REL X c2 Lb s2 s3 -> REL X (c1 + c2) Lb s1 s3.
Proof.
intros (A1 & A2 & A3 & A4 & A5 & L1 & AL1 & AN1 & AH1) (B1 & B2 & B3 & B4 & B5 & L2 & BL2 & BN2 & BH2).
split.
{ intros q a H. destruct (A1 q a H) as (a2 & H2 & G2). destruct (B1 q a2 H2) as (a3 & H3 & G3).
  exists a3. split; [exact H3 | eapply geomeq_trans; eauto]. }
split.
{ intros q a3 i H3 Hi F. destruct (B2 q a3 i H3 Hi F) as [(a2 & H2 & F2) | HC]; [|right; exact HC].
  destruct (B1 q a2 H2) as (a3' & H3' & G23). pose proof (usedX_fun _ _ _ _ _ H3' H3) as <-.
  destruct (A2 q a2 i H2 ltac:(destruct G23 as (_ & _ & _ & E); lia) F2) as [L | (c & ac & Hc & Mc & Ec)]; [left; exact L|].
  right. destruct (B1 c ac Hc) as (ac' & Hc' & (G1 & G2 & _ & _)). exists c, ac'. split; [exact Hc'|].
  split; [congruence|]. rewrite G1, Ec. symmetry. apply slot_start_geom. exact G23. }
split.
{ intros k rg3 E3 L3 K3. destruct (B3 k rg3 E3 L3 K3) as [(rg2 & E2 & L2' & K2 & N2) | ((g & a & Hg & Hml & Hp) & N3)].
  - destruct (A3 k rg2 E2 L2' K2) as [(rg1 & E1 & L1' & K1 & N1) | ((g & a & Hg & Hml & Hp) & N2')].
    + left. exists rg1. repeat split; auto. lia.
    + right. destruct (B1 g a Hg) as (a' & Hg' & (G1 & G2 & _)). split; [|lia]. exists g, a'. split; [exact Hg'|]. split; congruence.
  - right. split; [exists g, a; auto | exact N3]. }
split; [lia|].
split; [intros q Hq; destruct (B5 q Hq) as [H|H]; [exact (A5 q H) | right; exact H]|].
exists (L1 ++ L2). split; [rewrite length_app; lia|]. split.
- intros q Hq. destruct (BN2 q Hq) as [H|H]; [destruct (AN1 q H) as [H'|H']; [left; exact H' | right; apply in_or_app; left; exact H'] | right; apply in_or_app; right; exact H].
- destruct (Z_le_gt_dec (hand s3) (hand s1)) as [Le|Gt]; [left; exact Le|]. right. intros q Hq.
  destruct BH2 as [B|B]; [|destruct (B q Hq) as [H|H]; [left; exact H | right; apply in_or_app; right; exact H]].
  destruct AH1 as [A|A]; [lia|]. destruct (BN2 q Hq) as [H|H]; [|right; apply in_or_app; right; exact H].
  destruct (A q H) as [H'|H']; [left; exact H' | right; apply in_or_app; left; exact H'].
Qed.
Lemma REL_shift m X c Lb s1 s2 : REL (m :: X) c Lb s1 s2 -> (MT s2 m <> Some MRaw \/ MT s1 m = Some MRaw) ->
  REL X (S c) Lb s1 s2.
Proof.
intros (A1 & A2 & A3 & A4 & A5 & L & AL & AN & AH) Hm.
split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
split.
{ intros q Hq. destruct (A5 q Hq) as [H|[<-|H]]; [left; exact H | | right; exact H].
  destruct Hm as [Hm|Hm]; [contradiction | left; exact Hm]. }
exists (m :: L). split; [cbn; lia|]. split.
- intros q Hq. destruct (AN q Hq) as [H|H]; [left; exact H | right; right; exact H].
- destruct AH as [H|H]; [left; exact H|]. right. intros q Hq. destruct (H q Hq) as [[<-|H']|H']; [right; left; reflexivity | left; exact H' | right; right; exact H'].
Qed.
Lemma REL_R1 X K Lb s s' : R1 K s s' -> (forall q, In q K -> isU s q = false) ->
  (forall q, In q K -> isU s' q = false /\ MT s' q <> Some MRaw) -> REL X (length K) Lb s s'.
Proof.
intros ((M1 & M2 & M3) & Hh) HK HK'.
assert (NK : forall q a, usedX [] s q a -> ~ In q K) by (intros q a H Hin; pose proof (HK q Hin) as E; rewrite (isU_used _ _ _ H) in E; discriminate).
assert (NK' : forall q a, usedX [] s' q a -> ~ In q K) by (intros q a H Hin; destruct (HK' q Hin) as [E _]; rewrite (isU_used _ _ _ H) in E; discriminate).
split.
{ intros q a H. pose proof (M1 q (NK q a H)) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
  destruct (MTrel_used_fwd _ _ R) as (b & E & G & _). exists b. split; [apply usedX_nil_MT; exact E | exact G]. }
split.
{ intros q a' i H Hi F. left. pose proof (M1 q (NK' q a' H)) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
  destruct (MTrel_used_back _ _ R) as (a & E & G & S). exists a. split; [apply usedX_nil_MT; exact E | eapply FG_slots; eauto]. }
split; [intros k rg H1 H2 H3; left; exact (M3 k rg H1 H2 H3)|].
split; [rewrite Hh; lia|].
split.
{ intros q Hq. left. destruct (in_dec sptr_eq_dec q K) as [Hin|Hn]; [destruct (HK' q Hin) as [_ E]; contradiction|].
  apply MTrel_raw_back. rewrite <- Hq. apply M1. exact Hn. }
exists K. split; [lia|]. split; [|left; lia].
intros q Hq. destruct (in_dec sptr_eq_dec q K) as [Hin|Hn]; [right; exact Hin|]. left. eapply MTrel_NU; [apply M1; exact Hn | exact Hq].
Qed.
Lemma REL_R1_0 X Lb s s' : R1 [] s s' -> REL X 0 Lb s s'.
Proof. intros H. exact (REL_R1 X [] Lb s s' H (fun q H => match H with end) (fun q H => match H with end)). Qed.
Lemma REL_install X Lb s s' m b : R1 [m] s s' -> isU s m = false -> MT s' m = Some (MUsed b) -> (forall i, ~ FG b i) ->
  REL X 0 Lb s s'.
Proof.
intros ((M1 & M2 & M3) & Hh) Hm Hb HF.
assert (Mo : forall q, q <> m -> MTrel (MT s q) (MT s' q)) by (intros q Hq; apply M1; intros [E|[]]; apply Hq; symmetry; exact E).
split.
{ intros q a H. assert (q <> m) by (intros ->; rewrite (isU_used _ _ _ H) in Hm; discriminate).
  pose proof (Mo q H0) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
  destruct (MTrel_used_fwd _ _ R) as (b' & E & G & _). exists b'. split; [apply usedX_nil_MT; exact E | exact G]. }
split.
{ intros q a' i H Hi F. destruct (sptr_eq_dec q m) as [->|Hq].
  - rewrite (proj1 (usedX_MT _ _ _ _ H)) in Hb. injection Hb as ->. exfalso. exact (HF i F).
  - left. pose proof (Mo q Hq) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
    destruct (MTrel_used_back _ _ R) as (a & E & G & S). exists a. split; [apply usedX_nil_MT; exact E | eapply FG_slots; eauto]. }
split; [intros k rg H1 H2 H3; left; exact (M3 k rg H1 H2 H3)|].
split; [rewrite Hh; lia|].
split.
{ intros q Hq. left. destruct (sptr_eq_dec q m) as [->|Hn]; [rewrite Hb in Hq; discriminate|].
  apply MTrel_raw_back. rewrite <- Hq. apply Mo. exact Hn. }
exists []. split; [cbn; lia|]. split; [|left; lia].
intros q Hq. left. destruct (sptr_eq_dec q m) as [->|Hn].
- destruct Hq as [_ U]. unfold isU in U. rewrite Hb in U. discriminate.
- eapply MTrel_NU; [apply Mo; exact Hn | exact Hq].
Qed.
Lemma REL_enframe X Lb s s' g a idx sl : R1 [g] s s' -> MT s g = Some (MUsed a) -> MT s' g = Some (MUsed (upd_slot a idx sl)) ->
  0 <= idx -> (Z.to_nat idx < length (am_slots a))%nat ->
  (forall fr, ss_fr sl = Some fr -> fr_kind fr = FGroup -> HasChild s' (upd_slot a idx sl) idx) -> REL X 0 Lb s s'.
Proof.
intros ((M1 & M2 & M3) & Hh) Ha Ha' Hi0 Hlen Hsl.
assert (Mo : forall q, q <> g -> MTrel (MT s q) (MT s' q)) by (intros q Hq; apply M1; intros [E|[]]; apply Hq; symmetry; exact E).
pose proof (upd_slot_fields a idx sl) as (Fm & Fl & Fsc & Fml & _).
assert (Gg : geomeq a (upd_slot a idx sl)) by (repeat split; assumption).
split.
{ intros q b H. destruct (sptr_eq_dec q g) as [->|Hq].
  - rewrite (proj1 (usedX_MT _ _ _ _ H)) in Ha. injection Ha as <-. exists (upd_slot b idx sl). split; [apply usedX_nil_MT; exact Ha' | exact Gg].
  - pose proof (Mo q Hq) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
    destruct (MTrel_used_fwd _ _ R) as (b' & E & G & _). exists b'. split; [apply usedX_nil_MT; exact E | exact G]. }
split.
{ intros q a' i H Hi F. destruct (sptr_eq_dec q g) as [->|Hq].
  - rewrite (proj1 (usedX_MT _ _ _ _ H)) in Ha'. injection Ha' as ->.
    destruct F as (fr & Efr & Ek). rewrite nth_slot_upd_slot in Efr by (try lia; exact Hlen).
    destruct (i =? idx) eqn:Ei.
    + apply Z.eqb_eq in Ei. subst i. right. exact (Hsl fr Efr Ek).
    + left. exists a. split; [apply usedX_nil_MT; exact Ha | exists fr; auto].
  - left. pose proof (Mo q Hq) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
    destruct (MTrel_used_back _ _ R) as (b & E & G & S). exists b. split; [apply usedX_nil_MT; exact E | eapply FG_slots; eauto]. }
split; [intros k rg H1 H2 H3; left; exact (M3 k rg H1 H2 H3)|].
split; [rewrite Hh; lia|].
split.
{ intros q Hq. left. destruct (sptr_eq_dec q g) as [->|Hn]; [rewrite Ha' in Hq; discriminate|].
  apply MTrel_raw_back. rewrite <- Hq. apply Mo. exact Hn. }
exists []. split; [cbn; lia|]. split; [|left; lia].
intros q Hq. left. destruct (sptr_eq_dec q g) as [->|Hn].
- destruct Hq as [_ U]. unfold isU in U. rewrite Ha' in U. discriminate.
- eapply MTrel_NU; [apply Mo; exact Hn | exact Hq].
Qed.
(** A new live RkMap region, owned at the end (or dead). *)
Lemma REL_newmap X c Lb s s1 s' len : st_regions s1 = st_regions s ++ [mkRegion RkMap len [] true] ->
  st_metas s1 = st_metas s -> hand s1 = hand s -> REL X c Lb s1 s' ->
  (forall rg', region_of s' (length (st_regions s)) = Some rg' -> rg_live rg' = true -> rg_kind rg' = RkMap ->
     (exists g a, usedX [] s' g a /\ 0 < am_maplen a /\ prid (am_mem a) = length (st_regions s)) /\ rg_len rg' <= Lb) ->
  REL X c Lb s s'.
Proof.
intros Er Em Eh (A1 & A2 & A3 & A4 & A5 & L & AL & AN & AH) Hnew.
assert (EU : forall q a, usedX [] s1 q a <-> usedX [] s q a) by (intros; unfold usedX, MTX, MT; rewrite Em; tauto).
assert (EMT : forall q, MT s1 q = MT s q) by (intros; unfold MT; rewrite Em; reflexivity).
assert (EK : keys s1 = keys s) by (unfold keys; rewrite Em; reflexivity).
assert (ENU : forall q, NU s1 q <-> NU s q) by (intros q; unfold NU, isU; rewrite EK, EMT; tauto).
split; [intros q a H; apply A1, EU, H|].
split; [intros q a i H Hi F; destruct (A2 q a i H Hi F) as [(b & Hb & Fb)|HC]; [left; exists b; split; [apply EU; exact Hb | exact Fb] | right; exact HC]|].
split.
{ intros k rg' E' L' K'. destruct (A3 k rg' E' L' K') as [(rg & E1 & L1 & K1 & N1) | R]; [|right; exact R].
  unfold region_of in E1. rewrite Er in E1.
  destruct (Nat.lt_ge_cases k (length (st_regions s))) as [Lt|Ge].
  - rewrite nth_error_app1 in E1 by exact Lt. left. exists rg. auto.
  - rewrite nth_error_app2 in E1 by exact Ge. destruct (k - length (st_regions s))%nat as [|j] eqn:Ej.
    + right. assert (k = length (st_regions s)) by lia. subst k. exact (Hnew rg' E' L' K').
    + destruct j; discriminate. }
split; [rewrite <- EK, <- Eh; exact A4|].
split; [intros q Hq; rewrite <- EMT; exact (A5 q Hq)|].
exists L. split; [exact AL|]. split; [intros q Hq; rewrite <- ENU; exact (AN q Hq)|].
rewrite <- Eh. destruct AH as [H|H]; [left; exact H | right; exact H].
Qed.

(** * alloc_meta: its spec with the branch facts *)
Definition AMX (X : list sptr) (R : option (sptr * Z)) (U : Z -> Z) (s : astate) (r : option sptr * astate) : Prop :=
  match r with
  | (None, s') => Inv X R U s' /\ am_frame s s' /\ (forall g am, usedX X s' g am <-> usedX X s g am) /\ ub_same s s' /\
      hand s' = hand s /\ keys s' = keys s
  | (Some m, s') => Inv (m :: X) R U s' /\ memb m X = false /\ In m (keys s') /\
      (MT s' m = Some MRaw \/ MT s' m = Some (MFree None None)) /\ am_frame s s' /\
      (forall g am, usedX (m :: X) s' g am <-> usedX X s g am) /\ ub_same s s' /\
      ((hand s' = hand s /\ keys s' = keys s) \/
       (hand s' = hand s + 1 /\ length (keys s') = S (length (keys s)) /\ MT s m = None /\
        forall q, NU s' q -> In q X \/ q = m))
  end.
Lemma alloc_meta_ext X R U s : Inv X R U s -> NRX X s -> itok (alloc_meta s) (AMX X R U s).
Proof.
intros HI HNR.
unfold alloc_meta. mbinds. apply itok_modify. msimp.
set (s0 := set_init_done true s).
assert (HI0 : Inv X R U s0) by (apply Inv_set_init_done; exact HI).
assert (Fr0 : am_frame s s0) by (repeat split; try reflexivity; intros k rg Hk _; exact Hk).
assert (Hinit0 : st_init_done s0 = true) by reflexivity.
mbinds. eapply dequeue_head_free_spec; [exact HI0 | |].
-
intros Hfh Hnofree. msimp. mbinds. apply itok_get. msimp.
assert (NU0 : forall q, NU s0 q -> In q X).
{ intros q [Kq Uq]. apply In_keys_MT in Kq. unfold isU in Uq.
  destruct (MT s0 q) as [[pr nx| |a]|] eqn:E; try discriminate; [|apply HNR; exact E | contradiction].
  destruct (in_dec sptr_eq_dec q X) as [Hin|Hn]; [exact Hin|]. exfalso. apply (Hnofree q pr nx).
  unfold MTX. replace (memb q X) with false by (symmetry; apply memb_false_notIn; exact Hn). exact E. }
assert (TAKE : forall s1, Inv X R U s1 -> am_frame s s1 -> st_metas s1 = st_metas s -> 0 < st_avail_meta_count s1 ->
  hand s1 = hand s ->
  itok ((s2 <- get ;;
  put (set_avail_meta (padd (st_avail_meta s2) META_SIZE) (set_avail_meta_count (st_avail_meta_count s2 - 1) s2)) ;;
  setslot (st_avail_meta s2) MRaw ;; ret (Some (st_avail_meta s2))) s1) (AMX X R U s)).
{ intros s1 HI1 Fr1 Em1 Hc1 Hh1.
  mbinds. apply itok_get. msimp. mbinds. apply itok_put. msimp. mbinds. apply itok_setslot'. msimp. apply itok_ret.
  destruct (take_slot_Inv X R U s1 HI1 Hc1) as (Hfresh & NX & HI2 & EU2).
  assert (EMT1 : forall q, MT s1 q = MT s q) by (intros; unfold MT; rewrite Em1; reflexivity).
  assert (EK1 : keys s1 = keys s) by (unfold keys; rewrite Em1; reflexivity).
  cbn [AMX]. split; [exact HI2|]. split; [exact NX|].
  split; [rewrite keys_upd_notIn by exact Hfresh; apply in_app_iff; right; left; reflexivity|].
  split; [left; apply MT_upd_same|].
  split; [eapply am_frame_trans; [exact Fr1|]; repeat split; try reflexivity; intros k rg Hk _; exact Hk|].
  split; [intros g am; rewrite EU2; unfold usedX, MTX, MT; rewrite Em1; reflexivity|].
  split; [eapply ub_same_trans; [| apply ub_same_upd_notIn; [exact Hfresh | reflexivity]]; apply ub_same_metas; exact Em1|].
  right. split.
  { unfold hand, nareas in *. cbn. rewrite <- Hh1. lia. }
  split; [rewrite keys_upd_notIn by exact Hfresh; rewrite length_app; cbn [length]; rewrite <- EK1; unfold keys; cbn [st_metas set_avail_meta set_avail_meta_count]; lia|].
  split; [rewrite <- EMT1; unfold MT; apply mlookup_None_iff; exact Hfresh|].
  intros q [Kq Uq]. destruct (sptr_eq_dec q (st_avail_meta s1)) as [E|Hn]; [right; exact E|]. left. apply NU0.
  assert (EQ : MT (upd_meta (st_avail_meta s1) MRaw (set_avail_meta (padd (st_avail_meta s1) META_SIZE)
    (set_avail_meta_count (st_avail_meta_count s1 - 1) s1))) q = MT s0 q).
  { rewrite MT_upd_other by exact Hn. unfold MT. cbn. rewrite Em1. reflexivity. }
  split.
  - apply In_keys_MT. rewrite <- EQ. apply In_keys_MT. exact Kq.
  - unfold isU in *. rewrite <- EQ. exact Uq. }
destruct (0 <? st_avail_meta_count s0) eqn:Ec.
+ apply Z.ltb_lt in Ec. mbinds. apply itok_ret. msimp. cbn [negb].
  apply TAKE; [exact HI0 | exact Fr0 | reflexivity | exact Ec | reflexivity].
+ apply Z.ltb_ge in Ec. pose proof (inv_keys HI0) as (_ & _ & _ & _ & Krange).
  assert (Hm0 : st_avail_meta_count s0 = 0) by lia.
  apply itok_bind.
  eapply itok_mono; [|apply (itok_leaves_conj _ (fun r => Inv X R U (snd r) /\ am_frame s0 (snd r) /\ st_metas (snd r) = st_metas s0 /\ (fst r = true -> 0 < st_avail_meta_count (snd r))) _ (new_area_spec X R U s0 _ HI0 Hm0 Hinit0 (fun ok s' H1 H2 H3 H4 H5 => conj H1 (conj H2 (conj H3 H5)))) (LG_new_area s0 Hm0 ltac:(lia)))].
  intros [ok s1] ((HI1 & Fr1 & Em1 & Hok) & _ & _ & Hh1). cbn [fst snd] in *. msimp. destruct ok; cbn [negb].
  * apply TAKE; [exact HI1 | eapply am_frame_trans; [exact Fr0 | exact Fr1] | rewrite Em1; reflexivity | apply Hok; reflexivity | exact Hh1].
  * apply itok_ret. cbn [AMX]. split; [exact HI1|]. split; [eapply am_frame_trans; [exact Fr0 | exact Fr1]|].
    split; [intros g am; unfold usedX, MTX, MT; rewrite Em1; reflexivity|].
    split; [apply ub_same_metas; rewrite Em1; reflexivity|]. split; [exact Hh1|]. unfold keys. rewrite Em1. reflexivity.
-
intros m s' HI' NX Mm Sb Ea EU UB. msimp. apply itok_ret. cbn [AMX].
split; [exact HI'|]. split; [exact NX|]. split; [eapply MT_Some_In_keys; exact Mm|]. split; [right; exact Mm|].
split.
{ eapply am_frame_trans; [exact Fr0|].
  destruct Sb as (E1&E2&E3&E4&E5&E6&E7&E8&E9&E10&E11&E12&E13&E14&E15&E16&E17).
  repeat split; try assumption.
  * intros k rg Hk _. unfold region_of in *. rewrite E15. exact Hk.
  * rewrite E15. lia. }
split; [intros g am; rewrite EU; reflexivity|].
split; [eapply ub_same_trans; [apply ub_same_metas; reflexivity | exact UB]|].
left. destruct Sb as (E1&E2&E3&E4&E5&E6&E7&E8&E9&E10&E11&E12&E13&E14&E15&E16&E17).
split; [unfold hand, nareas; rewrite E16, E4; reflexivity | exact E17].
Qed.
End a.
