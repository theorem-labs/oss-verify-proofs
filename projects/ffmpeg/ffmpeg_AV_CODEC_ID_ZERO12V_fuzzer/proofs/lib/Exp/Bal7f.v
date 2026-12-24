(* Loop-stable allocator budget, part 6: more REL rules (alloc_meta's step, a group frame with its child, a new mapped
   region, free_meta), and the side invariants NRX/XN along R1 steps. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal5a Bal7a Bal7c Bal7d Bal7e.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Lemma itok_with {A} (t : itree astate A) (P Q : A -> Prop) : leaves P t -> itok t (fun r => P r -> Q r) -> itok t Q.
Proof. intros HL HI. eapply itok_mono; [|exact (itok_leaves_conj _ _ _ HI HL)]. intros r [H1 H2]. exact (H1 H2). Qed.
Lemma REL_c_mono X c c' Lb s s' : (c <= c')%nat -> REL X c Lb s s' -> REL X c' Lb s s'.
Proof.
intros Hc (A1 & A2 & A3 & A4 & A5 & L & AL & AN & AH). repeat (split; [assumption|]). exists L. split; [lia | auto].
Qed.
Lemma NRX_REL X c Lb s s' : NRX X s -> REL X c Lb s s' -> NRX X s'.
Proof. intros H (_ & _ & _ & _ & A5 & _) q Hq. destruct (A5 q Hq) as [E|E]; [exact (H q E) | exact E]. Qed.
Lemma NRX_R1 X K s s' : NRX X s -> R1 K s s' -> (forall q, In q K -> MT s' q <> Some MRaw) -> NRX X s'.
Proof.
intros H ((M1 & _) & _) HK q Hq. destruct (in_dec sptr_eq_dec q K) as [Hin|Hn]; [exfalso; exact (HK q Hin Hq)|].
apply H. apply MTrel_raw_back. rewrite <- Hq. apply M1. exact Hn.
Qed.
Lemma XN_R1 X K s s' : XN X s -> R1 K s s' -> (forall q, In q X -> ~ In q K) -> XN X s'.
Proof.
intros H ((M1 & _) & _) HK q Hq. pose proof (H q Hq) as U. pose proof (M1 q (HK q Hq)) as R.
unfold isU in *. destruct (MT s' q) as [[| |b]|] eqn:E; try reflexivity.
destruct (MTrel_used_back _ _ R) as (a & Ea & _). rewrite Ea in U. discriminate.
Qed.
Lemma isU_R1 K s s' q : R1 K s s' -> ~ In q K -> isU s q = false -> isU s' q = false.
Proof.
intros ((M1 & _) & _) Hq U. pose proof (M1 q Hq) as R. unfold isU in *. destruct (MT s' q) as [[| |b]|] eqn:E; try reflexivity.
destruct (MTrel_used_back _ _ R) as (a & Ea & _). rewrite Ea in U. discriminate.
Qed.

(** alloc_meta's step *)
Lemma REL_am X Lb s s1 m : RM [m] s s1 -> isU s m = false -> (MT s1 m = Some MRaw \/ MT s1 m = Some (MFree None None)) ->
  ((hand s1 = hand s /\ keys s1 = keys s) \/
   (hand s1 = hand s + 1 /\ length (keys s1) = S (length (keys s)) /\ MT s m = None /\ forall q, NU s1 q -> In q X \/ q = m)) ->
  REL (m :: X) 1 Lb s s1.
Proof.
intros (M1 & M2 & M3) Hm Hm1 Hh.
assert (Mo : forall q, q <> m -> MTrel (MT s q) (MT s1 q)) by (intros q Hq; apply M1; intros [E|[]]; apply Hq; symmetry; exact E).
assert (Um1 : isU s1 m = false) by (unfold isU; destruct Hm1 as [E|E]; rewrite E; reflexivity).
split.
{ intros q a H. assert (q <> m) by (intros ->; rewrite (isU_used _ _ _ H) in Hm; discriminate).
  pose proof (Mo q H0) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
  destruct (MTrel_used_fwd _ _ R) as (b & E & G & _). exists b. split; [apply usedX_nil_MT; exact E | exact G]. }
split.
{ intros q a' i H Hi F. left. assert (q <> m) by (intros ->; rewrite (isU_used _ _ _ H) in Um1; discriminate).
  pose proof (Mo q H0) as R. rewrite (proj1 (usedX_MT _ _ _ _ H)) in R.
  destruct (MTrel_used_back _ _ R) as (a & E & G & S). exists a. split; [apply usedX_nil_MT; exact E | eapply FG_slots; eauto]. }
split; [intros k rg H1 H2 H3; left; exact (M3 k rg H1 H2 H3)|].
split; [destruct Hh as [(E1 & E2) | (E1 & E2 & _)]; [rewrite E1, E2; lia | rewrite E1, E2; lia]|].
split.
{ intros q Hq. destruct (sptr_eq_dec q m) as [->|Hn]; [right; left; reflexivity|]. left.
  apply MTrel_raw_back. rewrite <- Hq. apply Mo. exact Hn. }
exists [m]. split; [cbn; lia|]. split.
- intros q Hq. destruct (sptr_eq_dec q m) as [->|Hn]; [right; left; reflexivity|]. left. eapply MTrel_NU; [apply Mo; exact Hn | exact Hq].
- destruct Hh as [(E1 & _) | (_ & _ & _ & HN)]; [left; lia|]. right. intros q Hq.
  destruct (HN q Hq) as [H|H]; [left; right; exact H | right; left; symmetry; exact H].
Qed.
Lemma REL_am_none X Lb s s1 : RM [] s s1 -> hand s1 = hand s -> REL X 0 Lb s s1.
Proof. intros H E. apply REL_R1_0. split; assumption. Qed.

(** A group frame written by enframe, then its child installed. *)
Lemma REL_enf_inst X Lb s2 s3 s4 g a idx sl m b :
  R1 [g] s2 s3 -> MT s2 g = Some (MUsed a) -> MT s3 g = Some (MUsed (upd_slot a idx sl)) ->
  0 <= idx -> (Z.to_nat idx < length (am_slots a))%nat ->
  R1 [m] s3 s4 -> isU s3 m = false -> MT s4 m = Some (MUsed b) -> (forall i, ~ FG b i) ->
  am_maplen b = 0 -> am_mem b = slot_start a idx -> REL X 0 Lb s2 s4.
Proof.
intros ((M1 & M2 & M3) & Hh) Ha Ha' Hi0 Hlen ((N1 & N2 & N3) & Hh') Hm3 Hb HF Hbml Hbm.
assert (Mo : forall q, q <> g -> MTrel (MT s2 q) (MT s3 q)) by (intros q Hq; apply M1; intros [E|[]]; apply Hq; symmetry; exact E).
assert (No : forall q, q <> m -> MTrel (MT s3 q) (MT s4 q)) by (intros q Hq; apply N1; intros [E|[]]; apply Hq; symmetry; exact E).
assert (Hgm : g <> m) by (intros ->; unfold isU in Hm3; rewrite Ha' in Hm3; discriminate).
pose proof (upd_slot_fields a idx sl) as (Fm & Fl & Fsc & Fml & _).
assert (Gg : geomeq a (upd_slot a idx sl)) by (repeat split; assumption).
assert (Ug4 : exists a4, MT s4 g = Some (MUsed a4) /\ geomeq (upd_slot a idx sl) a4 /\ am_slots a4 = am_slots (upd_slot a idx sl)).
{ pose proof (No g Hgm) as R. rewrite Ha' in R. exact (MTrel_used_fwd _ _ R). }
destruct Ug4 as (a4 & Ha4 & Ga4 & Sa4).
split.
{ intros q c H. pose proof (proj1 (usedX_MT _ _ _ _ H)) as Hc. destruct (sptr_eq_dec q g) as [->|Hq].
  - rewrite Hc in Ha. injection Ha as <-. exists a4. split; [apply usedX_nil_MT; exact Ha4 | exact (geomeq_trans _ _ _ Gg Ga4)].
  - pose proof (Mo q Hq) as R. rewrite Hc in R. destruct (MTrel_used_fwd _ _ R) as (c3 & E3 & G3 & _).
    assert (q <> m) by (intros ->; unfold isU in Hm3; rewrite E3 in Hm3; discriminate).
    pose proof (No q H0) as R'. rewrite E3 in R'. destruct (MTrel_used_fwd _ _ R') as (c4 & E4 & G4 & _).
    exists c4. split; [apply usedX_nil_MT; exact E4 | exact (geomeq_trans _ _ _ G3 G4)]. }
split.
{ intros q a' i H Hi F. pose proof (proj1 (usedX_MT _ _ _ _ H)) as Hq4. destruct (sptr_eq_dec q m) as [->|Hqm].
  - rewrite Hq4 in Hb. injection Hb as ->. exfalso. exact (HF i F).
  - pose proof (No q Hqm) as R. rewrite Hq4 in R. destruct (MTrel_used_back _ _ R) as (a3 & E3 & G3 & S3).
    destruct (sptr_eq_dec q g) as [->|Hqg].
    + rewrite Ha' in E3. injection E3 as <-. rewrite Hq4 in Ha4. injection Ha4 as <-.
      destruct F as (fr & Efr & Ek). unfold nth_slot in Efr. rewrite Sa4 in Efr. fold (nth_slot (upd_slot a idx sl) i) in Efr.
      rewrite nth_slot_upd_slot in Efr by (try lia; exact Hlen).
      destruct (i =? idx) eqn:Ei.
      * apply Z.eqb_eq in Ei. subst i. right. exists m, b. split; [apply usedX_nil_MT; exact Hb|]. split; [exact Hbml|].
        rewrite Hbm. rewrite (slot_start_geom a a'); [reflexivity | eapply geomeq_trans; [exact Gg | assumption]].
      * left. exists a. split; [apply usedX_nil_MT; exact Ha | exists fr; auto].
    + left. pose proof (Mo q Hqg) as R2. rewrite E3 in R2. destruct (MTrel_used_back _ _ R2) as (a2 & E2 & G2 & S2).
      exists a2. split; [apply usedX_nil_MT; exact E2 | eapply FG_slots; [exact S2 | eapply FG_slots; eauto]]. }
split; [intros k rg H1 H2 H3; destruct (N3 k rg H1 H2 H3) as (rg3 & E3 & L3 & K3 & Le3);
  destruct (M3 k rg3 E3 L3 K3) as (rg2 & E2 & L2 & K2 & Le2); left; exists rg2; repeat split; auto; lia|].
split; [rewrite Hh', Hh; lia|].
split.
{ intros q Hq. left. destruct (sptr_eq_dec q m) as [->|Hn]; [rewrite Hb in Hq; discriminate|].
  pose proof (MTrel_raw_back _ (eq_ind _ (fun y => MTrel (MT s3 q) y) (No q Hn) _ Hq)) as Hq3.
  destruct (sptr_eq_dec q g) as [->|Hn']; [rewrite Ha' in Hq3; discriminate|].
  apply MTrel_raw_back. rewrite <- Hq3. apply Mo. exact Hn'. }
exists []. split; [cbn; lia|]. split; [|left; lia].
intros q Hq. left. destruct (sptr_eq_dec q m) as [->|Hn].
- destruct Hq as [_ U]. unfold isU in U. rewrite Hb in U. discriminate.
- pose proof (MTrel_NU _ _ _ (No q Hn) Hq) as Hq3. destruct (sptr_eq_dec q g) as [->|Hn'].
  + destruct Hq3 as [_ U]. unfold isU in U. rewrite Ha' in U. discriminate.
  + eapply MTrel_NU; [apply Mo; exact Hn' | exact Hq3].
Qed.

(** A new live RkMap region (at index length (st_regions s)) that is owned at the end, or dead. *)
Lemma REL_newmap' X c Lb s s1 s' len : st_regions s1 = st_regions s ++ [mkRegion RkMap len [] true] ->
  st_metas s1 = st_metas s -> hand s1 = hand s -> len <= Lb -> REL X c Lb s1 s' ->
  (forall rg', region_of s' (length (st_regions s)) = Some rg' -> rg_live rg' = true -> rg_kind rg' = RkMap ->
     exists g a, usedX [] s' g a /\ 0 < am_maplen a /\ prid (am_mem a) = length (st_regions s)) ->
  REL X c Lb s s'.
Proof.
intros Er Em Eh HL HR Hown. pose proof HR as (_ & _ & A3 & _). eapply REL_newmap; [exact Er | exact Em | exact Eh | exact HR |].
intros rg' E' L' K'. split; [exact (Hown rg' E' L' K')|].
destruct (A3 _ rg' E' L' K') as [(rg & E1 & _ & _ & N1) | (_ & N)]; [|exact N].
unfold region_of in E1. rewrite Er, nth_error_app2, Nat.sub_diag in E1 by lia. cbn in E1. injection E1 as <-. cbn in N1. lia.
Qed.

(** free_meta: the meta ends free. *)
Lemma R_free_meta' m s : leaves (fun r => R1 [m] s (snd r) /\ exists pr nx, MT (snd r) m = Some (MFree pr nx)) (free_meta m s).
Proof.
unfold free_meta. unfold bind at 1, setslot, modify. cbn [ibind].
set (s1 := set_metas (mupdate (st_metas s) m (MFree None None)) s).
assert (H1 : R1 [m] s s1) by apply R1_upd.
assert (E1 : MT s1 m = Some (MFree None None)) by (unfold MT, s1; cbn [st_metas set_metas]; rewrite mlookup_mupdate, sptr_eqb_refl; reflexivity).
eapply leaves_mono; [|apply (presR_queue HFreeMeta m s1)]. intros [u s2] H2. cbn [snd] in *. split.
- exact (R1_trans0 _ _ _ _ H1 H2).
- destruct H2 as ((M1 & _) & _). pose proof (M1 m (fun H => H)) as R. rewrite E1 in R. cbn in R. exact R.
Qed.
End a.
