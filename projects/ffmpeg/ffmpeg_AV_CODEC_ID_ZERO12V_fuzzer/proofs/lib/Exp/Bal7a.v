(* Loop-stable allocator budget, part 1: the invariant KB and the head bound.
   KB hmax Lm s := II s /\ hand s <= hmax /\ HK s /\ NR s /\ GF s /\ MO s /\ RL Lm s, where
   - HK: every handed-out meta is a key (hand <= number of keys; keys_ok gives the other direction);
   - NR: no meta slot is in the transient MRaw state;
   - GF: every group frame has its nested child group (a used group with maplen 0 at the slot start);
   - MO: every live RkMap region is the region of a mapped group (one-to-one with maps_unique);
   - RL: every live RkMap region is at most Lm bytes.
   Counting (needs WF, EMP, GF, MO, RL): mapped groups <= |user_blocks| + 48 (each mapped group's region holds a
   user block or an empty group, and EMP allows at most 48 empty groups); used groups <= 64 (|user_blocks| + 48)
   (each used group is reached from such a witness by at most 63 parent steps).  struct_res bounds every resource
   of res_ok by these counts; head_bound_KB is its instance at a loop head. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition FG (a : ameta) (i : Z) : Prop := exists fr, ss_fr (nth_slot a i) = Some fr /\ fr_kind fr = FGroup.
Definition HasChild (s : astate) (a : ameta) (i : Z) : Prop :=
  exists c ac, usedX [] s c ac /\ am_maplen ac = 0 /\ am_mem ac = slot_start a i.
Definition GF (s : astate) : Prop :=
  forall g a i, usedX [] s g a -> 0 <= i <= am_last a -> FG a i -> HasChild s a i.
Definition MO (s : astate) : Prop :=
  forall k rg, region_of s k = Some rg -> rg_live rg = true -> rg_kind rg = RkMap ->
  exists g a, usedX [] s g a /\ 0 < am_maplen a /\ prid (am_mem a) = k.
Definition RL (Lm : Z) (s : astate) : Prop :=
  forall k rg, region_of s k = Some rg -> rg_live rg = true -> rg_kind rg = RkMap -> rg_len rg <= Lm.
Definition NR (s : astate) : Prop := forall q, MT s q <> Some MRaw.
Definition HK (s : astate) : Prop := hand s <= Z.of_nat (length (keys s)).
Definition KB (hmax Lm : Z) (s : astate) : Prop :=
  II s /\ hand s <= hmax /\ HK s /\ NR s /\ GF s /\ MO s /\ RL Lm s.

(** * Lists of keys *)
Definition isU (s : astate) (q : sptr) : bool := match MT s q with Some (MUsed _) => true | _ => false end.
Definition xr (s : astate) (q : sptr) : nat := match MT s q with Some (MUsed a) => prid (am_mem a) | _ => O end.
Definition cls (s : astate) (q : sptr) : Z := match MT s q with Some (MUsed a) => am_sc a | _ => 0 end.
Definition gemptyb (a : ameta) : bool :=
  (0 <=? am_last a) && forallb (fun i => Z.testbit (Z.lor (am_avail a) (am_freed a)) i) (zseq 0 (am_last a + 1)).
Definition isE (s : astate) (q : sptr) : bool := match MT s q with Some (MUsed a) => gemptyb a | _ => false end.
Definition isM (s : astate) (q : sptr) : bool := match MT s q with Some (MUsed a) => 0 <? am_maplen a | _ => false end.
Definition empties (s : astate) : list sptr := List.filter (isE s) (keys s).
Definition mapped (s : astate) : list sptr := List.filter (isM s) (keys s).
Definition usedk (s : astate) : list sptr := List.filter (isU s) (keys s).
Definition WK (s : astate) : list sptr := map (fun e => fst (snd e)) (ublist s) ++ empties s.
Definition par (s : astate) (c : sptr) : sptr :=
  match MT s c with
  | Some (MUsed ac) => match find_frame_in (st_metas s) (am_mem ac) with Some (g, _) => g | None => c end
  | _ => c
  end.
Definition NU (s : astate) (q : sptr) : Prop := In q (keys s) /\ isU s q = false.

Lemma in_zseq0 i n : In i (zseq 0 n) <-> 0 <= i < n.
Proof.
unfold zseq. rewrite List.in_map_iff. split.
- intros (k & <- & Hk). apply in_seq in Hk. lia.
- intros H. exists (Z.to_nat i). split; [lia|]. apply in_seq. lia.
Qed.
Lemma gemptyb_spec a : gemptyb a = true <-> gempty a.
Proof.
unfold gemptyb, gempty. rewrite andb_true_iff, Z.leb_le, forallb_forall. split.
- intros [H0 H]. split; [exact H0|]. intros i Hi. apply H. apply in_zseq0. lia.
- intros [H0 H]. split; [exact H0|]. intros i Hi. apply in_zseq0 in Hi. apply H. lia.
Qed.
Lemma usedX_nil_MT s g a : usedX [] s g a <-> MT s g = Some (MUsed a).
Proof. split; [intros H; exact (proj1 (usedX_MT _ _ _ _ H)) | intros H; apply usedX_intro; [reflexivity | exact H]]. Qed.
Lemma NoDup_map_on {A B} (f : A -> B) (l : list A) :
  List.NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) -> List.NoDup (map f l).
Proof.
induction l as [|x t IH]; intros ND H; cbn; [constructor|].
inversion ND as [|x' t' Hx Ht]; subst. constructor.
- intros Hin. apply List.in_map_iff in Hin as (y & Ey & Hy). apply Hx.
  rewrite (H x y (or_introl eq_refl) (or_intror Hy) (eq_sym Ey)). exact Hy.
- apply IH; [exact Ht|]. intros a b Ha Hb. apply H; right; assumption.
Qed.

(** * At most 48 empty groups *)
Lemma empty_class s g a : WF s -> usedX [] s g a -> gempty a -> 0 <= am_sc a < 48.
Proof.
intros HW Hu [H0 HE]. pose proof (inv_groups HW g a Hu) as (_ & _ & _ & Gcl & _).
destruct Gcl as [(C63 & Cl & _ & Cav & Cfr & _) | (Csc & _)]; [|exact Csc].
exfalso. specialize (HE 0 ltac:(lia)). rewrite Cav, Cfr in HE. cbn in HE. discriminate.
Qed.
Lemma empties_le s : WF s -> EMP s -> (length (empties s) <= 48)%nat.
Proof.
intros HW HE. rewrite <- (length_map (cls s)).
replace 48%nat with (length (zseq 0 48)) by (unfold zseq; rewrite length_map, length_seq; reflexivity).
apply NoDup_incl_length.
- apply NoDup_map_on; [apply NoDup_filter, (proj1 (inv_keys HW))|].
  intros x y Hx Hy E. apply List.filter_In in Hx as [_ Mx], Hy as [_ My]. unfold isE in Mx, My. unfold cls in E.
  destruct (MT s x) as [[| |ax]|] eqn:Ex; try discriminate. destruct (MT s y) as [[| |ay]|] eqn:Ey; try discriminate.
  apply gemptyb_spec in Mx, My. eapply HE; [| | exact E | exact Mx | exact My];
  unfold lookup_used; unfold MT in Ex, Ey; [rewrite Ex | rewrite Ey]; reflexivity.
- intros c Hc. apply List.in_map_iff in Hc as (x & <- & Hx). apply List.filter_In in Hx as [_ Mx]. unfold isE in Mx. unfold cls.
  destruct (MT s x) as [[| |ax]|] eqn:Ex; try discriminate. apply gemptyb_spec in Mx.
  apply in_zseq0. exact (empty_class s x ax HW (proj2 (usedX_nil_MT _ _ _) Ex) Mx).
Qed.

(** * Descent: every used group is reached from a user block's group or an empty group *)
Lemma nonempty_slot a : masks_ok a -> ~ gempty a -> exists i, 0 <= i <= am_last a /\ allocated a i = true.
Proof.
intros (Hl & _) HN.
destruct (existsb (fun i => negb (Z.testbit (Z.lor (am_avail a) (am_freed a)) i)) (zseq 0 (am_last a + 1))) eqn:E.
- apply existsb_exists in E as (i & Hi & Hb). apply in_zseq0 in Hi. exists i. split; [lia|]. unfold allocated. exact Hb.
- exfalso. apply HN. split; [lia|]. intros i Hi.
  destruct (Z.testbit (Z.lor (am_avail a) (am_freed a)) i) eqn:T; [reflexivity|].
  assert (E' : existsb (fun i => negb (Z.testbit (Z.lor (am_avail a) (am_freed a)) i)) (zseq 0 (am_last a + 1)) = true).
  { apply existsb_exists. exists i. split; [apply in_zseq0; lia | rewrite T; reflexivity]. }
  congruence.
Qed.
Lemma descent_step s g a : WF s -> GF s -> usedX [] s g a ->
  In g (WK s) \/ exists c ac, usedX [] s c ac /\ 0 <= am_sc ac < am_sc a /\ par s c = g /\ prid (am_mem ac) = prid (am_mem a).
Proof.
intros HW HG Hu. pose proof (usedX_MT _ _ _ _ Hu) as [Mg _]. pose proof (MT_Some_In_keys _ _ _ Mg) as Kg.
pose proof (inv_groups HW g a Hu) as (Gm & Gml & Gsl & Gcl & Gmp & Gns).
destruct (gemptyb a) eqn:Ee.
{ left. apply in_or_app. right. apply List.filter_In. split; [exact Kg | unfold isE; rewrite Mg; exact Ee]. }
assert (HN : ~ gempty a) by (intros HE; apply gemptyb_spec in HE; congruence).
destruct (nonempty_slot a Gm HN) as (i & Hi & Hal).
pose proof (Gsl i Hi) as (_ & _ & S3).
destruct (ss_fr (nth_slot a i)) as [fr|] eqn:Efr; [| destruct S3 as [S3|S3]; congruence].
destruct (fr_kind fr) eqn:Ek.
- left. apply in_or_app. left. apply List.in_map_iff.
  exists ((padd (slot_start a i) (UNIT * fr_off fr), fr_n fr), (g, i)). split; [reflexivity|].
  unfold ublist. apply List.in_flat_map. exists g. split; [exact Kg|]. unfold ucontrib. rewrite Mg. unfold blocks_of.
  apply List.in_flat_map. exists i. split; [apply in_zseq0; lia|]. unfold slot_block. rewrite Efr, Ek. left. reflexivity.
- right. destruct (HG g a i Hu Hi (ex_intro _ fr (conj Efr Ek))) as (c & ac & Uc & Mlc & Mc).
  pose proof (inv_groups HW c ac Uc) as (_ & _ & _ & Ccl & _ & Cns).
  destruct (Cns Mlc) as (C63 & g' & a' & i' & fr' & U' & Hi' & Hfr' & Hk' & Hm' & Hsc' & _).
  destruct (slot_starts_distinct [] None U0 s HW g a i g' a' i' Hu U' Hi Hi' (eq_trans (eq_sym Mc) Hm')) as [E1 E2].
  subst g' i'. pose proof (usedX_fun _ _ _ _ _ Hu U') as E3. subst a'.
  exists c, ac. split; [exact Uc|]. split.
  { destruct Ccl as [(C & _) | (C & _)]; [contradiction | lia]. }
  split; [|rewrite Mc, prid_slot_start; reflexivity].
  unfold par. rewrite (proj1 (usedX_MT _ _ _ _ Uc)), Mc.
  destruct (fgroup_frame [] None U0 s HW g a i fr Hu Hi Efr Ek) as [_ Hoff].
  assert (E : frame_ptr a i fr = slot_start a i) by (unfold frame_ptr; rewrite Hoff, Z.mul_0_r; apply padd_0).
  rewrite <- E, (find_frame_in_spec [] None U0 s HW g a i fr Hu Hi Efr). reflexivity.
Qed.
Lemma descent s : WF s -> GF s -> forall n g a, usedX [] s g a -> (Z.to_nat (am_sc a) <= n)%nat ->
  exists x m, In x (WK s) /\ (m <= Z.to_nat (am_sc a))%nat /\ Nat.iter m (par s) x = g /\ xr s x = prid (am_mem a).
Proof.
intros HW HG n. induction n as [|n IH]; intros g a Hu Hn;
(assert (Hxr : xr s g = prid (am_mem a)) by (unfold xr; rewrite (proj1 (usedX_MT _ _ _ _ Hu)); reflexivity));
(destruct (descent_step s g a HW HG Hu) as [Hw | (c & ac & Uc & Hsc & Hp & Hpr)];
 [exists g, O; split; [exact Hw|]; split; [lia|]; split; [reflexivity | exact Hxr]|]).
- lia.
- destruct (IH c ac Uc ltac:(lia)) as (x & m & Hx & Hm & Hit & Hxr'). exists x, (S m).
  split; [exact Hx|]. split; [lia|]. split; [change (par s (Nat.iter m (par s) x) = g); rewrite Hit; exact Hp | congruence].
Qed.
Lemma used_sc s g a : WF s -> usedX [] s g a -> 0 <= am_sc a <= 63.
Proof. intros HW Hu. pose proof (inv_groups HW g a Hu) as (_ & _ & _ & Gcl & _). destruct Gcl as [(C & _)|(C & _)]; lia. Qed.

(** * Counts *)
Lemma flat_iter_len {A} (f : A -> A) (k : nat) (W : list A) :
  length (flat_map (fun x => map (fun m => Nat.iter m f x) (seq 0 k)) W) = (k * length W)%nat.
Proof. induction W as [|x t IH]; cbn [flat_map length]; [lia|]. rewrite length_app, length_map, length_seq, IH. lia. Qed.
Lemma WK_len s : WF s -> length (WK s) = (length (user_blocks s) + length (empties s))%nat.
Proof. intros HW. unfold WK. rewrite length_app, length_map, (user_blocks_ublist s (proj1 (inv_keys HW))), length_map. reflexivity. Qed.
Lemma used_count s : WF s -> GF s -> (length (usedk s) <= 64 * length (WK s))%nat.
Proof.
intros HW HG. rewrite <- (flat_iter_len (par s) 64 (WK s)). apply NoDup_incl_length.
- apply NoDup_filter. exact (proj1 (inv_keys HW)).
- intros g Hg. apply List.filter_In in Hg as [Kg Ug]. unfold isU in Ug. destruct (MT s g) as [[| |a]|] eqn:Mg; try discriminate.
  assert (Hu : usedX [] s g a) by (apply usedX_nil_MT; exact Mg). pose proof (used_sc s g a HW Hu) as Hsc.
  destruct (descent s HW HG 63 g a Hu ltac:(lia)) as (x & m & Hx & Hm & Hit & _).
  apply List.in_flat_map. exists x. split; [exact Hx|]. apply List.in_map_iff. exists m. split; [exact Hit|]. apply in_seq. lia.
Qed.
Lemma mapped_count s : WF s -> GF s -> (length (mapped s) <= length (WK s))%nat.
Proof.
intros HW HG. rewrite <- (length_map (xr s) (mapped s)), <- (length_map (xr s) (WK s)).
apply NoDup_incl_length.
- apply NoDup_map_on; [apply NoDup_filter, (proj1 (inv_keys HW))|].
  intros x y Hx Hy E. apply List.filter_In in Hx as [_ Mx], Hy as [_ My]. unfold isM in Mx, My. unfold xr in E.
  destruct (MT s x) as [[| |ax]|] eqn:Ex; try discriminate. destruct (MT s y) as [[| |ay]|] eqn:Ey; try discriminate.
  apply Z.ltb_lt in Mx, My.
  exact (inv_maps HW x ax y ay (proj2 (usedX_nil_MT _ _ _) Ex) (proj2 (usedX_nil_MT _ _ _) Ey) Mx My E).
- intros r Hr. apply List.in_map_iff in Hr as (g & <- & Hg). apply List.filter_In in Hg as [_ Mg]. unfold isM in Mg.
  destruct (MT s g) as [[| |a]|] eqn:Eg; try discriminate.
  assert (Hu : usedX [] s g a) by (apply usedX_nil_MT; exact Eg). pose proof (used_sc s g a HW Hu) as Hsc.
  destruct (descent s HW HG 63 g a Hu ltac:(lia)) as (x & m & Hx & _ & _ & Hxr).
  apply List.in_map_iff. exists x. split; [rewrite Hxr; unfold xr; rewrite Eg; reflexivity | exact Hx].
Qed.

(** * map_count and map_bytes *)
Definition lmi (s : astate) : list nat :=
  List.filter (fun k => match region_of s k with Some rg => rg_live rg && is_map rg | None => false end)
    (seq 0 (length (st_regions s))).
Lemma filter_map_S (p : nat -> bool) l : List.filter p (map S l) = map S (List.filter (fun k => p (S k)) l).
Proof. induction l as [|x t IH]; cbn; [reflexivity|]. destruct (p (S x)); cbn; rewrite IH; reflexivity. Qed.
Lemma rsum_mapc_count (l : list region) :
  rsum f_mapc l = Z.of_nat (length (List.filter (fun k => match nth_error l k with Some rg => rg_live rg && is_map rg | None => false end) (seq 0 (length l)))).
Proof.
induction l as [|r l IH]; [reflexivity|].
rewrite rsum_cons, IH. cbn [length seq]. rewrite <- seq_shift. cbn [List.filter nth_error]. rewrite filter_map_S. cbn [nth_error].
unfold f_mapc. destruct (rg_live r && is_map r); cbn [length]; rewrite ?length_map; lia.
Qed.
Lemma map_count_lmi s : map_count s = Z.of_nat (length (lmi s)).
Proof. unfold map_count, lmi, region_of. apply rsum_mapc_count. Qed.
Lemma map_count_le s : WF s -> MO s -> map_count s <= Z.of_nat (length (mapped s)).
Proof.
intros HW HM. rewrite map_count_lmi. apply Nat2Z.inj_le. rewrite <- (length_map (xr s) (mapped s)).
apply NoDup_incl_length.
- apply NoDup_filter, seq_NoDup.
- intros k Hk. apply List.filter_In in Hk as [_ Hk]. destruct (region_of s k) as [rg|] eqn:Er; [|discriminate].
  apply andb_true_iff in Hk as [Hl Hm].
  assert (Hk : rg_kind rg = RkMap) by (unfold is_map in Hm; destruct (rg_kind rg); congruence).
  destruct (HM k rg Er Hl Hk) as (g & a & Hu & Hml & Hp). pose proof (usedX_MT _ _ _ _ Hu) as [Mg _].
  apply List.in_map_iff. exists g. split; [unfold xr; rewrite Mg; exact Hp|].
  apply List.filter_In. split; [exact (MT_Some_In_keys _ _ _ Mg) | unfold isM; rewrite Mg; apply Z.ltb_lt; exact Hml].
Qed.
Lemma rsum_scale c l : rsum (fun rg => c * f_mapc rg) l = c * rsum f_mapc l.
Proof. induction l as [|r l IH]; [rewrite !rsum_nil; lia|]. rewrite !rsum_cons, IH. lia. Qed.
Lemma map_bytes_le Lm s : RL Lm s -> map_bytes s <= Lm * map_count s.
Proof.
intros HR. unfold map_bytes, map_count. rewrite <- rsum_scale. apply rsum_le. intros rg Hin.
unfold f_mapb, f_mapc. destruct (rg_live rg) eqn:El; cbn [andb]; [|lia]. destruct (is_map rg) eqn:Em; [|lia].
apply In_nth_error in Hin as [k Hk]. assert (Hkd : rg_kind rg = RkMap) by (unfold is_map in Em; destruct (rg_kind rg); congruence).
pose proof (HR k rg Hk El Hkd). lia.
Qed.

(** * brk_bytes through II *)
Lemma pow_m1_mono a b : 0 <= a <= b -> 2 ^ a - 1 - a <= 2 ^ b - 1 - b.
Proof.
intros [Ha Hab]. pose proof (pow2_ge_succ (b - a) ltac:(lia)) as P.
assert (E : 2 ^ b = 2 ^ a * 2 ^ (b - a)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
assert (1 <= 2 ^ a) by (apply Z.pow_pos_nonneg in Ha; [lia | lia] || (pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) Ha); lia)).
nia.
Qed.
Lemma rsum_ge_In f l x : In x l -> (forall y, In y l -> 0 <= f y) -> f x <= rsum f l.
Proof.
induction l as [|y l IH]; intros Hin Hnn; [destruct Hin|]. rewrite rsum_cons. destruct Hin as [<-|Hin].
- pose proof (rsum_nonneg f l (fun z Hz => Hnn z (or_intror Hz))). lia.
- pose proof (Hnn y (or_introl eq_refl)). pose proof (IH Hin (fun z Hz => Hnn z (or_intror Hz))). lia.
Qed.
Lemma acnt_bound s : WF s -> II s -> acnt s < 2 ^ (shift s + 1).
Proof.
intros HW HII. pose proof HII as (NN & Hsh & Hac & Hamc & Hrt & _).
assert (P2 : 2 ^ (shift s + 1) = 2 * 2 ^ shift s) by (rewrite Z.pow_add_r by lia; lia).
pose proof (Z.pow_pos_nonneg 2 (shift s) ltac:(lia) Hsh) as Pp.
destruct (Z.eq_dec (acnt s) 0) as [E|NE]; [lia|].
destruct (inv_areas HW) as (_ & _ & _ & _ & _ & _ & _ & Hav & _).
destruct (Hav ltac:(unfold acnt in Hac, NE; lia)) as (r & o & rg & _ & Hr & Hk & _ & _ & Ho & Hlen & _).
assert (Hin : In rg (st_regions s)) by (apply nth_error_In with r; exact Hr).
pose proof (rsum_ge_In f_resvb (st_regions s) rg Hin) as G.
assert (Gnn : forall y, In y (st_regions s) -> 0 <= f_resvb y).
{ intros y Hy. unfold f_resvb. destruct (is_resv y); [exact (NN y Hy) | lia]. }
specialize (G Gnn). unfold f_resvb, is_resv in G. rewrite Hk in G. rewrite <- resv_total_rsum, Hrt in G.
unfold acnt, shift in *. unfold PGSZ in *. lia.
Qed.
Definition brkb (hmax sb : Z) : Z := 2 * PGSZ * ((hmax + 101) / 101 + 2 ^ (sb + 1)).
Lemma brk_bound s hmax sb : WF s -> II s -> hand s <= hmax -> 0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) ->
  brk_bytes s <= brkb hmax sb.
Proof.
intros HW HII Hh Hsb Hsbh. pose proof HII as (NN & Hsh & Hac & Hamc & Hrt & Hrc & Hna & Hbrk & Hhd).
assert (Hs : shift s <= sb).
{ destruct (Z_le_gt_dec (shift s) sb) as [L|G]; [exact L|]. exfalso.
  pose proof (pow_m1_mono (sb + 1) (shift s) ltac:(lia)) as Hm1. unfold METAS_PER_AREA in Hhd. lia. }
pose proof (acnt_bound s HW HII) as Ha.
pose proof (Z.pow_le_mono_r 2 (shift s + 1) (sb + 1) ltac:(lia) ltac:(lia)) as Pm.
assert (Hn : nareas s <= (hmax + 101) / 101).
{ apply Z.div_le_lower_bound; [lia|]. unfold hand, METAS_PER_AREA in Hh. unfold METAS_PER_AREA in Hamc. lia. }
unfold brkb. unfold PGSZ in *. lia.
Qed.

(** * The bound *)
Definition bnd (M : nat) (hmax Lm sb : Z) : rbound :=
  RB (Lm * Z.of_nat (M + 48)) (Z.of_nat (M + 48)) hmax (brkb hmax sb).
Theorem struct_res hmax Lm sb M s : 0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) -> 0 <= Lm ->
  WF s -> EMP s -> KB hmax Lm s -> (length (user_blocks s) <= M)%nat -> res_ok s (bnd M hmax Lm sb).
Proof.
intros Hsb Hsbh HL HW HE (HII & Hh & HHK & HNR & HG & HM & HR) Hub.
pose proof (map_count_le s HW HM) as C1. pose proof (mapped_count s HW HG) as C2. rewrite (WK_len s HW) in C2.
pose proof (empties_le s HW HE) as C3.
assert (Hc : map_count s <= Z.of_nat (M + 48)) by lia.
pose proof (map_bytes_le Lm s HR) as B1.
unfold res_ok, bnd. cbn [rb_bytes rb_cnt rb_hand rb_brk]. split; [exact HII|]. split; [nia|]. split; [exact Hc|].
split; [exact Hh|]. apply brk_bound; assumption.
Qed.
Theorem head_bound_KB hmax Lm sb (H : list (sptr * Z)) :
  0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) -> 0 <= Lm ->
  forall A, WF A -> EMP A -> KB hmax Lm A -> user_blocks A = H -> res_ok A (bnd (length H) hmax Lm sb).
Proof. intros Hsb Hsbh HL A HW HE HK HU. apply struct_res; try assumption. rewrite HU. lia. Qed.

(** * hand against used groups *)
Lemma filter_split {A} (f : A -> bool) l : length l = (length (List.filter f l) + length (List.filter (fun x => negb (f x)) l))%nat.
Proof. induction l as [|x t IH]; [reflexivity|]. cbn. destruct (f x); cbn; lia. Qed.
Lemma hand_used_bound s L : HK s -> List.NoDup (keys s) -> (forall q, NU s q -> In q L) ->
  hand s <= Z.of_nat (length (usedk s) + length L).
Proof.
intros HH ND HL. unfold HK in HH. rewrite (filter_split (isU s)) in HH. fold (usedk s) in HH.
assert (length (List.filter (fun x => negb (isU s x)) (keys s)) <= length L)%nat.
{ apply NoDup_incl_length; [apply NoDup_filter, ND|]. intros q Hq. apply List.filter_In in Hq as [Kq Uq].
  apply HL. split; [exact Kq | destruct (isU s q); [discriminate | reflexivity]]. }
lia.
Qed.
Theorem used_bound s M : WF s -> EMP s -> GF s -> (length (user_blocks s) <= M)%nat ->
  (length (usedk s) <= 64 * (M + 48))%nat.
Proof.
intros HW HE HG Hub. pose proof (used_count s HW HG) as C. rewrite (WK_len s HW) in C.
pose proof (empties_le s HW HE). lia.
Qed.
End a.
Print Assumptions head_bound_KB.
Print Assumptions used_bound.
