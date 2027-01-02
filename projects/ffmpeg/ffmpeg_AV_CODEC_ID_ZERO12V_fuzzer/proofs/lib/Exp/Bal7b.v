(* Loop-stable allocator budget, part 2: free preserves KB (Bal7a).
   free is followed syntactically (leaves) with a relation Rf: keys, areas and the avail count are unchanged, no
   new MRaw slot, every used group of the result was used before with the same geometry and a subset of its frames,
   live regions were live before, and every group that disappears either had its parent frame removed (nested
   group) or has its region dead at the end (mapped group).  GF/MO/RL/NR/HK of the result then follow from those of
   the start state and Inv at the start; II and the hand bound come from ResA.free_cpath_keep. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA Bal2 Bal7a.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

(** * Relations *)
Definition geq (a a' : ameta) : Prop :=
  am_mem a' = am_mem a /\ am_maplen a' = am_maplen a /\ am_sc a' = am_sc a /\ am_last a' = am_last a /\
  length (am_slots a') = length (am_slots a).
Definition frsub (a a' : ameta) : Prop := forall j fr, ss_fr (nth_slot a' j) = Some fr -> ss_fr (nth_slot a j) = Some fr.
Definition bwd (s s' : astate) : Prop :=
  forall q a', MT s' q = Some (MUsed a') -> exists a, MT s q = Some (MUsed a) /\ geq a a' /\ frsub a a'.
Definition SmB (s s' : astate) : Prop :=
  keys s' = keys s /\ st_areas s' = st_areas s /\ st_avail_meta_count s' = st_avail_meta_count s /\
  (forall q, MT s' q = Some MRaw -> MT s q = Some MRaw) /\ bwd s s'.
Definition nofree (s s' : astate) : Prop := forall q a, MT s q = Some (MUsed a) -> exists a', MT s' q = Some (MUsed a').
Definition Sm (s s' : astate) : Prop := SmB s s' /\ st_regions s' = st_regions s /\ nofree s s'.
Definition gone (s : astate) (q : sptr) (i : Z) : Prop := forall a, MT s q = Some (MUsed a) -> ss_fr (nth_slot a i) = None.
Definition dead (s : astate) (k : nat) : Prop := forall rg, region_of s k = Some rg -> rg_live rg = false.
Definition lreg (s s' : astate) : Prop := forall k rg, region_of s' k = Some rg -> rg_live rg = true -> region_of s k = Some rg.
Definition fcond (P : nat -> Prop) (s s' : astate) (ac : ameta) : Prop :=
  (am_maplen ac = 0 /\ exists q a i fr, MT s q = Some (MUsed a) /\ ss_fr (nth_slot a i) = Some fr /\ 0 <= i /\
     (Z.to_nat i < length (am_slots a))%nat /\ frame_ptr a i fr = am_mem ac /\ gone s' q i) \/
  (am_maplen ac <> 0 /\ (P (prid (am_mem ac)) \/ dead s' (prid (am_mem ac)))).
Definition freed (s s' : astate) (c : sptr) (ac : ameta) : Prop :=
  MT s c = Some (MUsed ac) /\ forall a', MT s' c <> Some (MUsed a').
Definition Rf (P : nat -> Prop) (s s' : astate) : Prop :=
  SmB s s' /\ lreg s s' /\ forall c ac, freed s s' c ac -> fcond P s s' ac.
Definition pend (mi : option (nat * Z)) (k : nat) : Prop := match mi with Some (k', _) => k = k' | None => False end.

Lemma geq_refl a : geq a a. Proof. repeat split; reflexivity. Qed.
Lemma geq_trans a b c : geq a b -> geq b c -> geq a c.
Proof. unfold geq. intros (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5). repeat split; congruence. Qed.
Lemma frsub_refl a : frsub a a. Proof. intros j fr H; exact H. Qed.
Lemma frsub_trans a b c : frsub a b -> frsub b c -> frsub a c. Proof. intros H1 H2 j fr H. apply H1, H2, H. Qed.
Lemma bwd_refl s : bwd s s. Proof. intros q a H. exists a. split; [exact H|]. split; [apply geq_refl | apply frsub_refl]. Qed.
Lemma bwd_trans s1 s2 s3 : bwd s1 s2 -> bwd s2 s3 -> bwd s1 s3.
Proof.
intros B12 B23 q a3 H3. destruct (B23 q a3 H3) as (a2 & H2 & G2 & F2). destruct (B12 q a2 H2) as (a1 & H1 & G1 & F1).
exists a1. split; [exact H1|]. split; [eapply geq_trans; eauto | eapply frsub_trans; eauto].
Qed.
Lemma SmB_refl s : SmB s s. Proof. repeat split; auto. apply bwd_refl. Qed.
Lemma SmB_trans s1 s2 s3 : SmB s1 s2 -> SmB s2 s3 -> SmB s1 s3.
Proof.
intros (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5). split; [congruence|]. split; [congruence|]. split; [congruence|].
split; [auto|]. eapply bwd_trans; eauto.
Qed.
Lemma Sm_refl s : Sm s s. Proof. split; [apply SmB_refl|]. split; [reflexivity|]. intros q a H; eauto. Qed.
Lemma Sm_trans s1 s2 s3 : Sm s1 s2 -> Sm s2 s3 -> Sm s1 s3.
Proof.
intros (A & RA & NA) (B & RB & NB). split; [eapply SmB_trans; eauto|]. split; [congruence|].
intros q a H. destruct (NA q a H) as (a' & H'). exact (NB q a' H').
Qed.
Lemma gone_bwd s s' q i : gone s q i -> bwd s s' -> gone s' q i.
Proof.
intros G B a' H'. destruct (B q a' H') as (a & H & _ & F).
destruct (ss_fr (nth_slot a' i)) as [fr|] eqn:E; [|reflexivity]. pose proof (G a H) as Ga. rewrite (F i fr E) in Ga. discriminate.
Qed.
Lemma dead_lreg s s' k : dead s k -> lreg s s' -> dead s' k.
Proof. intros D L rg Hr. destruct (rg_live rg) eqn:E; [|reflexivity]. rewrite <- E. exact (D rg (L k rg Hr E)). Qed.
Lemma lreg_refl s : lreg s s. Proof. intros k rg H _; exact H. Qed.
Lemma lreg_eq s s' : st_regions s' = st_regions s -> lreg s s'.
Proof. intros E k rg H _. unfold region_of in *. rewrite E in H. exact H. Qed.
Lemma lreg_trans s1 s2 s3 : lreg s1 s2 -> lreg s2 s3 -> lreg s1 s3.
Proof. intros A B k rg H L. apply A; [apply B; assumption | exact L]. Qed.
Lemma stride_geq a a' : geq a a' -> stride_of a' = stride_of a.
Proof. intros (E1&E2&E3&E4&_). unfold stride_of. rewrite E2, E3, E4. reflexivity. Qed.
Lemma slot_start_geq a a' i : geq a a' -> slot_start a' i = slot_start a i.
Proof. intros G. unfold slot_start. rewrite (stride_geq a a' G), (proj1 G). reflexivity. Qed.
Lemma frame_ptr_geq a a' i fr : geq a a' -> frame_ptr a' i fr = frame_ptr a i fr.
Proof. intros G. unfold frame_ptr. rewrite (slot_start_geq a a' i G). reflexivity. Qed.
Lemma fcond_fwd P s t t' ac : fcond P s t ac -> bwd t t' -> lreg t t' -> fcond P s t' ac.
Proof.
intros [(M0 & q & a & i & fr & H1 & H2 & H3 & H4 & H5 & G) | (M0 & H)] B L; [left | right].
- split; [exact M0|]. exists q, a, i, fr. repeat (split; [assumption|]). eapply gone_bwd; eauto.
- split; [exact M0|]. destruct H as [H|H]; [left; exact H | right; eapply dead_lreg; eauto].
Qed.
Lemma fcond_weak (P P' : nat -> Prop) s t ac : (forall k, P k -> P' k) -> fcond P s t ac -> fcond P' s t ac.
Proof. intros W [H|(M0 & [H|H])]; [left; exact H | right; split; [exact M0 | left; apply W, H] | right; split; [exact M0 | right; exact H]]. Qed.
Lemma Rf_weak (P P' : nat -> Prop) s s' : (forall k, P k -> P' k) -> Rf P s s' -> Rf P' s s'.
Proof. intros W (A & B & C). split; [exact A|]. split; [exact B|]. intros c ac H. eapply fcond_weak; [exact W | exact (C c ac H)]. Qed.
Lemma Sm_Rf P s s' : Sm s s' -> Rf P s s'.
Proof.
intros (A & R & N). split; [exact A|]. split; [apply lreg_eq; exact R|].
intros c ac (H1 & H2). exfalso. destruct (N c ac H1) as (a' & H'). exact (H2 a' H').
Qed.
Lemma Rf_trans (P P' : nat -> Prop) s1 s2 s3 : Rf P s1 s2 -> Rf P' s2 s3 -> Rf (fun k => P k \/ P' k) s1 s3.
Proof.
intros (A1 & L1 & F1) (A2 & L2 & F2). split; [eapply SmB_trans; eauto|]. split; [eapply lreg_trans; eauto|].
intros c ac1 (H1 & H3).
destruct (MT s2 c) as [[| |ac2]|] eqn:E2.
1,2,4: (assert (Fr : freed s1 s2 c ac1) by (split; [exact H1 | intros a' E; congruence]));
  eapply fcond_weak; [intros k Hk; left; exact Hk|]; eapply fcond_fwd; [exact (F1 c ac1 Fr) | exact (proj2 (proj2 (proj2 (proj2 A2)))) | exact L2].
destruct (proj2 (proj2 (proj2 (proj2 A1))) c ac2 E2) as (ac0 & H0 & G0 & _). rewrite H1 in H0. injection H0 as <-.
destruct (F2 c ac2 (conj E2 H3)) as [(M0 & q & a & i & fr & Q1 & Q2 & Q3 & Q4 & Q5 & Q6) | (M0 & H)].
- left. split; [destruct G0 as (_ & E & _); congruence|].
  destruct (proj2 (proj2 (proj2 (proj2 A1))) q a Q1) as (a0 & Q1' & Ga & Fa). exists q, a0, i, fr.
  split; [exact Q1'|]. split; [exact (Fa i fr Q2)|]. split; [exact Q3|]. split; [destruct Ga as (_&_&_&_&E); lia|].
  split; [rewrite <- (frame_ptr_geq a0 a i fr Ga), Q5; destruct G0 as (E & _); exact E | exact Q6].
- right. destruct G0 as (Em & Eml & _). rewrite Em, Eml in *. split; [exact M0|].
  destruct H as [H|H]; [left; right; exact H | right; exact H].
Qed.

(** * Single writes *)
Lemma Sm_upd s p x y : MT s p = Some x ->
  (y = MRaw -> x = MRaw) -> (forall a', y = MUsed a' -> exists a, x = MUsed a /\ geq a a' /\ frsub a a') ->
  (forall a, x = MUsed a -> exists a', y = MUsed a') -> Sm s (upd_meta p y s).
Proof.
intros E H1 H2 H3. split; [|split; [reflexivity|]].
- split; [apply keys_upd_In; exact (MT_Some_In_keys _ _ _ E)|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  + intros q Hq. rewrite MT_upd in Hq. destruct (sptr_eqb q p) eqn:Eq; [|exact Hq].
    apply sptr_eqb_eq in Eq. subst q. injection Hq as Hq. rewrite E, (H1 Hq). reflexivity.
  + intros q a' Hq. rewrite MT_upd in Hq. destruct (sptr_eqb q p) eqn:Eq.
    * apply sptr_eqb_eq in Eq. subst q. injection Hq as Hq. destruct (H2 a' Hq) as (a & -> & G & F). exists a. auto.
    * exists a'. split; [exact Hq|]. split; [apply geq_refl | apply frsub_refl].
- intros q a Hq. rewrite MT_upd. destruct (sptr_eqb q p) eqn:Eq.
  + apply sptr_eqb_eq in Eq. subst q. rewrite E in Hq. injection Hq as Hq. destruct (H3 a Hq) as (a' & ->). eauto.
  + eauto.
Qed.
Lemma Sm_setm s p a a' : MT s p = Some (MUsed a) -> geq a a' -> frsub a a' -> Sm s (upd_meta p (MUsed a') s).
Proof.
intros E G F. apply (Sm_upd s p (MUsed a)); [exact E | intros Hc; discriminate Hc | | eauto].
intros b Hb. injection Hb as <-. eauto.
Qed.
Lemma Sm_links s p x pr nx : MT s p = Some x -> Sm s (upd_meta p (with_links x pr nx) s).
Proof.
intros E. destruct x as [a b| |am]; cbn [with_links]; apply (Sm_upd s p _ _ E); try (intros Hc; discriminate Hc); try (intros ? Hc; discriminate Hc).
- intros b Hb. injection Hb as Hb. subst b. exists am. split; [reflexivity|]. split; [unfold geq; cbn; repeat split; reflexivity | intros j fr Hj; exact Hj].
- intros b Hb. exists (am_set_links pr nx am). reflexivity.
Qed.
Lemma frsub_upd_slot am i x : (forall fr, ss_fr x = Some fr -> ss_fr (nth_slot am i) = Some fr) -> frsub am (upd_slot am i x).
Proof.
intros H j fr. unfold nth_slot, upd_slot. cbn [am_slots am_set_slots]. rewrite nth_lupd.
destruct (Nat.eqb (Z.to_nat j) (Z.to_nat i) && Nat.ltb (Z.to_nat i) (length (am_slots am)))%bool eqn:E; [|auto].
apply andb_true_iff in E as [E _]. apply Nat.eqb_eq in E. rewrite E. apply H.
Qed.
Lemma geq_upd_slot am i x : geq am (upd_slot am i x).
Proof. unfold upd_slot, geq. cbn. rewrite length_lupd. repeat split; reflexivity. Qed.

(** * presS *)
Definition presS {A} (m : M A) : Prop := forall s, leaves (fun r => Sm s (snd r)) (m s).
Lemma presS_bind {A B} (m : M A) (k : A -> M B) : presS m -> (forall a, presS (k a)) -> presS (bind m k).
Proof.
intros Hm Hk s. eapply L_bind; [apply Hm|]. intros a s' H1. eapply leaves_mono; [|apply Hk].
intros [b s2] H2. cbn in *. eapply Sm_trans; eauto.
Qed.
Lemma Sm_same s s' : st_metas s' = st_metas s -> st_regions s' = st_regions s -> st_areas s' = st_areas s ->
  st_avail_meta_count s' = st_avail_meta_count s -> Sm s s'.
Proof.
intros E1 E2 E3 E4. assert (EM : forall q, MT s' q = MT s q) by (intros q; unfold MT; rewrite E1; reflexivity).
split; [|split; [exact E2|]].
- split; [unfold keys; rewrite E1; reflexivity|]. split; [exact E3|]. split; [exact E4|].
  split; [intros q H; rewrite <- EM; exact H|]. intros q a H. rewrite EM in H. exists a. split; [exact H|]. split; [apply geq_refl | apply frsub_refl].
- intros q a H. rewrite <- EM in H. eauto.
Qed.
Ltac same := cbn; try (apply Sm_same; reflexivity); try exact I.
Lemma P_ret {A} (a : A) : presS (ret a). Proof. intros s. apply Sm_refl. Qed.
Lemma P_massert b x : presS (massert b x). Proof. intros s. destruct b; [apply Sm_refl | exact I]. Qed.
Lemma P_mcheck b x : presS (mcheck b x). Proof. intros s. destruct b; [apply Sm_refl | exact I]. Qed.
Lemma P_ask q : presS (ask q). Proof. intros s. cbn. intros z _. apply Sm_refl. Qed.
Lemma P_get_head h : presS (get_head h). Proof. intros s. destruct h; apply Sm_refl. Qed.
Lemma P_set_head h v : presS (set_head h v). Proof. intros s. destruct h; same. Qed.
Lemma P_getm p : presS (getm p). Proof. intros s. unfold getm. cbn. destruct (mlookup (st_metas s) p) as [[| |]|]; cbn; auto using Sm_refl. Qed.
Lemma P_get_links p : presS (get_links p). Proof. intros s. unfold get_links. cbn. destruct (mlookup (st_metas s) p); cbn; auto using Sm_refl. Qed.
Lemma P_set_usage_of sc v : presS (set_usage_of sc v). Proof. intros s. same. Qed.
Lemma P_step_seq : presS step_seq. Proof. intros s. unfold step_seq. cbn. destruct (st_seq s =? 255); same. Qed.
Lemma P_record_seq sc : presS (record_seq sc). Proof. intros s. unfold record_seq. destruct (bounce_idx sc); same. Qed.
Lemma P_decay_bounces sc : presS (decay_bounces sc).
Proof. intros s. unfold decay_bounces. destruct (bounce_idx sc); cbn; [destruct (_ =? 0)|]; same. Qed.
Lemma P_find_frame p : presS (find_frame p).
Proof. intros s. unfold find_frame. cbn. destruct (find_frame_in (st_metas s) p); cbn; auto using Sm_refl. Qed.
Lemma P_set_links p pr nx : presS (set_links p pr nx).
Proof.
intros s. unfold set_links, bind, get. cbn [ibind]. destruct (mlookup (st_metas s) p) as [x|] eqn:E; cbn; [|exact I].
apply (Sm_links s p x pr nx). exact E.
Qed.
#[local] Hint Resolve P_ret P_massert P_mcheck P_ask P_get_head P_set_head P_getm P_get_links P_set_usage_of
  P_step_seq P_record_seq P_decay_bounces P_find_frame P_set_links : presS.
Ltac sstep :=
lazymatch goal with
| |- presS (bind _ _) => apply presS_bind; [ | intros ? ]
| |- presS (let _ := _ in _) => cbv zeta
| |- presS (match ?x with _ => _ end) => destruct x
| |- presS (if ?x then _ else _) => destruct x
| |- presS (fail _) => intros ?; exact I
| |- presS ?m => solve [auto with presS]
end.
Ltac sgo := repeat sstep.
Lemma P_set_prev p pr : presS (set_prev p pr). Proof. unfold set_prev. sgo. Qed.
Lemma P_set_next p pr : presS (set_next p pr). Proof. unfold set_next. sgo. Qed.
#[local] Hint Resolve P_set_prev P_set_next : presS.
Lemma P_queue h m : presS (queue h m). Proof. unfold queue. sgo. Qed.
Lemma P_dequeue h m : presS (dequeue h m). Proof. unfold dequeue. sgo. Qed.
#[local] Hint Resolve P_queue P_dequeue : presS.

Lemma LS_getm {B} (Q : B * astate -> Prop) p (k : ameta -> M B) s :
  (forall am, MT s p = Some (MUsed am) -> leaves Q (k am s)) -> leaves Q (bind (getm p) k s).
Proof. intros H. unfold getm, bind, get. cbn. unfold MT in H. destruct (mlookup (st_metas s) p) as [[| |am]|] eqn:E; cbn; try exact I. apply H. reflexivity. Qed.
Lemma LS_setm {B} (Q : B * astate -> Prop) p x (k : unit -> M B) s :
  leaves Q (k tt (upd_meta p (MUsed x) s)) -> leaves Q (bind (setm p x) k s).
Proof. intros H. exact H. Qed.
Lemma LS_get {B} (Q : B * astate -> Prop) (k : astate -> M B) s : leaves Q (k s s) -> leaves Q (bind get k s).
Proof. intros H. exact H. Qed.
Lemma LS_ret {A B} (Q : B * astate -> Prop) (x : A) (k : A -> M B) s : leaves Q (k x s) -> leaves Q (bind (ret x) k s).
Proof. intros H. exact H. Qed.
Lemma LS_step {A B} (Q : B * astate -> Prop) s0 (m : M A) (k : A -> M B) s :
  Sm s0 s -> presS m -> (forall a s', Sm s0 s' -> leaves Q (k a s')) -> leaves Q (bind m k s).
Proof. intros H0 Hm Hk. eapply L_bind; [apply Hm|]. intros a s' H1. apply Hk. eapply Sm_trans; [exact H0 | exact H1]. Qed.

Lemma P_activate m : presS (activate_group m).
Proof.
intros s. unfold activate_group. apply LS_getm. intros am E. cbv beta.
unfold massert. destruct (am_avail am =? 0); [|exact I]. apply LS_ret. apply LS_setm. cbn.
apply (Sm_setm s m am); [exact E | unfold geq; cbn; repeat split; reflexivity | intros ? ? Hj; exact Hj].
Qed.
Lemma P_release_slot g i : presS (release_slot g i).
Proof.
intros s. unfold release_slot. apply LS_getm. intros am E. cbv beta zeta. unfold setm, modify. cbn.
apply (Sm_setm s g am); [exact E | apply geq_upd_slot | apply frsub_upd_slot].
destruct (ss_fr (nth_slot am i)) as [fr|] eqn:Ef; [destruct (fr_off fr =? 0); cbn; discriminate|]. intros fr' H. rewrite Ef in H. discriminate H.
Qed.
#[local] Hint Resolve P_activate P_release_slot : presS.

(** * free_meta and region kills *)
Definition FM (g : sptr) (t t' : astate) : Prop :=
  SmB t t' /\ st_regions t' = st_regions t /\ (forall q a, MT t q = Some (MUsed a) -> q <> g -> exists a', MT t' q = Some (MUsed a')).
Lemma L_free_meta g t : In g (keys t) -> leaves (fun r => FM g t (snd r)) (free_meta g t).
Proof.
intros Kg. unfold free_meta, setslot, modify, bind. cbn [ibind].
change (set_metas (mupdate (st_metas t) g (MFree None None)) t) with (upd_meta g (MFree None None) t).
set (t1 := upd_meta g (MFree None None) t).
eapply leaves_mono; [|apply (P_queue HFreeMeta g t1)]. intros [u t2] (B & R & N). cbn [snd] in *.
assert (A : FM g t t1).
{ split; [|split; [reflexivity|]].
  - split; [apply keys_upd_In; exact Kg|]. split; [reflexivity|]. split; [reflexivity|]. split.
    + intros q Hq. subst t1. rewrite MT_upd in Hq. destruct (sptr_eqb q g); [discriminate | exact Hq].
    + intros q a' Hq. subst t1. rewrite MT_upd in Hq. destruct (sptr_eqb q g); [discriminate|].
      exists a'. split; [exact Hq|]. split; [apply geq_refl | apply frsub_refl].
  - intros q a Hq Hne. subst t1. rewrite MT_upd. destruct (sptr_eqb q g) eqn:E; [apply sptr_eqb_eq in E; contradiction | eauto]. }
destruct A as (A1 & A2 & A3). split; [eapply SmB_trans; eauto|]. split; [congruence|].
intros q a Hq Hne. destruct (A3 q a Hq Hne) as (a' & H'). exact (N q a' H').
Qed.
Lemma Rf_fm P s t t' g : Rf P s t -> FM g t t' -> (forall a0, MT s g = Some (MUsed a0) -> fcond P s t a0) -> Rf P s t'.
Proof.
intros (A & L & F) (B & R & N) Hg. split; [eapply SmB_trans; eauto|]. split; [eapply lreg_trans; [exact L | apply lreg_eq; exact R]|].
intros c ac (H1 & H2). eapply fcond_fwd; [| exact (proj2 (proj2 (proj2 (proj2 B)))) | apply lreg_eq; exact R].
destruct (sptr_eq_dec c g) as [->|Hne]; [exact (Hg ac H1)|].
apply (F c ac). split; [exact H1|]. intros a' E. destruct (N c a' E Hne) as (a'' & E'). exact (H2 a'' E').
Qed.
Lemma kill_rel t r v : rg_live v = false ->
  let t' := set_regions (lupd (st_regions t) r v) t in SmB t t' /\ lreg t t' /\ nofree t t' /\ dead t' r.
Proof.
intros Hv t'. assert (EM : forall q, MT t' q = MT t q) by reflexivity.
split.
{ split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros q H; exact H|].
  intros q a H. exists a. split; [exact H|]. split; [apply geq_refl | intros ? ? Hj; exact Hj]. }
split.
- intros k rg Hk Hl. unfold region_of in *. subst t'. cbn [st_regions set_regions] in Hk. rewrite nth_error_lupd in Hk.
  destruct (Nat.eqb k r && Nat.ltb r (length (st_regions t)))%bool; [injection Hk as <-; congruence | exact Hk].
- split; [intros q a H; exists a; exact H|].
  intros rg Hk. unfold region_of in Hk. subst t'. cbn [st_regions set_regions] in Hk. rewrite nth_error_lupd, Nat.eqb_refl in Hk.
  destruct (Nat.ltb r (length (st_regions t))) eqn:E; cbn in Hk; [injection Hk as <-; exact Hv|].
  apply Nat.ltb_ge in E. rewrite (proj2 (nth_error_None _ _) E) in Hk. discriminate.
Qed.
Lemma Rf_kill P s t t' : Rf P s t -> SmB t t' -> lreg t t' -> nofree t t' -> (forall k, P k -> dead t' k) -> Rf (fun _ => False) s t'.
Proof.
intros (A & L & F) B L' N D. split; [eapply SmB_trans; eauto|]. split; [eapply lreg_trans; eauto|].
intros c ac (H1 & H2).
assert (Fr : freed s t c ac).
{ split; [exact H1|]. intros a' E. destruct (N c a' E) as (a'' & E'). exact (H2 a'' E'). }
destruct (fcond_fwd P s t t' ac (F c ac Fr) (proj2 (proj2 (proj2 (proj2 B)))) L') as [H|(M0 & [H|H])].
- left. exact H.
- right. split; [exact M0 | right; apply D, H].
- right. split; [exact M0 | right; exact H].
Qed.

(** * find_frame soundness *)
Lemma find_frame_in_sound l p m i : List.NoDup (map fst l) -> find_frame_in l p = Some (m, i) ->
  exists am x fr, mlookup l m = Some (MUsed am) /\ nth_error (am_slots am) (Z.to_nat i) = Some x /\ ss_fr x = Some fr /\
  0 <= i /\ frame_ptr am i fr = p.
Proof.
induction l as [|[k y] t IH]; intros ND H; cbn in H; [discriminate|].
inversion ND as [|k' t' Hk Ht]; subst.
assert (Tail : find_frame_in t p = Some (m, i) -> exists am x fr, mlookup ((k, y) :: t) m = Some (MUsed am) /\
  nth_error (am_slots am) (Z.to_nat i) = Some x /\ ss_fr x = Some fr /\ 0 <= i /\ frame_ptr am i fr = p).
{ intros H'. destruct (IH Ht H') as (am & x & fr & E1 & E2 & E3 & E4 & E5). exists am, x, fr.
  split; [|auto]. cbn. destruct (sptr_eqb m k) eqn:E; [|exact E1].
  apply sptr_eqb_eq in E. subst. exfalso. apply Hk. exact (mlookup_In_keys _ _ _ E1). }
destruct y as [| |am]; try exact (Tail H).
destruct (find_in_slots (am_slots am) (padd (am_mem am) UNIT) (stride_of am) 0 p) as [i'|] eqn:Ef; [|exact (Tail H)].
injection H as <- <-. destruct (find_in_slots_sound _ _ _ _ _ _ Ef) as (x & fr & E1 & E2 & E3 & E4).
exists am, x, fr. cbn. rewrite sptr_eqb_refl. split; [reflexivity|]. rewrite Z.sub_0_r in E1.
split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. rewrite frame_ptr_base. exact E4.
Qed.

(** * nontrivial_free *)
Lemma L_ntf fuel : forall g i s, List.NoDup (keys s) ->
  leaves (fun r => Rf (pend (fst r)) s (snd r)) (nontrivial_free fuel g i s).
Proof.
induction fuel as [|f IH]; intros g i s ND; [exact I|].
cbn [nontrivial_free]. apply LS_getm. intros am Mg. cbv beta. apply LS_get. cbv beta zeta.
match goal with |- leaves _ ((if ?c then _ else _) _) => destruct c eqn:Hc end.
- eapply (LS_step _ s); [apply Sm_refl | destruct (am_next am); sgo | intros u1 s1 H1].
  cbv beta. apply LS_getm. intros am1 Mg1. cbv beta.
  eapply (LS_step _ s); [exact H1 | sgo | intros u2 s2 H2]. cbv beta.
  assert (Kg : In g (keys s2)) by (destruct H2 as ((E & _) & _); rewrite E; exact (MT_Some_In_keys _ _ _ Mg)).
  destruct (proj2 (proj2 (proj2 (proj2 (proj1 H1)))) g am1 Mg1) as (a0 & Mg0 & G0 & _).
  eapply (L_bind (fun r => Rf (pend (fst r)) s (snd r) /\ fcond (pend (fst r)) s (snd r) a0)).
  2:{ intros mi s4 (R4 & C4). cbn [fst snd] in R4, C4. eapply L_bind; [apply L_free_meta; destruct R4 as ((E & _) & _); rewrite E; exact (MT_Some_In_keys _ _ _ Mg0)|].
      intros u5 s5 H5. cbn. eapply Rf_fm; [exact R4 | exact H5 |]. intros a1 E1. rewrite Mg0 in E1. injection E1 as <-. exact C4. }
  destruct (negb (am_maplen am1 =? 0)) eqn:Eml; cbv beta iota.
  + eapply (LS_step _ s); [exact H2 | sgo | intros u3 s3 H3]. cbv beta.
    eapply (LS_step _ s); [exact H3 | sgo | intros u4 s4 H4]. cbn [ret leaves fst snd].
    split; [apply Sm_Rf; exact H4|]. right. destruct G0 as (Em & Eml0 & _).
    split; [apply negb_true_iff, Z.eqb_neq in Eml; lia|]. left. cbn. rewrite Em. reflexivity.
  + apply negb_false_iff, Z.eqb_eq in Eml.
    eapply (L_bind (fun r => snd r = s2 /\ find_frame_in (st_metas s2) (am_mem am1) = Some (fst r))).
    { unfold find_frame, bind, get. cbn [ibind]. destruct (find_frame_in (st_metas s2) (am_mem am1)) as [x|] eqn:Ef0; cbn; [split; reflexivity | exact I]. }
    intros [q' i'] s2' [Es Ef]. cbn [fst snd] in Es, Ef. subst s2'. cbv beta. cbn [fst snd].
    apply LS_getm. intros amp Mp. cbv beta.
    unfold mcheck. destruct (slot_is_group (nth_slot amp i')); [|exact I]. apply LS_ret.
    assert (ND2 : List.NoDup (map fst (st_metas s2))) by (destruct H2 as ((E & _) & _); change (List.NoDup (keys s2)); rewrite E; exact ND).
    destruct (find_frame_in_sound _ _ _ _ ND2 Ef) as (am' & x & fr & E1 & E2 & E3 & E4 & E5).
    unfold MT in Mp. rewrite Mp in E1. injection E1 as <-.
    assert (Hlen : (Z.to_nat i' < length (am_slots amp))%nat) by (apply nth_error_Some; congruence).
    assert (Hfr : ss_fr (nth_slot amp i') = Some fr) by (unfold nth_slot; rewrite (nth_error_nth _ _ _ E2); exact E3).
    eapply (L_bind (fun r => Sm s (snd r) /\ gone (snd r) q' i')).
    * unfold forget_frame. apply LS_getm. intros amp' Mp'. unfold MT in Mp'. rewrite Mp in Mp'. injection Mp' as <-.
      cbv beta zeta. unfold setm, modify. cbv beta. cbn [leaves fst snd].
      change (set_metas (mupdate (st_metas s2) q' (MUsed (upd_slot amp i' {| ss_hdr := ss_hdr (nth_slot amp i'); ss_fr := None |}))) s2)
        with (upd_meta q' (MUsed (upd_slot amp i' {| ss_hdr := ss_hdr (nth_slot amp i'); ss_fr := None |})) s2). split.
      -- eapply Sm_trans; [exact H2|]. apply (Sm_setm s2 q' amp); [exact Mp | apply geq_upd_slot | apply frsub_upd_slot; cbn; discriminate].
      -- intros a Ha. rewrite MT_upd_same in Ha. injection Ha as <-. rewrite nth_slot_upd_slot by lia. rewrite Z.eqb_refl. reflexivity.
    * intros u3 s3 (H3 & G3). cbn [fst snd] in *.
      assert (ND3 : List.NoDup (keys s3)) by (destruct H3 as ((E & _) & _); rewrite E; exact ND).
      eapply leaves_mono; [|apply (IH q' i' s3 ND3)]. intros [mi s4] R4. cbn [fst snd] in *.
      split; [eapply Rf_weak; [|exact (Rf_trans _ _ s s3 s4 (Sm_Rf (fun _ => False) s s3 H3) R4)]; intros k [[]|Hk]; exact Hk|].
      left. destruct G0 as (Em & Eml0 & _). split; [lia|].
      destruct (proj2 (proj2 (proj2 (proj2 (proj1 H2)))) q' amp Mp) as (a_s & Ms & Gs & Fs).
      exists q', a_s, i', fr. split; [exact Ms|]. split; [exact (Fs i' fr Hfr)|]. split; [exact E4|].
      split; [destruct Gs as (_&_&_&_&El); lia|]. split; [rewrite <- (frame_ptr_geq a_s amp i' fr Gs), E5; exact Em|].
      eapply gone_bwd; [exact G3 | exact (proj2 (proj2 (proj2 (proj2 (proj1 R4)))))].
- eapply (LS_step _ s); [apply Sm_refl | destruct (Z.lor (am_freed am) (am_avail am) =? 0); sgo | intros u1 s1 H1].
  cbv beta. apply LS_getm. intros am1 Mg1. cbv beta. apply LS_setm. cbn. apply Sm_Rf.
  eapply Sm_trans; [exact H1|]. apply (Sm_setm s1 g am1); [exact Mg1 | unfold geq; cbn; repeat split; reflexivity | intros ? ? Hj; exact Hj].
Qed.

(** * free *)
Lemma L_free p s : List.NoDup (keys s) -> leaves (fun r => Rf (fun _ => False) s (snd r)) (free (Some p) s).
Proof.
intros ND. unfold free. cbv beta iota.
eapply (LS_step _ s); [apply Sm_refl | sgo | intros gi s1 H1]. cbv beta zeta.
apply LS_getm. intros am Mg. cbv beta zeta.
eapply (LS_step _ s); [exact H1 | sgo | intros u2 s2 H2]. cbv beta.
eapply (LS_step _ s); [exact H2 | sgo | intros u3 s3 H3]. cbv beta.
match goal with |- leaves _ ((if ?c then _ else _) _) => destruct c end.
- apply LS_getm. intros am1 Mg1. cbv beta. unfold setm, modify. cbv beta. cbn [leaves snd]. apply Sm_Rf.
  eapply Sm_trans; [exact H3|]. apply (Sm_setm s3 _ am1); [exact Mg1 | unfold geq; cbn; repeat split; reflexivity | intros ? ? Hj; exact Hj].
- assert (ND3 : List.NoDup (keys s3)) by (destruct H3 as ((E & _) & _); rewrite E; exact ND).
  eapply L_bind; [apply (L_ntf NEST_FUEL _ _ s3 ND3)|]. intros mi s4 R4. cbn [fst snd] in R4.
  pose proof (Rf_trans _ _ s s3 s4 (Sm_Rf (fun _ => False) s s3 H3) R4) as R4'.
  destruct mi as [[r len]|]; cbv beta iota.
  + unfold bind at 1, ask. cbn [ibind leaves]. intros z _. cbn.
    destruct (kill_rel s4 r (mkRegion RkMap (rg_len (nth r (st_regions s4) (mkRegion RkMap 0 [] false))) [] false) eq_refl)
      as (B & L & N & D).
    eapply Rf_kill; [exact R4' | exact B | exact L | exact N |]. intros k [[]|Hk]. cbn in Hk. subst k. exact D.
  + cbn. eapply Rf_weak; [|exact R4']. intros k [[]|[]].
Qed.

(** * KB across free *)
Theorem KB_free_thm hmax Lm : forall A p n tr u A', WF A -> In (p, n) (user_blocks A) -> EMP A -> KB hmax Lm A ->
  cpath (free (Some p) A) tr (u, A') -> WF A' -> KB hmax Lm A'.
Proof.
intros A p n tr u A' HW Hin HE (HII & Hh & HHK & HNR & HG & HM & HR) Hp HW'.
assert (HR0 : res_ok A (RB (map_bytes A) (map_count A) (hand A) (brk_bytes A))) by (split; [exact HII | cbn; lia]).
pose proof (free_cpath_keep A _ p n tr u A' HW Hin HR0 Hp) as (HII' & _ & _ & Hh' & _). cbn in Hh'.
pose proof (leaves_cpath _ _ _ _ (L_free p A (proj1 (inv_keys HW))) Hp) as Rel. cbn [snd] in Rel.
destruct Rel as ((EK & EA & EC & ER & EB) & ELR & EF).
split; [exact HII'|]. split; [lia|]. split; [unfold HK in *; rewrite EK; lia|].
split; [intros q Hq; exact (HNR q (ER q Hq))|]. split; [|split].
- intros g a' i Hu Hi (fr & Hfr & Hk). apply usedX_nil_MT in Hu.
  destruct (EB g a' Hu) as (a & Ma & Ga & Fa). pose proof (Fa i fr Hfr) as Hfra.
  assert (Hia : 0 <= i <= am_last a) by (destruct Ga as (_&_&_&E&_); lia).
  assert (Ua : usedX [] A g a) by (apply usedX_nil_MT; exact Ma).
  destruct (HG g a i Ua Hia (ex_intro _ fr (conj Hfra Hk))) as (c & ac & Uc & Mlc & Mc). apply usedX_nil_MT in Uc.
  destruct (MT A' c) as [[| |ac']|] eqn:Ec'.
  1,2,4: (assert (Fr : freed A A' c ac) by (split; [exact Uc | intros a2 E; rewrite Ec' in E; discriminate E]));
    (destruct (EF c ac Fr) as [(_ & q & a2 & i2 & fr2 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6) | (M0 & _)]; [|contradiction]);
    exfalso;
    (assert (U2 : usedX [] A q a2) by (apply usedX_nil_MT; exact Q1));
    (pose proof (inv_groups HW q a2 U2) as ((_ & _ & Hlen2 & _) & _));
    (destruct (fgroup_frame [] None U0 A HW g a i fr Ua Hia Hfra Hk) as [_ Hoff]);
    (assert (Ep : frame_ptr a i fr = frame_ptr a2 i2 fr2) by (rewrite Q5, Mc; unfold frame_ptr; rewrite Hoff, Z.mul_0_r; apply padd_0));
    (destruct (frame_ptrs_distinct [] None U0 A HW g a i fr q a2 i2 fr2 Ua U2 Hia ltac:(lia) Hfra Q2 Ep) as [<- <-]);
    (specialize (Q6 a' Hu); congruence).
  destruct (EB c ac' Ec') as (ac0 & M0 & G0 & _). rewrite Uc in M0. injection M0 as <-.
  exists c, ac'. split; [apply usedX_nil_MT; exact Ec'|]. destruct G0 as (E1 & E2 & _).
  split; [lia|]. rewrite E1, Mc. symmetry. apply slot_start_geq. exact Ga.
- intros k rg Hr Hl Hkd. pose proof (ELR k rg Hr Hl) as Hr0.
  destruct (HM k rg Hr0 Hl Hkd) as (g & a & Ug & Hml & Hpr). apply usedX_nil_MT in Ug.
  destruct (MT A' g) as [[| |a']|] eqn:Eg.
  1,2,4: (assert (Fr : freed A A' g a) by (split; [exact Ug | intros a2 E; rewrite Eg in E; discriminate E]));
    (destruct (EF g a Fr) as [(M0 & _) | (_ & [[]|D])]; [lia|]);
    rewrite Hpr in D; specialize (D rg Hr); congruence.
  destruct (EB g a' Eg) as (a0 & M0 & G0 & _). rewrite Ug in M0. injection M0 as <-. destruct G0 as (E1 & E2 & _).
  exists g, a'. split; [apply usedX_nil_MT; exact Eg|]. split; [lia | congruence].
- intros k rg Hr Hl Hkd. exact (HR k rg (ELR k rg Hr Hl) Hl Hkd).
Qed.
End a.
Print Assumptions KB_free_thm.
