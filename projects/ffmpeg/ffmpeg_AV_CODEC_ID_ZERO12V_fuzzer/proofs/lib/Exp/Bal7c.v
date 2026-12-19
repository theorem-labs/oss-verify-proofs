(* Loop-stable allocator budget, part 3: syntactic facts about malloc's steps.
   R1 K s s': outside the keys K every meta slot keeps its kind (a raw slot may become free), and a used group keeps
   its geometry (mem, maplen, class, last) and its slots; the key list does not shrink; hand is unchanged; every live
   RkMap region of s' was a live RkMap region of s with at least its length.
   Proved by walking the code (leaves), without the allocator invariant. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Bal2 Bal7a.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Local Open Scope mm_scope.
Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition geomeq (a b : ameta) : Prop :=
  am_mem b = am_mem a /\ am_maplen b = am_maplen a /\ am_sc b = am_sc a /\ am_last b = am_last a.
Definition MTrel (x y : option mslot) : Prop :=
  match x with
  | Some (MUsed a) => exists b, y = Some (MUsed b) /\ geomeq a b /\ am_slots b = am_slots a
  | Some MRaw => y = Some MRaw \/ exists pr nx, y = Some (MFree pr nx)
  | Some (MFree _ _) => exists pr nx, y = Some (MFree pr nx)
  | None => y = None
  end.
Definition MAPS (s s' : astate) : Prop :=
  forall k rg', region_of s' k = Some rg' -> rg_live rg' = true -> rg_kind rg' = RkMap ->
  exists rg, region_of s k = Some rg /\ rg_live rg = true /\ rg_kind rg = RkMap /\ rg_len rg' <= rg_len rg.
Definition RM (K : list sptr) (s s' : astate) : Prop :=
  (forall q, ~ In q K -> MTrel (MT s q) (MT s' q)) /\ (length (keys s) <= length (keys s'))%nat /\ MAPS s s'.
Definition R1 (K : list sptr) (s s' : astate) : Prop := RM K s s' /\ hand s' = hand s.

Lemma geomeq_refl a : geomeq a a. Proof. repeat split. Qed.
Lemma geomeq_trans a b c : geomeq a b -> geomeq b c -> geomeq a c.
Proof. intros (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). repeat split; congruence. Qed.
Lemma MTrel_refl x : MTrel x x.
Proof.
destruct x as [[pr nx| |a]|]; cbn.
- exists pr, nx. reflexivity.
- left. reflexivity.
- exists a. split; [reflexivity|]. split; [apply geomeq_refl | reflexivity].
- reflexivity.
Qed.
Lemma MTrel_trans x y z : MTrel x y -> MTrel y z -> MTrel x z.
Proof.
destruct x as [[pr nx| |a]|]; cbn; intros H1 H2.
- destruct H1 as (p1 & n1 & ->). cbn in H2. exact H2.
- destruct H1 as [->|(p1 & n1 & ->)]; cbn in H2; [exact H2 | right; exact H2].
- destruct H1 as (b & -> & G1 & S1). cbn in H2. destruct H2 as (c & -> & G2 & S2).
  exists c. split; [reflexivity|]. split; [eapply geomeq_trans; eauto | congruence].
- subst y. exact H2.
Qed.
Lemma MAPS_refl s : MAPS s s.
Proof. intros k rg H1 H2 H3. exists rg. auto with zarith. Qed.
Lemma MAPS_trans s1 s2 s3 : MAPS s1 s2 -> MAPS s2 s3 -> MAPS s1 s3.
Proof.
intros A B k rg3 H1 H2 H3. destruct (B k rg3 H1 H2 H3) as (rg2 & E2 & L2 & K2 & N2).
destruct (A k rg2 E2 L2 K2) as (rg1 & E1 & L1 & K1 & N1). exists rg1. repeat split; auto. lia.
Qed.
Lemma MAPS_regions s s' : st_regions s' = st_regions s -> MAPS s s'.
Proof. intros E k rg H1 H2 H3. unfold region_of in H1. rewrite E in H1. exists rg. auto with zarith. Qed.
Lemma RM_refl s : RM [] s s.
Proof. split; [intros q _; apply MTrel_refl|]. split; [lia | apply MAPS_refl]. Qed.
Lemma RM_trans K1 K2 s1 s2 s3 : RM K1 s1 s2 -> RM K2 s2 s3 -> RM (K1 ++ K2) s1 s3.
Proof.
intros (A1 & A2 & A3) (B1 & B2 & B3). split; [|split; [lia | eapply MAPS_trans; eauto]].
intros q Hq. eapply MTrel_trans; [apply A1 | apply B1]; intros H; apply Hq; apply in_or_app; auto.
Qed.
Lemma RM_mono K K' s s' : incl K K' -> RM K s s' -> RM K' s s'.
Proof. intros I (A1 & A2 & A3). split; [|auto]. intros q Hq. apply A1. intros H. apply Hq, I, H. Qed.
Lemma R1_refl s : R1 [] s s. Proof. split; [apply RM_refl | reflexivity]. Qed.
Lemma R1_trans K1 K2 s1 s2 s3 : R1 K1 s1 s2 -> R1 K2 s2 s3 -> R1 (K1 ++ K2) s1 s3.
Proof. intros [A1 A2] [B1 B2]. split; [eapply RM_trans; eauto | congruence]. Qed.
Lemma R1_trans0 K s1 s2 s3 : R1 K s1 s2 -> R1 [] s2 s3 -> R1 K s1 s3.
Proof. intros A B. pose proof (R1_trans K [] s1 s2 s3 A B) as C. rewrite app_nil_r in C. exact C. Qed.
Lemma R1_mono K K' s s' : incl K K' -> R1 K s s' -> R1 K' s s'.
Proof. intros I [A B]. split; [eapply RM_mono; eauto | exact B]. Qed.

(** * Single writes *)
Lemma length_mupdate l p x : (length l <= length (mupdate l p x))%nat.
Proof. induction l as [|[k y] t IH]; cbn; [lia|]. destruct (sptr_eqb p k); cbn; lia. Qed.
Lemma R1_upd s p x : R1 [p] s (set_metas (mupdate (st_metas s) p x) s).
Proof.
split; [|unfold hand, nareas; reflexivity]. split; [|split].
- intros q Hq. unfold MT. cbn [st_metas set_metas]. rewrite mlookup_mupdate.
  destruct (sptr_eqb q p) eqn:E; [apply sptr_eqb_true in E; subst; exfalso; apply Hq; left; reflexivity | apply MTrel_refl].
- unfold keys. cbn [st_metas set_metas]. rewrite !length_map. apply length_mupdate.
- apply MAPS_regions. reflexivity.
Qed.
Lemma R1_upd_rel s p y : MTrel (MT s p) (Some y) -> R1 [] s (set_metas (mupdate (st_metas s) p y) s).
Proof.
intros H. split; [|unfold hand, nareas; reflexivity]. split; [|split].
- intros q _. unfold MT in *. cbn [st_metas set_metas]. rewrite mlookup_mupdate.
  destruct (sptr_eqb q p) eqn:E; [apply sptr_eqb_true in E; subst; exact H | apply MTrel_refl].
- unfold keys. cbn [st_metas set_metas]. rewrite !length_map. apply length_mupdate.
- apply MAPS_regions. reflexivity.
Qed.
Lemma R1_H s s' : st_metas s' = st_metas s -> st_areas s' = st_areas s -> st_avail_meta_count s' = st_avail_meta_count s ->
  st_regions s' = st_regions s -> R1 [] s s'.
Proof.
intros E1 E2 E3 E4. split; [split; [|split]|].
- intros q _. unfold MT. rewrite E1. apply MTrel_refl.
- unfold keys. rewrite E1. lia.
- apply MAPS_regions. exact E4.
- unfold hand, nareas. rewrite E2, E3. reflexivity.
Qed.
Lemma MTrel_with_links x pr nx : MTrel (Some x) (Some (with_links x pr nx)).
Proof.
destruct x as [p n| |a]; cbn.
- exists pr, nx. reflexivity.
- right. exists pr, nx. reflexivity.
- exists (am_set_links pr nx a). split; [reflexivity|]. split; [repeat split | reflexivity].
Qed.

(** * Leaves combinators for R1 *)
Definition presR {A} (m : M A) : Prop := forall s, leaves (fun r => R1 [] s (snd r)) (m s).
Lemma LR_bind {A B} K s0 (m : M A) (k : A -> M B) s : R1 K s0 s -> presR m ->
  (forall a s', R1 K s0 s' -> leaves (fun r => R1 K s0 (snd r)) (k a s')) -> leaves (fun r => R1 K s0 (snd r)) (bind m k s).
Proof. intros H0 Hm Hk. eapply L_bind; [apply Hm|]. intros a s' H1. apply Hk. eapply R1_trans0; eauto. Qed.
Lemma LR_one {A} K s0 (m : M A) s : R1 K s0 s -> presR m -> leaves (fun r => R1 K s0 (snd r)) (m s).
Proof. intros H0 Hm. eapply leaves_mono; [|apply Hm]. intros [a s'] H. cbn in *. eapply R1_trans0; eauto. Qed.
Lemma L_getm' {B} (Q : B * astate -> Prop) p (k : ameta -> M B) s :
  (forall am, MT s p = Some (MUsed am) -> leaves Q (k am s)) -> leaves Q (bind (getm p) k s).
Proof.
intros H. unfold getm, bind, get. cbn. unfold MT in H.
destruct (mlookup (st_metas s) p) as [[| |am]|]; cbn; try exact I. apply H. reflexivity.
Qed.
Lemma L_setm_same {B} K s0 s p a a' (k : unit -> M B) : R1 K s0 s -> MT s p = Some (MUsed a) -> geomeq a a' ->
  am_slots a' = am_slots a ->
  (forall s', R1 K s0 s' -> leaves (fun r => R1 K s0 (snd r)) (k tt s')) -> leaves (fun r => R1 K s0 (snd r)) (bind (setm p a') k s).
Proof.
intros H0 Hp G S Hk. unfold bind at 1, setm, modify. cbn [ibind]. apply Hk. eapply R1_trans0; [exact H0|].
apply R1_upd_rel. rewrite Hp. cbn. exists a'. auto.
Qed.
Lemma presR_bind {A B} (m : M A) (k : A -> M B) : presR m -> (forall a, presR (k a)) -> presR (bind m k).
Proof. intros Hm Hk s. eapply (LR_bind [] s m k s); [apply R1_refl | exact Hm | intros a s' H; apply (LR_one [] s (k a) s'); [exact H | apply Hk]]. Qed.
Lemma L_bind_assoc {A B C} (P : C * astate -> Prop) (m : M A) (k1 : A -> M B) (k2 : B -> M C) s :
  leaves P (bind m (fun x => bind (k1 x) k2) s) -> leaves P (bind (bind m k1) k2 s).
Proof.
unfold bind. generalize (m s) as t. induction t as [[a s']|q snap c IH|e]; cbn; auto.
Qed.
Lemma R1_upd_K K s0 s p x : R1 K s0 s -> In p K -> R1 K s0 (set_metas (mupdate (st_metas s) p x) s).
Proof. intros H Hp. eapply R1_mono; [|eapply R1_trans; [exact H | apply R1_upd]]. intros q Hq. apply in_app_iff in Hq as [Hq|[<-|[]]]; auto. Qed.
Lemma L_setm_K {B} K s0 s p a' (k : unit -> M B) : R1 K s0 s -> In p K ->
  (forall s', R1 K s0 s' -> leaves (fun r => R1 K s0 (snd r)) (k tt s')) -> leaves (fun r => R1 K s0 (snd r)) (bind (setm p a') k s).
Proof. intros H0 Hp Hk. unfold bind at 1, setm, modify. cbn [ibind]. apply Hk. apply R1_upd_K; assumption. Qed.
Lemma L_setslot_K {B} K s0 s p x (k : unit -> M B) : R1 K s0 s -> In p K ->
  (forall s', R1 K s0 s' -> leaves (fun r => R1 K s0 (snd r)) (k tt s')) -> leaves (fun r => R1 K s0 (snd r)) (bind (setslot p x) k s).
Proof. intros H0 Hp Hk. unfold bind at 1, setslot, modify. cbn [ibind]. apply Hk. apply R1_upd_K; assumption. Qed.
Lemma presR_ret {A} (a : A) : presR (ret a). Proof. intros s. apply R1_refl. Qed.
Lemma presR_get : presR get. Proof. intros s. apply R1_refl. Qed.
Lemma presR_fail {A} f : presR (@fail A f). Proof. intros s. exact I. Qed.
Lemma presR_ask q : presR (ask q). Proof. intros s z _. apply R1_refl. Qed.
Lemma presR_askz q : presR (askz q). Proof. intros s z _. apply R1_refl. Qed.
Lemma presR_massert b x : presR (massert b x). Proof. intros s. destruct b; [apply R1_refl | exact I]. Qed.
Lemma presR_mcheck b x : presR (mcheck b x). Proof. intros s. destruct b; [apply R1_refl | exact I]. Qed.
Ltac hfin := intros s; cbn; repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  apply R1_H; reflexivity.
Lemma presR_step_seq : presR step_seq. Proof. unfold step_seq. intros s. cbn. destruct (st_seq s =? 255); apply R1_H; reflexivity. Qed.
Lemma presR_record_seq sc : presR (record_seq sc). Proof. unfold record_seq. destruct (bounce_idx sc); intros s; apply R1_H; reflexivity. Qed.
Lemma presR_account_bounce sc : presR (account_bounce sc).
Proof. unfold account_bounce. destruct (bounce_idx sc); intros s; cbn; [destruct (_ && _)|]; apply R1_H; reflexivity. Qed.
Lemma presR_decay_bounces sc : presR (decay_bounces sc).
Proof. unfold decay_bounces. destruct (bounce_idx sc); intros s; cbn; [destruct (_ =? 0)|]; apply R1_H; reflexivity. Qed.
Lemma presR_set_usage_of sc v : presR (set_usage_of sc v). Proof. intros s. apply R1_H; reflexivity. Qed.
Lemma presR_get_head h : presR (get_head h). Proof. intros s. destruct h; apply R1_refl. Qed.
Lemma presR_set_head h v : presR (set_head h v). Proof. intros s. destruct h; apply R1_H; reflexivity. Qed.
Lemma presR_getm p : presR (getm p).
Proof. unfold getm. intros s. cbn. destruct (mlookup (st_metas s) p) as [[| |]|]; cbn; try exact I; apply R1_refl. Qed.
Lemma presR_get_links p : presR (get_links p).
Proof. unfold get_links. intros s. cbn. destruct (mlookup (st_metas s) p); cbn; [apply R1_refl | exact I]. Qed.
Lemma presR_set_links p pr nx : presR (set_links p pr nx).
Proof.
intros s. unfold set_links, bind, get. cbn [ibind]. destruct (mlookup (st_metas s) p) as [x|] eqn:E; [|exact I].
unfold setslot, modify. cbn [ibind leaves snd]. apply R1_upd_rel. unfold MT. rewrite E. apply MTrel_with_links.
Qed.
#[local] Hint Resolve presR_ret presR_get presR_fail presR_ask presR_askz presR_massert presR_mcheck presR_step_seq
  presR_record_seq presR_account_bounce presR_decay_bounces presR_set_usage_of presR_get_head presR_set_head presR_getm
  presR_get_links presR_set_links : presR.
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

Lemma presR_set_prev p pr : presR (set_prev p pr).
Proof. intros s. pose proof (R1_refl s). unfold set_prev. rgo. Qed.
Lemma presR_set_next p nx : presR (set_next p nx).
Proof. intros s. pose proof (R1_refl s). unfold set_next. rgo. Qed.
#[local] Hint Resolve presR_set_prev presR_set_next : presR.
Lemma presR_queue h m : presR (queue h m).
Proof. intros s. pose proof (R1_refl s). unfold queue. rgo. Qed.
Lemma presR_dequeue h m : presR (dequeue h m).
Proof. intros s. pose proof (R1_refl s). unfold dequeue. rgo. Qed.
#[local] Hint Resolve presR_queue presR_dequeue : presR.
Lemma presR_dequeue_head h : presR (dequeue_head h).
Proof. intros s. pose proof (R1_refl s). unfold dequeue_head. rgo. Qed.
Lemma presR_activate m : presR (activate_group m).
Proof. intros s. pose proof (R1_refl s). unfold activate_group. rgo. Qed.
#[local] Hint Resolve presR_dequeue_head presR_activate : presR.
Lemma presR_try_avail sc : presR (try_avail sc).
Proof. intros s. pose proof (R1_refl s). unfold try_avail. rgo. Qed.
End a.
#[export] Hint Resolve presR_ret presR_get presR_fail presR_ask presR_askz presR_massert presR_mcheck presR_step_seq
  presR_record_seq presR_account_bounce presR_decay_bounces presR_set_usage_of presR_get_head presR_set_head presR_getm
  presR_get_links presR_set_links : presR.
#[export] Hint Resolve presR_set_prev presR_set_next : presR.
#[export] Hint Resolve presR_queue presR_dequeue : presR.
#[export] Hint Resolve presR_dequeue_head presR_activate : presR.
