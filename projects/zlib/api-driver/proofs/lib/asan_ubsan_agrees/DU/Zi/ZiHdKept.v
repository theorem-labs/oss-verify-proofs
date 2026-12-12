(* pc-inflate (Part D,           ): the MODEL lemma arm 20 needs for TREP_HEAD_PUT_SYNC (       's 2c, ledger row
   INFLATE_HM_BUFS_KEPT): inflate's output header keeps the input's buffers. Each buffer field of the output is cleared
   (Z_NULL) or the input's buffer with the same length (the stores are in place: zmemcpy at an offset below the cap,
   NAME / COMMENT's byte stores below the cap), and the three caps are unchanged.
   [hbufs_kept] is ZtLawsU r2's [bufs_kept], word for word (ZtLawsU r2 is frozen, not laid; the two are convertible).
   PREMISES: the input's buffers are at least their caps and the caps are positive ([hfit]: the dsl allocates a buffer
   exactly when its cap is nonzero, of the cap's size); the output's buffers are shorter than 2^31 ([hshort]: arm 20
   has it from inflate_stmtU's hrep m' .. hd', whose obuf_cells0 bound them by 2^16). The second excludes the one
   unsigned wrap in EXTRA's copy length (len + copy > 2^32, inflate.c:744), which would overrun the buffer.
   Within one call the header modes come first and are never re-entered, but the proof needs no such fact: every arm
   leaves the header alone except through [head_upd], and each [head_upd] keeps the relation. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHead.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiHdKept () := KReplay.lz_vm "##T2I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState8ivariant00I47Corelib7Numbers7BinNums1Z00C!tM[2DU2Zi8ZiHdKept:hk_bind_hn!uHy=i!s3%_state!uM/4Init9Datatypes4unit00!tTl8GzHeader9gz_h!s0$!tL45Logic4True!vq^!tH3;!uv&Head3hgs!ui=bool!tG{AMHC56Stdlib6ZArith6BinInt1Z3eqbC!x]x7is_mode!t+y4HEAD!vMx9harm_!t,p!u005FLAGS!u1x:!u1$!t-q!w<1TIME!w<~!t,p!u002O!w9y7!u-$O!w6z5EXLEN!yB~!t-q!u23TRA!u2~!t-q!{N1NA!{N~m_!t,p!#6t0COMMENT!u3x<!u3$!t0s!#7~1CRC!#7~~!t,{5hlift!t%tArms8dispatch!t+\!#Cq16hn_hgs!suk5hk_at!stk7hk!#<l`!sv28hk!#;Ya!to6!#:G_!v]6OS!ueo!#7|`!sw8!#6i^!v^6!#5W_!#L#5!#4Bb!zB7!#30^!xQ4n_hk!wXmn_!#3t`!z@6ok!#5mybind!t%x:!#5m&_h".
Open Scope Z_scope.

(** ZtLawsU r2's [buf_kept] / [bufs_kept], word for word *)
Definition hbuf_kept (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition hbufs_kept (g g' : gz_header) : Prop :=
  hbuf_kept (gzh_extra g) (gzh_extra g') /\ hbuf_kept (gzh_name g) (gzh_name g') /\ hbuf_kept (gzh_comment g) (gzh_comment g')
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.

(** the premises *)
Definition bfit (o : option (list Z)) (cap : Z) : Prop :=
  match o with None => True | Some l => 0 < cap <= Z.of_nat (length l) end.
Definition hfit (h : gz_header) : Prop :=
  bfit (gzh_extra h) (gzh_extra_max h) /\ bfit (gzh_name h) (gzh_name_max h) /\ bfit (gzh_comment h) (gzh_comm_max h).
Definition bshort (o : option (list Z)) : Prop := match o with None => True | Some l => Z.of_nat (length l) < 2^31 end.
Definition hshort (h : gz_header) : Prop := bshort (gzh_extra h) /\ bshort (gzh_name h) /\ bshort (gzh_comment h).

(* ===================================================================== *)
(** ** the step relation: kept, or grown past 2^31 (only the wrapped EXTRA copy grows a buffer) *)
Definition bk (o o' : option (list Z)) : Prop :=
  match o' with
  | None => True
  | Some l' => exists l, o = Some l /\ ((length l' = length l)%nat \/ ((length l <= length l')%nat /\ 2^31 <= Z.of_nat (length l')))
  end.
Definition hrel (h h' : gz_header) : Prop :=
  bk (gzh_extra h) (gzh_extra h') /\ bk (gzh_name h) (gzh_name h') /\ bk (gzh_comment h) (gzh_comment h')
  /\ gzh_extra_max h' = gzh_extra_max h /\ gzh_name_max h' = gzh_name_max h /\ gzh_comm_max h' = gzh_comm_max h.

Lemma bk_refl : forall o, bk o o.
Proof. intros [l|]; cbn; [exists l; split; [reflexivity| left; reflexivity]| exact I]. Qed.
Lemma bk_trans : forall o o1 o2, bk o o1 -> bk o1 o2 -> bk o o2.
Proof.
  intros o o1 [l2|] H1 H2; [|exact I]. destruct H2 as (l1 & -> & E2). destruct H1 as (l0 & -> & E1).
  exists l0. split; [reflexivity|]. lia.
Qed.
Lemma hrel_refl : forall h, hrel h h.
Proof. intros h. repeat split; apply bk_refl. Qed.
Lemma hrel_trans : forall h h1 h2, hrel h h1 -> hrel h1 h2 -> hrel h h2.
Proof.
  intros h h1 h2 (A1 & B1 & C1 & D1 & E1 & F1) (A2 & B2 & C2 & D2 & E2 & F2).
  repeat split; [eapply bk_trans; eassumption| eapply bk_trans; eassumption| eapply bk_trans; eassumption| congruence..].
Qed.
Lemma bfit_bk : forall o o' cap, bfit o cap -> bk o o' -> bfit o' cap.
Proof.
  intros o [l'|] cap F K; [|exact I]. destruct K as (l & -> & E). cbn in F |- *. lia.
Qed.
Lemma hfit_hrel : forall h h', hfit h -> hrel h h' -> hfit h'.
Proof.
  intros h h' (FA & FB & FC) (KA & KB & KC & EA & EB & EC). unfold hfit. rewrite EA, EB, EC.
  split; [eapply bfit_bk; eassumption| split; eapply bfit_bk; eassumption].
Qed.

(** the end: a relation whose output buffers are short is [hbufs_kept] *)
Lemma bk_short : forall o o', bk o o' -> bshort o' -> hbuf_kept o o'.
Proof.
  intros o [l'|] K S; [|exact I]. destruct K as (l & -> & E). cbn in S. exists l. split; [reflexivity| lia].
Qed.
Lemma hrel_short : forall h h', hrel h h' -> hshort h' -> hbufs_kept h h'.
Proof.
  intros h h' (KA & KB & KC & EA & EB & EC) (SA & SB & SC).
  repeat split; [apply bk_short; assumption| apply bk_short; assumption| apply bk_short; assumption| assumption..].
Qed.

(* ===================================================================== *)
(** ** the header monad: what keeps the relation *)
Definition hres_hdr {A} (r : InflateHead.hres A) : gz_header :=
  match r with InflateHead.HRun _ x => snd x | InflateHead.HLeave x => snd x | InflateHead.HRet _ x => snd x end.
(** [m] keeps the relation from any fitting header satisfying [P] *)
Definition hk_at {A} (P : gz_header -> Prop) (m : InflateHead.AMH A) : Prop :=
  forall x, P (snd x) -> hfit (snd x) -> hrel (snd x) (hres_hdr (m x)).
Definition hk_ok {A} (m : InflateHead.AMH A) : Prop := hk_at (fun _ => True) m.
(** [m] does not touch the header *)
Definition hn {A} (m : InflateHead.AMH A) : Prop := forall x, hres_hdr (m x) = snd x.

Lemma hk_hret : forall {A} P (a : A), hk_at P (InflateHead.hret a).
Proof. intros A P a x _ _. apply hrel_refl. Qed.
Lemma hk_hleave : forall {A} P, hk_at P (@InflateHead.hleave A).
Proof. intros A P x _ _. apply hrel_refl. Qed.
Lemma hn_hk : forall {A} P (m : InflateHead.AMH A), hn m -> hk_at P m.
Proof. intros A P m H x _ _. rewrite H. apply hrel_refl. Qed.
Lemma hn_hlift : forall {A} (m : AM A), hn (InflateHead.hlift m).
Proof. intros A m [w h]. unfold InflateHead.hlift. destruct (m w); reflexivity. Qed.
Lemma hn_hgs : forall {A} (f : inflate_state -> A), hn (InflateHead.hgs f).
Proof. intros A f x. reflexivity. Qed.
Lemma hn_hgr : forall {A} (f : iregs -> A), hn (InflateHead.hgr f).
Proof. intros A f x. reflexivity. Qed.
Lemma hn_hgw : hn InflateHead.hgw.
Proof. intros x. reflexivity. Qed.
Lemma hn_hgh : hn InflateHead.hgh.
Proof. intros x. reflexivity. Qed.
Lemma hn_hus : forall f, hn (InflateHead.hus f).
Proof. intros f. apply hn_hlift. Qed.
Lemma hn_hur : forall f, hn (InflateHead.hur f).
Proof. intros f. apply hn_hlift. Qed.

(** binding after a header-neutral action: the continuation sees the same header *)
Lemma hk_bind_hn : forall {A B} P (m : InflateHead.AMH A) (f : A -> InflateHead.AMH B),
  hn m -> (forall a, hk_at P (f a)) -> hk_at P (InflateHead.hbind m f).
Proof.
  intros A B P m f HN HF x HP HFt. unfold InflateHead.hbind. pose proof (HN x) as E.
  destruct (m x) as [a x'|x'|rc x'] eqn:Em; cbn in E |- *.
  - rewrite <- E in HP, HFt |- *. exact (HF a x' HP HFt).
  - rewrite E. apply hrel_refl.
  - rewrite E. apply hrel_refl.
Qed.
(** binding after a relation-keeping action, then an unconditional one *)
Lemma hk_bind : forall {A B} P (m : InflateHead.AMH A) (f : A -> InflateHead.AMH B),
  hk_at P m -> (forall a, hk_ok (f a)) -> hk_at P (InflateHead.hbind m f).
Proof.
  intros A B P m f HM HF x HP HFt. unfold InflateHead.hbind. pose proof (HM x HP HFt) as R.
  destruct (m x) as [a x'|x'|rc x'] eqn:Em; cbn in R |- *; [| exact R| exact R].
  eapply hrel_trans; [exact R|]. apply (HF a x' I). eapply hfit_hrel; eassumption.
Qed.
(** reading the header: the continuation may use its value *)
Lemma hk_bind_hgh : forall {B} P (f : gz_header -> InflateHead.AMH B),
  (forall h, hk_at (fun h' => P h' /\ h' = h) (f h)) -> hk_at P (InflateHead.hbind InflateHead.hgh f).
Proof.
  intros B P f HF x HP HFt. unfold InflateHead.hbind, InflateHead.hgh. exact (HF (snd x) x (conj HP eq_refl) HFt).
Qed.
Lemma hk_weaken : forall {A} (P Q : gz_header -> Prop) (m : InflateHead.AMH A), (forall h, Q h -> P h) -> hk_at P m -> hk_at Q m.
Proof. intros A P Q m HQ H x HX HFt. exact (H x (HQ _ HX) HFt). Qed.
(** a header store keeps the relation if the stored header does *)
Lemma hk_head_upd : forall P f, (forall h, P h -> hfit h -> hrel h (f h)) -> hk_at P (InflateHead.head_upd f).
Proof.
  intros P f HF [w h] HP HFt. unfold InflateHead.head_upd. cbn in HP, HFt.
  destruct (is_head (w_s w) =? 0); cbn; [apply hrel_refl| exact (HF h HP HFt)].
Qed.

(* ===================================================================== *)
(** ** the stores *)
Lemma hrel_set_scalar : forall h h', gzh_extra h' = gzh_extra h -> gzh_name h' = gzh_name h -> gzh_comment h' = gzh_comment h ->
  gzh_extra_max h' = gzh_extra_max h -> gzh_name_max h' = gzh_name_max h -> gzh_comm_max h' = gzh_comm_max h -> hrel h h'.
Proof. intros h h' A B C D E F. unfold hrel. rewrite A, B, C, D, E, F. repeat split; apply bk_refl. Qed.


(** zmemcpy at an offset inside the buffer: the length is the larger of the two ends *)
Lemma length_buf_upd : forall l off src, 0 <= off <= Z.of_nat (length l) ->
  Z.of_nat (length (buf_upd l off src)) = Z.max (Z.of_nat (length l)) (off + Z.of_nat (length src)).
Proof. intros l off src H. unfold buf_upd. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** EXTRA's store (inflate.c:740-747): len below the cap, the copy length cut at the cap, or the wrapped sum *)
Lemma bk_extra_store : forall l len cap copy src, 0 <= len -> len < cap -> cap <= Z.of_nat (length l) ->
  Z.of_nat (length src) = Z.max 0 (if cap <? wrap32 (len + copy) then cap - len else copy) ->
  bk (Some l) (Some (buf_upd l len src)).
Proof.
  intros l len cap copy src L0 L1 L2 LS. exists l. split; [reflexivity|].
  pose proof (length_buf_upd l len src ltac:(lia)) as E.
  destruct (Z.ltb_spec cap (wrap32 (len + copy))) as [C|C].
  - left. apply Nat2Z.inj. lia.
  - destruct (Z_lt_le_dec copy 0) as [N|N]; [left; apply Nat2Z.inj; lia|].
    destruct (Z_lt_le_dec (len + copy) (2^32)) as [W|W].
    + rewrite wrap32_id in C by lia. left. apply Nat2Z.inj. lia.
    + right. split; lia.
Qed.

(** a loop invariant through [loopZ] *)
Lemma loopZ_inv : forall {A} (I : A -> Prop) n (step : A -> bool * A) a, I a -> (forall a, I a -> I (snd (step a))) ->
  I (loopZ n step a).
Proof.
  intros A I n step a H0 HS. unfold loopZ. rewrite iterZ_nat.
  assert (G : forall k a, I a ->
     I (match iterK_nat k (fun a => let '(c, a') := step a in if c then inl a' else inr a') a with inl a' => a' | inr b => b end)).
  { induction k as [|k IH]; intros a0 Ha; cbn [iterK_nat]; [exact Ha|].
    pose proof (HS a0 Ha) as H1. destruct (step a0) as [c a1]. cbn [snd] in H1.
    destruct c; [apply IH; exact H1| exact H1]. }
  apply G. exact H0.
Qed.

(** NAME / COMMENT's scan (inflate.c:764-770): every store is at an index below the cap, so inside the buffer *)
Definition scan_kept (buf : option (list Z)) (x : Z * Z * Z * option (list Z)) : Prop :=
  let '(_, _, _, b) := x in (buf = None -> b = None) /\ (forall l, buf = Some l -> exists l', b = Some l' /\ length l' = length l).
Lemma scan_store_kept : forall input next have dostore len buf max,
  (forall l, buf = Some l -> 0 < max <= Z.of_nat (length l)) ->
  scan_kept buf (InflateHead.scan_store input next have dostore len buf max).
Proof.
  intros input next have dostore len buf max HF. unfold InflateHead.scan_store.
  apply loopZ_inv; [split; [intros E; exact E| intros l E; exists l; split; [exact E| reflexivity]]|].
  intros [[[c0 n0] ln] b] (HN & HS). cbv beta iota zeta.
  destruct dostore, b as [lb|]; cbn [snd]; try (split; assumption).
  destruct (Z.ltb_spec ln max) as [LT|GE]; cbn [snd]; [| split; assumption].
  split; [intros E; discriminate (HN E)|].
  intros l E. destruct (HS l E) as (l' & D & LL). injection D as <-.
  eexists. split; [reflexivity|].
  destruct (HF l E) as (M0 & M1).
  apply Nat2Z.inj. unfold buf_upd. rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.

(* ===================================================================== *)
(** ** the arms *)

(** one step of a relation proof through an arm's text *)
Ltac hk1 :=
  match goal with
  | |- hk_at _ (InflateHead.hbind InflateHead.hgh _) => apply hk_bind_hgh; intros ?h
  | |- hk_at _ (InflateHead.hbind (InflateHead.hlift _) _) => apply hk_bind_hn; [apply hn_hlift| intros ?]
  | |- hk_at _ (InflateHead.hbind (InflateHead.hgs _) _) => apply hk_bind_hn; [apply hn_hgs| intros ?]
  | |- hk_at _ (InflateHead.hbind (InflateHead.hgr _) _) => apply hk_bind_hn; [apply hn_hgr| intros ?]
  | |- hk_at _ (InflateHead.hbind InflateHead.hgw _) => apply hk_bind_hn; [apply hn_hgw| intros ?]
  | |- hk_at _ (InflateHead.hbind (InflateHead.hus _) _) => apply hk_bind_hn; [apply hn_hus| intros ?]
  | |- hk_at _ (InflateHead.hbind (InflateHead.hur _) _) => apply hk_bind_hn; [apply hn_hur| intros ?]
  | |- hk_at _ (InflateHead.hbind _ _) => apply hk_bind; [| intros ?]
  | |- hk_at _ (InflateHead.hret _) => apply hk_hret
  | |- hk_at _ InflateHead.hleave => apply hk_hleave
  | |- hk_at _ (InflateHead.hlift _) => apply hn_hk, hn_hlift
  | |- hk_at _ (InflateHead.hus _) => apply hn_hk, hn_hus
  | |- hk_at _ (InflateHead.hur _) => apply hn_hk, hn_hur
  | |- hk_at _ (if ?c then _ else _) => destruct c
  | |- hk_ok _ => unfold hk_ok
  end.

(** the scalar stores keep every buffer and cap *)
Ltac hk_scalar := apply hk_head_upd; intros ?h ? ?; apply hrel_set_scalar; reflexivity.

Lemma hk_HCRC : hk_ok InflateHead.harm_HCRC.
Proof.
  unfold InflateHead.harm_HCRC. repeat (first [hk_scalar | hk1]).
Qed.

(** NAME / COMMENT's common body, for a field whose store keeps the other fields and the caps *)
Lemma hk_hname_like : forall flag getb getmax setb,
  (forall h b, bk (getb h) b -> hrel h (setb h b)) ->
  (forall h, hfit h -> forall l, getb h = Some l -> 0 < getmax h <= Z.of_nat (length l)) ->
  hk_ok (InflateHead.hname_like flag getb getmax setb).
Proof.
  intros flag getb getmax setb S1 S2. unfold InflateHead.hname_like. unfold hk_ok.
  apply hk_bind_hn; [apply hn_hgs| intros s].
  destruct (negb (Z.land (is_flags s) flag =? 0)).
  - apply hk_bind_hn; [apply hn_hgr| intros r].
    destruct (ir_have r =? 0); [apply hk_hret|].
    apply hk_bind_hn; [apply hn_hgw| intros w].
    apply hk_bind_hgh. intros h0. cbv zeta.
    destruct (InflateHead.scan_store (ic_input (w_c w)) (ir_next r) (ir_have r) (negb (is_head s =? 0)) (is_length s) (getb h0) (getmax h0))
      as [[[copy len] length] buf] eqn:SC.
    apply hk_bind.
    { destruct (negb (is_head s =? 0)) eqn:DS.
      - apply hk_bind; [| intros _; apply hn_hk, hn_hus].
        apply hk_head_upd. intros h' [_ ->] HF. apply S1.
        pose proof (scan_store_kept (ic_input (w_c w)) (ir_next r) (ir_have r) true (is_length s) (getb h0) (getmax h0) (S2 h0 HF)) as K.
        rewrite SC in K. cbn in K. destruct K as (KN & KS).
        destruct buf as [l'|]; [| exact I].
        destruct (getb h0) as [l|] eqn:G; [| discriminate (KN eq_refl)].
        destruct (KS l eq_refl) as (l2 & E2 & L2). injection E2 as <-. exists l. split; [reflexivity| left; exact L2].
      - apply hk_hret. }
    intros _. repeat hk1.
  - apply hk_bind; [| intros _; apply hk_hret].
    apply hk_head_upd. intros h' _ _. apply S1. exact I.
Qed.

Lemma hk_COMMENT : hk_ok InflateHead.harm_COMMENT.
Proof.
  unfold InflateHead.harm_COMMENT. unfold hk_ok. apply hk_bind.
  - apply hk_hname_like.
    + intros h b K. unfold hrel; cbn. repeat split; try apply bk_refl. exact K.
    + intros h (_ & _ & F) l E. unfold bfit in F. rewrite E in F. exact F.
  - intros ok. destruct ok; [| apply hk_hleave]. apply hk_bind_hn; [apply hn_hlift| intros _]. apply hk_HCRC.
Qed.

Lemma hk_NAME : hk_ok InflateHead.harm_NAME.
Proof.
  unfold InflateHead.harm_NAME. unfold hk_ok. apply hk_bind.
  - apply hk_hname_like.
    + intros h b K. unfold hrel; cbn. repeat split; try apply bk_refl. exact K.
    + intros h (_ & F & _) l E. unfold bfit in F. rewrite E in F. exact F.
  - intros ok. destruct ok; [| apply hk_hleave].
    apply hk_bind_hn; [apply hn_hus| intros _]. apply hk_bind_hn; [apply hn_hlift| intros _]. apply hk_COMMENT.
Qed.

Lemma hk_EXTRA : hk_ok InflateHead.harm_EXTRA.
Proof.
  unfold InflateHead.harm_EXTRA. unfold hk_ok.
  apply hk_bind_hn; [apply hn_hgs| intros s].
  apply hk_bind.
  - destruct (negb (Z.land (is_flags s) 1024 =? 0)); [| apply hk_hret].
    apply hk_bind_hn; [apply hn_hgr| intros r]. cbv zeta.
    apply hk_bind.
    + destruct (negb ((if ir_have r <? is_length s then ir_have r else is_length s) =? 0)); [| apply hk_hret].
      apply hk_bind_hgh. intros h0. apply hk_bind_hn; [apply hn_hgw| intros w].
      apply hk_bind.
      * destruct (negb (is_head s =? 0)); [| apply hk_hret].
        destruct (gzh_extra h0) as [l|] eqn:GE; [| apply hk_hret].
        cbv zeta. destruct (wrap32 (gzh_extra_len h0 - is_length s) <? gzh_extra_max h0) eqn:LT; [| apply hk_hret].
        apply hk_head_upd. intros h' [_ ->] HF.
        apply Z.ltb_lt in LT. destruct HF as (FE & _ & _). unfold bfit in FE. rewrite GE in FE.
        pose proof (wrap32_range (gzh_extra_len h0 - is_length s)) as WR.
        unfold hrel; cbn. repeat split; try apply bk_refl.
        rewrite GE. eapply bk_extra_store; [lia| exact LT| lia|].
        match goal with |- Z.of_nat (length (arr_slice ?a ?o ?n)) = _ => exact (arr_slice_length a o n) end.
      * intros _. repeat hk1.
    + intros _. repeat hk1.
  - intros ok. destruct ok; [| apply hk_hleave].
    apply hk_bind_hn; [apply hn_hus| intros _]. apply hk_bind_hn; [apply hn_hlift| intros _]. apply hk_NAME.
Qed.

Lemma hk_EXLEN : hk_ok InflateHead.harm_EXLEN.
Proof.
  unfold InflateHead.harm_EXLEN. unfold hk_ok.
  apply hk_bind_hn; [apply hn_hgs| intros s].
  apply hk_bind.
  - destruct (negb (Z.land (is_flags s) 1024 =? 0)).
    + repeat (first [hk_scalar | hk1]).
    + apply hk_head_upd. intros h _ _. unfold hrel; cbn. repeat split; try apply bk_refl.
  - intros _. apply hk_bind_hn; [apply hn_hlift| intros _]. apply hk_EXTRA.
Qed.

Lemma hk_OS : hk_ok InflateHead.harm_OS.
Proof.
  unfold InflateHead.harm_OS. unfold hk_ok.
  repeat (first [hk_scalar | apply hk_EXLEN | hk1]).
Qed.

Lemma hk_TIME : hk_ok InflateHead.harm_TIME.
Proof.
  unfold InflateHead.harm_TIME. unfold hk_ok.
  repeat (first [hk_scalar | apply hk_OS | hk1]).
Qed.

Lemma hk_FLAGS : hk_ok InflateHead.harm_FLAGS.
Proof.
  unfold InflateHead.harm_FLAGS. unfold hk_ok.
  repeat (first [hk_scalar | apply hk_TIME | hk1]).
Qed.

Lemma hk_HEAD : forall iv, hk_ok (InflateHead.harm_HEAD iv).
Proof.
  intros iv. unfold InflateHead.harm_HEAD. unfold hk_ok.
  repeat (first [hk_scalar | hk1]).
Qed.

Lemma hk_dispatch_h : forall iv flush, hk_ok (InflateHead.dispatch_h iv flush).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiHdKept ()) [] "##Lyp%1p'2g0000g001Qg001og003BS10g004hS11g005HS12g006fS13pB!sV&7BQ10Q10f0i201spB0120O2S14Q!sd$8[S15g009;S16Q11O1g00:TS17g00;1S18f0!s:$<OO2S19g00=jS1:f2O1Q15Q!s[&Q17Q!sQ+?IS1;O2g00@eS1<!sM;BES1=!sM$C`S1>!sM;E?S1?!sM$FXS1@!sM;H5S1A!sM$IQS1B!sM;K1S1C!sM$LMS1D!sM;MmS1E!sM$OHS1F!sM;PgS1G!sM$RES1H!sM;SgS1I!sM$UBS1Jg00VaS1KQ!w~$X<S1Lf2f1O2O2n010!s#$20000!s4h1!s4MS1M!y7%S1Ng00YZ!yR'!yM'!s6$9!u]$5g00ZiS1OQ11Q12Q!z2'!uz-f0Q1:f4!y?7!yT$;O2Q!y57!sC$=O2S1PQ!y-7!sF$?O2Q!x|7!sC$AO2Q!xr7!sC$CO2Q!xh7!sC$EO2Q!x^7!sC$GO2Q!xT7!sC$IO2Q1JQ!xE$Q1Lf4f3!x@~!x@JO3f0g00\7f3!t|+1!wB+5!s%$!x0B!wg63!wg&!wd83!wd&S1Q!wg83!wg?3!wg?3!wg?3!wg?3!wg75f4!wg~!wg<!wY&]GQ1P!wIJ!w+64O!{j>4!w%&S1R!w+84!w+?4!w+?4!w+?4!w+76f5!w+~!w+-!vv&^XQ1Q!vvJ!vY65O!z\>5!vV&S1S!vY85!vY?5!vY?5!vY77f6!vY{!vK&_hQ1R!vKJ!v-66O!y^>6!v'&S1T!v-86!v-?6!v-78f7!v-m!ux&a6Q1S!uxJ!u[67!x`?7!uX&S1U!u[87!u[79f8!u[_!uM&bGQ1T!uMJ!u068!wb?8!u,&S1V!u00:f9!u0Q!tz&cXQ1U!tzJ!t]69!vd7;f:O2S1WO2S1X!tRFdhQ1V!tRJ!t5-<f;!ui5!sy&f;g00gK!sr4Xg00hY!s=$WO2O4i211bn01121!sh'pB2121!s:D1!s:D1!s:~1!vG7MO3e!#D[%7g00ijS1Y!#Fe$k8Q10!sV$4Q1NO4O2eQ!sB'lSf1f0O2O2ei225flush!sl$2i232iv!s2$3o").
Qed.

(** the [for (;;) switch]: the fuel loop over dispatch_h keeps the relation *)
Lemma hk_inf_loop_h : forall iv flush x, hfit (snd x) ->
  let '(_, x') := InflateHead.inf_loop_h iv flush x in hrel (snd x) (snd x') /\ hfit (snd x').
Proof.
  intros iv flush x HF. unfold InflateHead.inf_loop_h. rewrite iterZ_nat.
  assert (G : forall k y, hrel (snd x) (snd y) -> hfit (snd y) ->
    let '(_, x') := match iterK_nat k (fun x0 => match InflateHead.dispatch_h iv flush x0 with
                                                 | InflateHead.HRun _ x' => inl x'
                                                 | InflateHead.HLeave x' => inr (SLeave, x')
                                                 | InflateHead.HRet rc x' => inr (SRet rc, x')
                                                 end) y with
                    | inl a' => (SLeave, a')
                    | inr b => b
                    end in hrel (snd x) (snd x') /\ hfit (snd x')).
  { induction k as [|k IH]; intros y R F; cbn [iterK_nat]; [exact (conj R F)|].
    pose proof (hk_dispatch_h iv flush y I F) as D.
    destruct (InflateHead.dispatch_h iv flush y) as [a y'|y'|rc y']; cbn [hres_hdr] in D.
    - apply IH; [eapply hrel_trans; eassumption| eapply hfit_hrel; eassumption].
    - split; [eapply hrel_trans; eassumption| eapply hfit_hrel; eassumption].
    - split; [eapply hrel_trans; eassumption| eapply hfit_hrel; eassumption]. }
  apply G; [apply hrel_refl| exact HF].
Qed.

(* ===================================================================== *)
(** ** THE LEMMA: inflate's output header keeps the input's buffers (ZtLawsU r2's bufs_kept) *)
Theorem inflate_hm_bufs_kept : forall iv St (hk : zhooks St) s zc flush hd g r g',
  InflateHead.inflate_hm iv hk s zc flush hd g = MRet (r, g') -> hfit hd -> hshort (snd r) -> hbufs_kept hd (snd r).
Proof.
  intros iv St hk s zc flush hd g r g' H HF HS. apply hrel_short; [| exact HS].
  unfold InflateHead.inflate_hm in H. destruct (inflateStateCheck s).
  - unfold ZIface.sret in H. injection H as <- _. apply hrel_refl.
  - cbv zeta in H.
    match type of H with context [InflateHead.inf_loop_h ?a ?b ?c] =>
      pose proof (hk_inf_loop_h a b c HF) as K; destruct (InflateHead.inf_loop_h a b c) as [stop [w1 hd1]] eqn:L
    end.
    cbn [snd] in K. destruct K as (R & _).
    destruct stop as [|rc].
    + unfold ZIface.sbind, ZIface.sret in H.
      match type of H with Prog.mbind ?m _ = _ => destruct m as [[r0 g0]|bs k|c|k] eqn:LV end;
        cbn [Prog.mbind] in H; try discriminate H.
      injection H as <- _. exact R.
    + unfold ZIface.sret in H. injection H as <- _. exact R.
Qed.
