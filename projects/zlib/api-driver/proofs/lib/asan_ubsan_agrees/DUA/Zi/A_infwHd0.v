(*         (HD0,          ; text fitted by g-residue       ,           ): with no header (is_head s = 0), inflate gives
   the gz_header record back unchanged: [inflate_hm_hd0], the exact text of g-residue's case R Section hypothesis HD0
   (A_infwR / A_infwRtop). A model lemma over spec/zmodel/InflateHead, under any hooks.
   How: an invariant of the header monad, [hz m]: from any world whose state has head 0, m ends in a world whose state
   still has head 0, with the header record untouched. head_upd is a no-op at head 0 (InflateHead line 91); every other
   header-arm action reads, or runs an InflateArms action through hlift, and an InflateArms action keeps the head
   pointer because it commutes with it (InflatePHead.hob, closed by InflatePHead's own hob_t). The arms are ZiHdKept's
   (pc-inflate's hk framework for U) with this invariant in place of its relation; the loop is InflatePHead.iterZ_rel. *)
From Stdlib Require Import ZArith Lia Bool List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms GzHeader Inflate
     InflateHead InflatePHead.
Local Open Scope Z_scope.

(** the world a step of the header monad ends in *)
Definition hres_x {A} (r : hres A) : hw := match r with HRun _ x => x | HLeave x => x | HRet _ x => x end.

(** [m] keeps head 0 and the record *)
Definition hz {A} (m : AMH A) : Prop :=
  forall x, is_head (w_s (fst x)) = 0 -> snd (hres_x (m x)) = snd x /\ is_head (w_s (fst (hres_x (m x)))) = 0.

Lemma hz_hret : forall {A} (a : A), hz (hret a).
Proof. intros A a x H. split; [reflexivity| exact H]. Qed.
Lemma hz_hleave : forall {A}, hz (@hleave A).
Proof. intros A x H. split; [reflexivity| exact H]. Qed.
Lemma hz_hgs : forall {A} (f : inflate_state -> A), hz (hgs f).
Proof. intros A f x H. split; [reflexivity| exact H]. Qed.
Lemma hz_hgr : forall {A} (f : iregs -> A), hz (hgr f).
Proof. intros A f x H. split; [reflexivity| exact H]. Qed.
Lemma hz_hgw : hz hgw.
Proof. intros x H. split; [reflexivity| exact H]. Qed.
Lemma hz_hgh : hz hgh.
Proof. intros x H. split; [reflexivity| exact H]. Qed.
Lemma hz_head_upd : forall f, hz (head_upd f).
Proof.
  intros f [w h] H. unfold head_upd. cbn [fst] in H. rewrite H. cbn. split; [reflexivity| exact H].
Qed.
Lemma hz_bind : forall {A B} (m : AMH A) (f : A -> AMH B), hz m -> (forall a, hz (f a)) -> hz (hbind m f).
Proof.
  intros A B m f HM HF x H. unfold hbind. pose proof (HM x H) as (E & H').
  destruct (m x) as [a x'|x'|rc x'] eqn:Em; cbn [hres_x] in E, H' |- *.
  - destruct (HF a x' H') as (E2 & H2). split; [rewrite E2; exact E| exact H2].
  - split; [exact E| exact H'].
  - split; [exact E| exact H'].
Qed.

(** an InflateArms action that commutes with the head pointer keeps it *)
Lemma whd_eta20 : forall w, whd w (is_head (w_s w)) = w.
Proof. intros [[] c r]. reflexivity. Qed.
Lemma hob_keep20 : forall {A} (m : AM A) w, hob m ->
  match m w with ARun _ w' => is_head (w_s w') = is_head (w_s w) | ALeave w' => is_head (w_s w') = is_head (w_s w)
               | ARet _ w' => is_head (w_s w') = is_head (w_s w) end.
Proof.
  intros A m w HB. pose proof (HB w (is_head (w_s w))) as E. rewrite whd_eta20 in E.
  destruct (m w) as [a w'|w'|rc w']; cbn in E; injection E; intros E'; rewrite E'; destruct w' as [[] c r]; reflexivity.
Qed.
Lemma hz_hlift : forall {A} (m : AM A), hob m -> hz (hlift m).
Proof.
  intros A m HB [w h] H. cbn [fst] in H. unfold hlift. pose proof (hob_keep20 m w HB) as K.
  destruct (m w) as [a w'|w'|rc w']; cbn [hres_x fst snd]; (split; [reflexivity| rewrite K; exact H]).
Qed.

(** one step of the invariant through an arm's text *)
Ltac hz1 :=
  match goal with
  | |- hz (hbind _ _) => apply hz_bind; [| intros ?]
  | |- hz (hret _) => apply hz_hret
  | |- hz hleave => apply hz_hleave
  | |- hz (hgs _) => apply hz_hgs
  | |- hz (hgr _) => apply hz_hgr
  | |- hz hgw => apply hz_hgw
  | |- hz hgh => apply hz_hgh
  | |- hz (head_upd _) => apply hz_head_upd
  | |- hz (hlift _) => apply hz_hlift; hob_t
  | |- hz (hus _) => unfold hus; apply hz_hlift; hob_t
  | |- hz (hur _) => unfold hur; apply hz_hlift; hob_t
  | |- hz (if ?c then _ else _) => destruct c
  | |- hz (match ?e with Some _ => _ | None => _ end) => destruct e
  | |- hz (match ?e with pair _ _ => _ end) => destruct e
  end.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hz_HCRC : hz harm_HCRC.
  Proof. unfold harm_HCRC. repeat hz1. Qed.
  Lemma hz_hname_like : forall flag getb getmax setb, hz (hname_like flag getb getmax setb).
  Proof. intros. unfold hname_like. repeat (cbv zeta; hz1). Qed.
  Lemma hz_COMMENT : hz harm_COMMENT.
  Proof. unfold harm_COMMENT. apply hz_bind; [apply hz_hname_like| intros ok]. destruct ok; repeat first [exact hz_HCRC| hz1]. Qed.
  Lemma hz_NAME : hz harm_NAME.
  Proof. unfold harm_NAME. apply hz_bind; [apply hz_hname_like| intros ok]. destruct ok; repeat first [exact hz_COMMENT| hz1]. Qed.
  Lemma hz_EXTRA : hz harm_EXTRA.
  Proof. unfold harm_EXTRA. repeat first [exact hz_NAME| progress cbv zeta| hz1]. Qed.
  Lemma hz_EXLEN : hz harm_EXLEN.
  Proof. unfold harm_EXLEN. repeat first [exact hz_EXTRA| hz1]. Qed.
  Lemma hz_OS : hz harm_OS.
  Proof. unfold harm_OS. repeat first [exact hz_EXLEN| hz1]. Qed.
  Lemma hz_TIME : hz harm_TIME.
  Proof. unfold harm_TIME. repeat first [exact hz_OS| hz1]. Qed.
  Lemma hz_FLAGS : hz harm_FLAGS.
  Proof. unfold harm_FLAGS. repeat first [exact hz_TIME| hz1]. Qed.
  Lemma hz_HEAD : hz (harm_HEAD iv).
  Proof. unfold harm_HEAD. repeat first [progress cbv zeta| hz1]. Qed.
  Lemma hz_dispatch_h : hz (dispatch_h iv flush).
  Proof.
    pose proof (hob_dispatch iv flush) as HD.
    unfold dispatch_h. apply hz_bind; [apply hz_hgs| intros s]. cbv zeta.
    repeat (apply hz_HEAD || apply hz_FLAGS || apply hz_TIME || apply hz_OS || apply hz_EXLEN || apply hz_EXTRA
            || apply hz_NAME || apply hz_COMMENT || apply hz_HCRC || (apply hz_hlift; exact HD)
            || match goal with |- hz (if ?c then _ else _) => destruct c end).
  Qed.

  (** the loop keeps head 0 and the record *)
  Lemma hz_inf_loop_h : forall x, is_head (w_s (fst x)) = 0 ->
    snd (snd (inf_loop_h iv flush x)) = snd x /\ is_head (w_s (fst (snd (inf_loop_h iv flush x)))) = 0.
  Proof.
    intros x H. unfold inf_loop_h.
    set (I := fun y : hw => snd y = snd x /\ is_head (w_s (fst y)) = 0).
    match goal with |- context [iterZ ?n ?f ?d x] =>
      pose proof (iterZ_rel (fun a a' => a = a' /\ I a) (fun b b' => b = b' /\ I (snd b)) n f f d d x x) as IR end.
    refine (proj2 (IR _ _ _)).
    - intros a a' (<- & Ia). destruct Ia as (Ea & Ha).
      pose proof (hz_dispatch_h a Ha) as (E1 & H1).
      cbv beta. destruct (dispatch_h iv flush a) as [u y|y|rc y]; cbn [hres_x] in E1, H1; cbv iota;
        (split; [reflexivity| unfold I; cbn [fst snd]; split; [rewrite E1; exact Ea| exact H1]]).
    - intros a a' (<- & Ia). split; [reflexivity| exact Ia].
    - split; [reflexivity| split; [reflexivity| exact H]].
  Qed.
End Arms.

(** HD0 (g-residue's text,       ): with no header, inflate gives the record back unchanged *)
Theorem inflate_hm_hd0 : forall iv St (hk : zhooks St) s zc fl hd g r g',
  InflateHead.inflate_hm iv hk s zc fl hd g = Prog.MRet (r, g') -> is_head s = 0 -> snd r = hd.
Proof.
  intros iv St hk s zc fl hd g r g' RUN H0. unfold InflateHead.inflate_hm in RUN.
  destruct (inflateStateCheck s).
  - unfold sret in RUN. injection RUN as <- _. reflexivity.
  - set (w := wset_r _ _) in RUN.
    assert (HW : is_head (w_s w) = 0).
    { subst w. destruct (is_mode s =? TYPE); destruct s; cbn in *; exact H0. }
    pose proof (hz_inf_loop_h iv fl (w, hd) HW) as (E & _).
    destruct (inf_loop_h iv fl (w, hd)) as [stop [w' hd']]. cbn [fst snd] in E. subst hd'.
    destruct stop as [|rc].
    + unfold sbind in RUN. destruct (inf_leave_h hk fl w' g) as [[a g1]|bs k|c|k]; cbn [mbind] in RUN;
        try discriminate RUN.
      unfold sret in RUN. injection RUN as <- _. reflexivity.
    + unfold sret in RUN. injection RUN as <- _. reflexivity.
Qed.
