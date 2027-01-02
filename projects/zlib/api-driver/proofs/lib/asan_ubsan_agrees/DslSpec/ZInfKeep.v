(* [comment removed for export]















 *)

From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate GzHeader InflateHead.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZInfKeep () := KReplay.lz_vm "##[cI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s00C9!t%Z7DslSpec8ZInfKeep7fres_okC!t{w6dodistK!xw15Logic4True01K!yZ@1!yZ<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4landC!y7x7code_opK!y/?2!sD=8positive!sKI3!t6@1!}V<4bool!z_z5fstep00!wb=ltb!wDl6ZIface6wrap32!tB=sub!{Hx5f_out!t%zdrop!t%x9fset_dis!u0y6f_bits!|qy9!|q$!t-}8!t-$val!}7G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmas!#:`x5x_beg!#9|<and!#3_x7x_whave!wSyx_saneK!#8N}2!v4yfset_!#5lm!~Y03BAD!#?v;6option!~Qn!#:Z%QMSG_invalid!}6$ance_too_far_back!wn~!#4py9copy_tail!t,x;!t,$while3!}4|nex!#5ax4f_!#=n~_from!yIx7fromptr!yKz7x_wsiz!#5Ix5f_len!u-y!zL$!xAz8!xA$len!x@~tr!#7Uy8!v8$do3!#7Vx!#N+$at!t+y;is_distcode!#8BrI!#8B7code!#S272or!#O43!s@&eq00!uvy4TYPEK!tC;!#TgA2".
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ######################################################################## *)
(** * PART A — vendored from spec/zmodel/InflateHeadEq.v (mz), verbatim     *)
(* ######################################################################## *)
(* ======================================================================== *)
(** ** vocabulary *)
(* ======================================================================== *)

Definition res_w {A} (r : ares A) : iw :=
  match r with ARun _ w => w | ALeave w => w | ARet _ w => w end.

(** an [AM] action that never changes [is_head] *)
Definition keeps_head {A} (m : AM A) : Prop :=
  forall w, is_head (w_s (res_w (m w))) = is_head (w_s w).

(** [mh] is [m] lifted, on worlds without a header struct *)
Definition hsim {A} (mh : AMH A) (m : AM A) : Prop :=
  forall w h, is_head (w_s w) = 0 -> mh (w, h) = hlift m (w, h).

(* ---- keeps_head kit ---- *)
Lemma keeps_ret : forall {A} (a : A), keeps_head (aret a).
Proof. intros A a w; reflexivity. Qed.
Lemma keeps_leave : forall {A}, keeps_head (@aleave A).
Proof. intros A w; reflexivity. Qed.
Lemma keeps_return : forall {A} rc, keeps_head (@areturn A rc).
Proof. intros A rc w; reflexivity. Qed.
Lemma keeps_bind : forall {A B} (m : AM A) (f : A -> AM B),
  keeps_head m -> (forall a, keeps_head (f a)) -> keeps_head (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w).
  destruct (m w) as [a w'|w'|rc w']; cbn in Hm |- *; [rewrite <- Hm; apply Hf | exact Hm | exact Hm].
Qed.
Lemma keeps_gs : forall {A} (f : inflate_state -> A), keeps_head (gs f).
Proof. intros A f w; reflexivity. Qed.
Lemma keeps_gr : forall {A} (f : iregs -> A), keeps_head (gr f).
Proof. intros A f w; reflexivity. Qed.
Lemma keeps_gc : forall {A} (f : icall -> A), keeps_head (gc f).
Proof. intros A f w; reflexivity. Qed.
Lemma keeps_aget : keeps_head aget.
Proof. intros w; reflexivity. Qed.
Lemma keeps_ur : forall f, keeps_head (ur f).
Proof. intros f w; reflexivity. Qed.
Lemma keeps_uc : forall f, keeps_head (uc f).
Proof. intros f w; reflexivity. Qed.
Lemma keeps_us : forall f, (forall s, is_head (f s) = is_head s) -> keeps_head (us f).
Proof. intros f H w. cbn. apply H. Qed.
Lemma keeps_amodify : forall f, (forall w, is_head (w_s (f w)) = is_head (w_s w)) -> keeps_head (amodify f).
Proof. intros f H w. cbn. apply H. Qed.

(** the state setters the header arms use (all but [iset_head]) *)
Lemma ih_mode : forall s v, is_head (iset_mode s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_check : forall s v, is_head (iset_check s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_flags : forall s v, is_head (iset_flags s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_length : forall s v, is_head (iset_length s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_wbits : forall s v, is_head (iset_wbits s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_dmax : forall s v, is_head (iset_dmax s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_hold : forall s v, is_head (iset_hold s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_bits : forall s v, is_head (iset_bits s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.

Lemma keeps_PULLBYTE : keeps_head PULLBYTE.
Proof. intros w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.
Lemma keeps_NEEDBITS_k : forall k n, keeps_head (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k].
  - apply keeps_ret.
  - apply keeps_bind; [apply keeps_gr|]. intros bits. destruct (bits <? n); [|apply keeps_ret].
    apply keeps_bind; [apply keeps_PULLBYTE | intros; apply IH].
Qed.
Lemma keeps_NEEDBITS : forall n, keeps_head (NEEDBITS n).
Proof. intros n. apply keeps_NEEDBITS_k. Qed.
Lemma keeps_BITS : forall n, keeps_head (BITS n). Proof. intros n. apply keeps_gr. Qed.
Lemma keeps_HOLD : keeps_head HOLD. Proof. apply keeps_gr. Qed.
Lemma keeps_DROPBITS : forall n, keeps_head (DROPBITS n). Proof. intros n. apply keeps_ur. Qed.
Lemma keeps_INITBITS : keeps_head INITBITS. Proof. apply keeps_ur. Qed.
Lemma keeps_set_mode : forall m, keeps_head (set_mode m). Proof. intros m. apply keeps_us. intros s0; cbn beta; apply ih_mode. Qed.
Lemma keeps_set_msg : forall m, keeps_head (set_msg m). Proof. intros m. apply keeps_uc. Qed.
Lemma keeps_go_bad : forall m, keeps_head (go_bad m).
Proof. intros m. apply keeps_bind; [apply keeps_set_msg | intros; apply keeps_set_mode]. Qed.
Lemma keeps_set_adler_check : forall v, keeps_head (set_adler_check v).
Proof. intros v. apply keeps_bind; [apply keeps_us; intros s0; cbn beta; apply ih_check | intros; apply keeps_uc]. Qed.
Lemma keeps_CRC2 : forall v, keeps_head (CRC2 v). Proof. intros v. apply keeps_us. intros s0; cbn beta; apply ih_check. Qed.
Lemma keeps_CRC4 : forall v, keeps_head (CRC4 v). Proof. intros v. apply keeps_us. intros s0; cbn beta; apply ih_check. Qed.
Lemma keeps_crc_input : forall n, keeps_head (crc_input n).
Proof. intros n w. unfold crc_input. cbn [res_w wset_s w_s]. apply ih_check. Qed.
Lemma keeps_aux : forall iv f, (forall s, is_head (f s) = is_head s) -> keeps_head (aux iv f).
Proof. intros iv f H. unfold aux. destruct (iv_aux iv); [apply keeps_us; exact H | apply keeps_ret]. Qed.
Lemma keeps_if : forall {A} (b : bool) (m1 m2 : AM A), keeps_head m1 -> keeps_head m2 -> keeps_head (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

(* ---- hsim kit ---- *)
Lemma hsim_lift : forall {A} (m : AM A), hsim (hlift m) m.
Proof. intros A m w h H; reflexivity. Qed.
Lemma hsim_ret : forall {A} (a : A), hsim (hret a) (aret a).
Proof. intros A a w h H; reflexivity. Qed.
Lemma hsim_leave : forall {A}, hsim (@hleave A) (@aleave A).
Proof. intros A w h H; reflexivity. Qed.

Lemma hlift_run : forall {A} (m : AM A) w h,
  hlift m (w, h) = match m w with ARun a w' => HRun a (w', h) | ALeave w' => HLeave (w', h) | ARet rc w' => HRet rc (w', h) end.
Proof. reflexivity. Qed.

(** bind: the lifted action keeps [is_head], so the continuation hypothesis
    is available at the intermediate world *)
Lemma hsim_bind : forall {A B} (mh : AMH A) (m : AM A) (fh : A -> AMH B) (f : A -> AM B),
  hsim mh m -> keeps_head m -> (forall a, hsim (fh a) (f a)) ->
  hsim (hbind mh fh) (abind m f).
Proof.
  intros A B mh m fh f Hm Km Hf w h H.
  unfold hbind. rewrite (Hm w h H). rewrite !hlift_run. unfold abind.
  specialize (Km w). destruct (m w) as [a w'|w'|rc w']; cbn in Km; try reflexivity.
  rewrite (Hf a w' h) by (rewrite Km; exact H). apply hlift_run.
Qed.

(** [do s <- gs id ; ..]: the continuation may use [is_head s = 0] *)
Lemma hsim_gs : forall {B} (fh : inflate_state -> AMH B) (f : inflate_state -> AM B),
  (forall s, is_head s = 0 -> hsim (fh s) (f s)) ->
  hsim (hbind (hgs (fun s => s)) fh) (abind (gs (fun s => s)) f).
Proof.
  intros B fh f Hf w h H. unfold hbind, abind. cbn [hgs gs fst w_s].
  rewrite (Hf (w_s w) H w h H). reflexivity.
Qed.

Lemma hsim_hgs_drop : forall {B} (fh : inflate_state -> AMH B) (k : AM B),
  (forall s, is_head s = 0 -> hsim (fh s) k) ->
  hsim (hbind (hgs (fun s => s)) fh) k.
Proof. intros B fh k Hf w h H. unfold hbind. cbn [hgs fst w_s]. apply Hf; assumption. Qed.

Lemma hsim_gr : forall {A B} (g : iregs -> A) (fh : A -> AMH B) (f : A -> AM B),
  (forall a, hsim (fh a) (f a)) ->
  hsim (hbind (hgr g) fh) (abind (gr g) f).
Proof.
  intros A B g fh f Hf w h H. unfold hbind, abind. cbn [hgr gr fst]. apply Hf. exact H.
Qed.

(** extra binds on the lifted side that are no-ops / pure reads *)
Lemma hsim_head_upd_seq : forall {B} f (kh : AMH B) (k : AM B),
  hsim kh k -> hsim (hbind (head_upd f) (fun _ => kh)) k.
Proof.
  intros B f kh k Hk w h H. unfold hbind, head_upd. rewrite H. cbn [Z.eqb]. apply Hk. exact H.
Qed.
Lemma hsim_head_upd : forall f, hsim (head_upd f) (aret tt).
Proof. intros f w h H. unfold head_upd. rewrite H. reflexivity. Qed.
Lemma hsim_hgh : forall {B} (fh : gz_header -> AMH B) (k : AM B),
  (forall hd, hsim (fh hd) k) -> hsim (hbind hgh fh) k.
Proof. intros B fh k Hf w h H. unfold hbind. cbn [hgh snd]. apply Hf. exact H. Qed.
Lemma hsim_hgw : forall {B} (fh : iw -> AMH B) (k : AM B),
  (forall w0, hsim (fh w0) k) -> hsim (hbind hgw fh) k.
Proof. intros B fh k Hf w h H. unfold hbind. cbn [hgw fst]. apply Hf. exact H. Qed.
Lemma hsim_hgw_aget : forall {B} (fh : iw -> AMH B) (f : iw -> AM B),
  (forall w0, is_head (w_s w0) = 0 -> hsim (fh w0) (f w0)) -> hsim (hbind hgw fh) (abind aget f).
Proof. intros B fh f Hf w h H. unfold hbind, abind. cbn [hgw aget fst]. apply Hf; assumption. Qed.

Lemma hsim_seq_ret : forall {B} (kh : AMH B) (k : AM B),
  hsim kh k -> hsim (hbind (hret tt) (fun _ => kh)) k.
Proof. intros B kh k Hk w h H. unfold hbind. cbn [hret]. apply Hk. exact H. Qed.

Lemma hsim_if : forall {A} (b : bool) (m1 m2 : AMH A) (n1 n2 : AM A),
  hsim m1 n1 -> hsim m2 n2 -> hsim (if b then m1 else m2) (if b then n1 else n2).
Proof. intros A [|]; intros; assumption. Qed.

(** [hus]/[hur]/[hlift _] steps *)
Lemma hsim_hus : forall f, hsim (hus f) (us f). Proof. intros f. apply hsim_lift. Qed.
Lemma hsim_hur : forall f, hsim (hur f) (ur f). Proof. intros f. apply hsim_lift. Qed.

(* ======================================================================== *)
(** ** the arms *)
(* ======================================================================== *)

Local Ltac keeps :=
  repeat first [ apply keeps_NEEDBITS | apply keeps_HOLD | apply keeps_BITS | apply keeps_DROPBITS
               | apply keeps_INITBITS | apply keeps_set_mode | apply keeps_go_bad | apply keeps_set_adler_check
               | apply keeps_CRC2 | apply keeps_CRC4 | apply keeps_crc_input | apply keeps_PULLBYTE
               | apply keeps_gs | apply keeps_gr | apply keeps_gc | apply keeps_aget | apply keeps_ur | apply keeps_uc
               | apply keeps_ret | apply keeps_leave | apply keeps_return
               | (apply keeps_aux; intros ?s0; cbn beta; first [apply ih_dmax | apply ih_mode])
               | (apply keeps_us; intros ?s0; cbn beta; first [apply ih_mode | apply ih_check | apply ih_flags | apply ih_length
                                                | apply ih_wbits | apply ih_dmax | apply ih_hold | apply ih_bits])
               | apply keeps_if
               | (apply keeps_bind; [|intros]) ].

(** [loopZ] commutes with a step-respecting map (used for scan_store vs scan_zero) *)
Lemma iterK_nat_map : forall {A B} (phi : A -> B) (stA : A -> bool * A) (stB : B -> bool * B),
  (forall a, stB (phi a) = (fst (stA a), phi (snd (stA a)))) ->
  forall k a,
    iterK_nat k (fun b => let '(c, b') := stB b in if c then inl b' else inr b') (phi a)
    = match iterK_nat k (fun a => let '(c, a') := stA a in if c then inl a' else inr a') a with
      | inl x => inl (phi x) | inr y => inr (phi y) end.
Proof.
  intros A B phi stA stB H. induction k as [|k IH]; intros a; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (stA a) as [c a']; cbn [fst snd]. destruct c; [apply IH | reflexivity].
Qed.
Lemma loopZ_map : forall {A B} (phi : A -> B) n (stA : A -> bool * A) (stB : B -> bool * B) a,
  (forall a, stB (phi a) = (fst (stA a), phi (snd (stA a)))) ->
  loopZ n stB (phi a) = phi (loopZ n stA a).
Proof.
  intros A B phi n stA stB a H. unfold loopZ. rewrite !iterZ_nat, (iterK_nat_map phi stA stB H).
  destruct (iterK_nat _ _ a); reflexivity.
Qed.

Lemma scan_store_false : forall input next have length buf max,
  scan_store input next have false length buf max
  = (fst (scan_zero input next have), snd (scan_zero input next have), length, buf).
Proof.
  intros input next have length buf max. unfold scan_store, scan_zero.
  set (phi := fun cl : Z * Z => let '(copy, len) := cl in (copy, len, length, buf)).
  match goal with |- loopZ _ ?stB _ = _ => set (SB := stB) end.
  match goal with |- _ = (fst (loopZ _ ?stA _), _, _, _) => set (SA := stA) end.
  change (0, 0, length, buf) with (phi (0, 0)).
  rewrite (loopZ_map phi have SA SB).
  - destruct (loopZ have SA (0, 0)) as [c l]; reflexivity.
  - intros [copy len]. subst SA SB phi. cbn [fst snd]. reflexivity.
Qed.

Lemma hsim_hgs_gs : forall {A} (f : inflate_state -> A), hsim (hgs f) (gs f).
Proof. intros A f w h H; reflexivity. Qed.
Lemma hsim_hgr_gr : forall {A} (f : iregs -> A), hsim (hgr f) (gr f).
Proof. intros A f w h H; reflexivity. Qed.

Local Ltac hstep :=
  lazymatch goal with
  | |- hsim (hbind (head_upd _) _) _ => apply hsim_head_upd_seq
  | |- hsim (hbind (hret tt) _) _ => apply hsim_seq_ret
  | |- hsim (head_upd _) (aret _) => apply hsim_head_upd
  | |- hsim (hlift _) _ => apply hsim_lift
  | |- hsim (hret _) (aret _) => apply hsim_ret
  | |- hsim hleave aleave => apply hsim_leave
  | |- hsim (hus _) (us _) => apply hsim_hus
  | |- hsim (hur _) (ur _) => apply hsim_hur
  | |- hsim (hgs _) (gs _) => apply hsim_hgs_gs
  | |- hsim (hgr _) (gr _) => apply hsim_hgr_gr
  | |- hsim (hbind (hgs _) _) (abind (gs _) _) =>
      let s := fresh "s" in let H := fresh "Hs" in
      apply hsim_gs; intros s H; rewrite ?H; cbn [Z.eqb negb]
  | |- hsim (hbind (hgs _) _) _ =>
      let s := fresh "s" in let H := fresh "Hs" in
      apply hsim_hgs_drop; intros s H; rewrite ?H; cbn [Z.eqb negb]
  | |- hsim (hbind (hgr _) _) (abind (gr _) _) => let r := fresh "r" in apply hsim_gr; intros r
  | |- hsim (hbind hgw _) (abind aget _) => let w := fresh "w" in let H := fresh "Hw" in apply hsim_hgw_aget; intros w H
  | |- hsim (hbind hgw _) _ => let w := fresh "w" in apply hsim_hgw; intros w
  | |- hsim (hbind hgh _) _ => let h := fresh "hd" in apply hsim_hgh; intros h
  | |- hsim (if _ then _ else _) (if _ then _ else _) => apply hsim_if
  | |- hsim (hbind _ _) (abind _ _) => apply hsim_bind; [ | keeps | intros ? ]
  end.
Local Ltac hsteps := repeat hstep.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma hsim_HCRC : hsim harm_HCRC arm_HCRC.
  Proof. unfold harm_HCRC, arm_HCRC. hsteps. Qed.

  Lemma hsim_name_like : forall flag getb getmax setb,
    hsim (hname_like flag getb getmax setb) (name_like flag).
  Proof.
    intros flag getb getmax setb. unfold hname_like, name_like.
    apply hsim_gs; intros s Hs; rewrite Hs; cbn [Z.eqb negb].
    apply hsim_if; [| hsteps].
    apply hsim_gr; intros r. apply hsim_if; [hsteps|].
    apply hsim_hgw_aget; intros w0 Hw0. apply hsim_hgh; intros hd.
    rewrite scan_store_false. destruct (scan_zero _ _ _) as [copy len]. cbn [fst snd].
    hsteps.
  Qed.

  Lemma hsim_COMMENT : hsim harm_COMMENT arm_COMMENT.
  Proof.
    unfold harm_COMMENT, arm_COMMENT.
    apply hsim_bind; [apply hsim_name_like | | intros ok].
    - unfold name_like. keeps. destruct (scan_zero _ _ _); keeps.
    - apply hsim_if; [|apply hsim_leave]. hsteps. apply hsim_HCRC.
  Qed.

  Lemma hsim_NAME : hsim harm_NAME arm_NAME.
  Proof.
    unfold harm_NAME, arm_NAME.
    apply hsim_bind; [apply hsim_name_like | | intros ok].
    - unfold name_like. keeps. destruct (scan_zero _ _ _); keeps.
    - apply hsim_if; [|apply hsim_leave]. hsteps. apply hsim_COMMENT.
  Qed.

  Lemma hsim_EXTRA : hsim harm_EXTRA arm_EXTRA.
  Proof.
    unfold harm_EXTRA, arm_EXTRA. hsteps. apply hsim_NAME.
  Qed.

  Lemma hsim_EXLEN : hsim harm_EXLEN arm_EXLEN.
  Proof. unfold harm_EXLEN, arm_EXLEN. hsteps. apply hsim_EXTRA. Qed.

  Lemma hsim_OS : hsim harm_OS arm_OS.
  Proof. unfold harm_OS, arm_OS. hsteps. apply hsim_EXLEN. Qed.

  Lemma hsim_TIME : hsim harm_TIME arm_TIME.
  Proof. unfold harm_TIME, arm_TIME. hsteps. apply hsim_OS. Qed.

  Lemma hsim_FLAGS : hsim harm_FLAGS arm_FLAGS.
  Proof. unfold harm_FLAGS, arm_FLAGS. hsteps. apply hsim_TIME. Qed.

  Lemma hsim_HEAD : hsim (harm_HEAD iv) (arm_HEAD iv).
  Proof. unfold harm_HEAD, arm_HEAD. hsteps. Qed.

  Lemma hsim_dispatch : hsim (dispatch_h iv flush) (dispatch iv flush).
  Proof.
    intros w h H. unfold dispatch_h, dispatch. unfold hbind at 1. cbn [hgs fst].
    rewrite !hlift_run. unfold abind. cbn [gs].
    Ltac one L H := rewrite <- hlift_run; apply L; exact H.
    destruct (is_mode (w_s w) =? HEAD) eqn:E1; [one hsim_HEAD H|].
    destruct (is_mode (w_s w) =? FLAGS) eqn:E2; [one hsim_FLAGS H|].
    destruct (is_mode (w_s w) =? TIME) eqn:E3; [one hsim_TIME H|].
    destruct (is_mode (w_s w) =? OS) eqn:E4; [one hsim_OS H|].
    destruct (is_mode (w_s w) =? EXLEN) eqn:E5; [one hsim_EXLEN H|].
    destruct (is_mode (w_s w) =? EXTRA) eqn:E6; [one hsim_EXTRA H|].
    destruct (is_mode (w_s w) =? NAME) eqn:E7; [one hsim_NAME H|].
    destruct (is_mode (w_s w) =? COMMENT) eqn:E8; [one hsim_COMMENT H|].
    destruct (is_mode (w_s w) =? HCRC) eqn:E9; [one hsim_HCRC H|].
    cbn beta iota. rewrite hlift_run. cbn beta iota. cbn [gs].
    rewrite E1, E2, E3, E4, E5, E6, E7, E8, E9. reflexivity.
  Qed.
End Arms.

(* ======================================================================== *)
(** ** the loop and the entry point *)
(* ======================================================================== *)

(** The one fact about the NON-header arms this file does not re-derive arm
    by arm: no arm of [InflateArms.dispatch] writes [is_head] (true by
    inspection: [iset_head] occurs in [Inflate.inflateResetKeep] only).  It
    is kept as an explicit premise; [dispatch_keeps_head_hdr] below proves
    the header-mode part, the data-path arms are left to the consumer (or a
    later pass) — see                  *)
Definition dispatch_keeps_head (iv : ivariant) (flush : Z) : Prop :=
  keeps_head (dispatch iv flush).

Section Loop.
  Variable iv : ivariant.
  Variable flush : Z.
  Hypothesis DK : dispatch_keeps_head iv flush.

  Let stepA : iw -> iw + (istop * iw) :=
    fun w => match dispatch iv flush w with
             | ARun _ w' => inl w'
             | ALeave w' => inr (SLeave, w')
             | ARet rc w' => inr (SRet rc, w')
             end.
  Let stepH : hw -> hw + (istop * hw) :=
    fun x => match dispatch_h iv flush x with
             | HRun _ x' => inl x'
             | HLeave x' => inr (SLeave, x')
             | HRet rc x' => inr (SRet rc, x')
             end.

  Lemma step_sim : forall w h, is_head (w_s w) = 0 ->
    stepH (w, h) = match stepA w with inl w' => inl (w', h) | inr (st, w') => inr (st, (w', h)) end
    /\ is_head (w_s (match stepA w with inl w' => w' | inr (_, w') => w' end)) = 0.
  Proof.
    intros w h H. subst stepH stepA. cbn beta.
    rewrite (hsim_dispatch iv flush w h H). rewrite hlift_run.
    pose proof (DK w) as K. unfold res_w in K.
    destruct (dispatch iv flush w) as [a w'|w'|rc w']; cbn; rewrite K; split; try reflexivity; exact H.
  Qed.

  Lemma iter_sim : forall k w h, is_head (w_s w) = 0 ->
    iterK_nat k stepH (w, h)
    = match iterK_nat k stepA w with inl w' => inl (w', h) | inr (st, w') => inr (st, (w', h)) end
    /\ is_head (w_s (match iterK_nat k stepA w with inl w' => w' | inr (_, w') => w' end)) = 0.
  Proof.
    induction k as [|k IH]; intros w h H; cbn [iterK_nat].
    - split; [reflexivity | exact H].
    - destruct (step_sim w h H) as [E K]. rewrite E.
      destruct (stepA w) as [w'|[st w']]; [apply IH; exact K | split; [reflexivity | exact K]].
  Qed.

  Theorem inf_loop_h_sim : forall w h, is_head (w_s w) = 0 ->
    inf_loop_h iv flush (w, h) = (fst (inf_loop iv flush w), (snd (inf_loop iv flush w), h))
    /\ is_head (w_s (snd (inf_loop iv flush w))) = 0.
  Proof.
    intros w h H. unfold inf_loop_h, inf_loop. cbn [fst w_c].
    rewrite !iterZ_nat. fold stepA stepH.
    destruct (iter_sim (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w h H) as [E K].
    rewrite E. destruct (iterK_nat _ stepA w) as [w'|[st w']]; cbn; split; try reflexivity; exact K.
  Qed.
End Loop.

Section Entry.
  Variable iv : ivariant.
  Context {St : Type}.
  Variable hooks : zhooks St.
  Local Open Scope sm_scope.

  (** [Inflate.inflate_m] with the ext-base epilogue: the head-less DSL-tier inflate *)
  Definition inflate_mh (s : inflate_state) (zc : ZCall) (flush : Z) : SM St (inflate_state * ZRet) :=
    let c := icall_of_zcall zc in
    if inflateStateCheck s then sret (s, zret_of_icall c Z_STREAM_ERROR)
    else
      let s := if is_mode s =? TYPE then iset_mode s TYPEDO else s in
      let w := mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK) in
      let w := LOAD w in
      let w := wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK) in
      let '(stop, w) := inf_loop iv flush w in
      match stop with
      | SRet rc => sret (w_s w, zret_of_icall (w_c w) rc)
      | SLeave => inf_leave_h hooks flush w
      end.

  Theorem inflate_hm_headless : forall flush s zc hd,
    dispatch_keeps_head iv flush -> is_head s = 0 ->
    inflate_hm iv hooks s zc flush hd = (do r <- inflate_mh s zc flush ; sret (r, hd)).
  Proof.
    intros flush s zc hd DK H. unfold inflate_hm, inflate_mh.
    destruct (inflateStateCheck s); [reflexivity|]. cbv zeta.
    match goal with |- (let '(stop, x) := inf_loop_h _ _ (?ww, _) in _) = _ => set (w0 := ww) end.
    assert (H0 : is_head (w_s w0) = 0).
    { subst w0. cbn [w_s wset_r LOAD]. destruct (is_mode s =? TYPE); [rewrite ih_mode|]; exact H. }
    destruct (inf_loop_h_sim iv flush DK w0 hd H0) as [E _]. rewrite E.
    destruct (inf_loop iv flush w0) as [[|rc] w']; cbn [fst snd]; [|reflexivity].
    reflexivity.
  Qed.
End Entry.

(** the remaining setters (everything but [iset_head]) — InflateHeadEq.v lines 436-463 verbatim *)
Lemma ih_last : forall s v, is_head (iset_last s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_wrap : forall s v, is_head (iset_wrap s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_havedict : forall s v, is_head (iset_havedict s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_total : forall s v, is_head (iset_total s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_wsize : forall s v, is_head (iset_wsize s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_whave : forall s v, is_head (iset_whave s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_wnext : forall s v, is_head (iset_wnext s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_window : forall s v, is_head (iset_window s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_window_blk : forall s v, is_head (iset_window_blk s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_offset : forall s v, is_head (iset_offset s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_extra : forall s v, is_head (iset_extra s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_lencode : forall s v, is_head (iset_lencode s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_distcode : forall s v, is_head (iset_distcode s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_lenbits : forall s v, is_head (iset_lenbits s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_distbits : forall s v, is_head (iset_distbits s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_ncode : forall s v, is_head (iset_ncode s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_nlen : forall s v, is_head (iset_nlen s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_ndist : forall s v, is_head (iset_ndist s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_have : forall s v, is_head (iset_have s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_next : forall s v, is_head (iset_next s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_lens : forall s v, is_head (iset_lens s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_work : forall s v, is_head (iset_work s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_codes : forall s v, is_head (iset_codes s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_sane : forall s v, is_head (iset_sane s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_back : forall s v, is_head (iset_back s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_was : forall s v, is_head (iset_was s v) = is_head s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ih_fixedtables : forall s, is_head (fixedtables s) = is_head s.
Proof. intros s; unfold fixedtables; destruct s; reflexivity. Qed.

(* ######################################################################## *)
(* [comment removed for export] *)
(* ######################################################################## *)

(** destruct every destructible scrutinee of a [match]/[let '(..) :=] in the goal ([match goal] backtracks over the
    instances whose scrutinee mentions bound variables) *)
Local Ltac dmatch1 :=
  match goal with
  | |- context [match ?e with _ => _ end] =>
      lazymatch e with
      | context [match _ with _ => _ end] => fail
      | _ => destruct e
      end
  end.
(** fallback: a scrutinee whose only inner matches sit under its own binders (a [loopZ] body), never an action result *)
Local Ltac dmatch2 :=
  match goal with
  | |- context [match ?e with _ => _ end] =>
      lazymatch type of e with
      | ares _ => fail
      | istop => fail
      | _ => destruct e
      end
  end.
Local Ltac dmatchP := repeat first [dmatch1 | dmatch2].

(* ======================================================================== *)
(** ** inflate_fast's breaks set mode TYPE or BAD only *)
(* ======================================================================== *)
Definition fres_ok (r : fstep) : Prop := match r with FBreak _ mode _ => mode = BAD \/ mode = TYPE | FCont _ => True end.
Local Ltac fres_tac :=
  repeat (first [ exact I
                | (left; reflexivity)
                | (right; reflexivity)
                | match goal with
                  | |- fres_ok (if ?c then _ else _) => destruct c
                  | |- fres_ok (match ?c with _ => _ end) => destruct c
                  end ]).
Lemma dodist_ok : forall k x s here f, fres_ok (dodist k x s here f).
Proof. ltac2:(KReplay.run1z (kr_t_ZInfKeep ()) [] "##i'p%1p%2p%3p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13g004OS14g005jS15g007<S16f4f3f2f1f0O5O1i201fpB1120i214here!s4$1i221s!s1$2i231x!s1$3S17i241kpB0124Q11Q12Q13Q!t5$8XS18Q15Q16g009!t60e!sX$0!s+$1!s+$2!s+$3Q10Q17!sp29SS19g00:1S1:g00:NS1;g00:lS1<f1O1g00<JS1=g00<hS1>Q!s%'g00=MS1?O1!s$%S1@O1O2g00>2S1AO2O1S1Bg00>PS1CQ1C!t~$Cg00?0S1Df0!s9$Dg00@MS1Eg00@jS1Fg00BAS1Gg00B^S1Hg00D9S1Ig00ETS1J!s\$4Q!sW$G3S1KQ1JQ1If2g00HOS1Lf3O1O2S1Mg00IoS1N!s7'OO1Q1;Q1<f3O1Q!uH$KNS1PQ!s%&!u@-QO2S1RO2!t;+Q1Kg00L3S1Sf5Q1OO2S1TO1Q!sK%!s:$TO2Q1Tn010!s#$20000Q1O!s7-100S1UQ!uZ$MNS1Vg00MkS1WQ1U!tj&Fg00OGS1X!s9$!wD$PcS1YQ1RO1O2O2O1O2!tD$S1ZO1S1[g00R>S1\f5!sG$1S1]Q1WQ!sD%^!u9&Dg00SYS1_!vV%T7S1`f5O1Q1FQ1GQ1^Q1]!sc%aO2Q19Q!xz$UTS1b!sM%!x=$O2S1cg00W0S1dg00XMS1eQ1ZQ1aO2S1fg00YjS1gg00[DS1hQ!|%$[fO2S1iO3g00]XS1jg00_5S1kf5g00`TS1lf5!w/':g00b5S1m!tE+!x^/cRS1ng00dlS1oQ!t?$fKS1pQ!yE$gjS1q!s^%nQ1fO1S1r!u,'sO1S1tg00iGS1uQ!s6%vO2Q1og00jbS1w!t]$l?S1xQ1s!v7'vQ1t!sj%O2S1yg00m]S1z!sB$HQ1yO1!w3$y!wB%O2Q1s!x_01!yX-!uJ&r!ym0nQ1eQ!uC$Q!u>$Q1VQ!u<'!sW$O2Q!u=,{!tf'nQ1{!sI-!sD%|O1S1}Q1uQ!s1%~!t80!tM&u!t<$wf5Q1xQ1|!sw'~Q1}!u_'!tX$A!sz$20!tP%!sY-eQ20!tG+S2!yZ+uQ21!wB%21!tb'O2S22Q!vN+22!vN%22!vN+20!vN3|!v_<n!vG1!vn,!tX%3O1S24!tW$!s1$5!u/123!tx&25Q24!tn,6!tn-6!tn&6!tn,3!t]1!s4?!}V%!u53jQ!{Q&o<S27f5!tb$Z!tC'[Q1^!tZ'!sd7CQ1DQ1:!#4g/!#7%&@!#4]%28O2!|:&6f7f5f4g010ZS29!s0$28S2:f4O1!yr$N!sk%;Q1XQ1MO1Q1Y!t$&!tS&3S2;Q1MO5Q1dQ1MQ1gQ!~%&13ZO2S2<O3!#5<0!u|21f0!wu$F!|4'IQ!#7],Q!#7X'1Q1Lf!|D&N!s/%S2=!tk&<f!yB$QO2S2>!{-0KQ1Sf4Q2=O2S2?O1Q!sF%!s:$?O2Q2?!#7&12=!#7&12@!tk$V!xY$@!t?&FQ1X!s4$!v1%2>O!#6n+2>O2S2AO1Q1\f4!y2%!sc$!|3$Q!#:|,Q!#:w+Q1_!t~$`f!yl$!v+%W!v+<3Q1L!t&%S2BQ1N!s2'C!v/+4!v/+D!v/56Q2CO2S2EO1Q!sF%!s:$EO2Q2E!v/3C!v/3F!v/-F!v/0F!v/+D!v//DO2S2GO1S2H!xW,!s7%IQ1\f!|O+O1S2JO!#9J%Q1b!v'%!#9E%!yx$eQ2GQ2JO2S2K!z'$iO3!|D&6Q1lf6!#8j'Q1m!se+!~u32K!~u'q!sJ%nQ2KO1S2L!~}'MO1S2N!~}$!s1$O!~}+6!~}$M!~}'OQ2N!~},P!~}-P!xe&P!uT'Q2M!#8==6O1Q2LO!#8=6!t},V!u$+!sW$O2Q!u%,Q!#8=+2Q!sI-!sD%RO1S2S!uG$!s1$T!t80!vI&u!uZ0R!uZ'TQ2S!uZ'!#8=-UO1!v511eQ2U!tG+S2V!#8=,V!w-&V!x[+2S2W!vN-W!vN&W!vN,U!vN22R!#8=@!vG,!vn,!tX%XO1S2Y!tW$!s1$Z!x>2X!ub'ZQ2Y!tn,[!tn-[!tn&[!tn,X!#8=g6Q27f6!u6$G!t>&2IQ2H!tU'!s_5!#64$c!#3R5!|1$!#3<:4Q1L!#>d&N!#=%&\!#39'5!#39']!#3947Q2\O2S2^O1Q!sF%!s:$^O2Q2^!#392\!#392_!#39,_!#39/_!#39']O!#39,]O2S2`!#5_+2`O1!#3B,!s4$\f7!yb+!uA$a!~p27Q1lf7!~p07!~p;a!~p,7!zh&aO1S2b!t''cO1S2d!yX$!s1$e!yX+7!yX$c!yX'eQ2d!yX,f!yX-f!yX&f!yX,c!~p>7O1Q2b!~p9a!~p0!u$$!sW$O2Q!u%,g!~p-g!sI-!sD%hO1S2i!uG$!s1$j!~p27!~p/!uZ%h!uZ'jQ2iO!~p6kO1!v511eQ2k!tG+S2l!~p-l!w-&lO!~p-m!vN-m!vN&m!vN,k!~p3h!~pB!vG+!vn,!tX%nO1S2o!tW$!s1$p!x>2n!ub'pQ2o!tn,q!tn-q!tn&q!tn,n!~paO1f0g015Dg015^S2rQ13!{;$gO3Q!s4'g0168O3g017S!s8%!#Bg$sQ18i251bn0112501!}E%pB2125Q18!s=-1!s=,:!#Ax,!#DJ,!#3`36f8f6f5Q29f5Q2:!#34$V!#?b%!#DQ%2BO!#DQ&4!#DQ+Q2B!#DN$2BQ1gQ!#DA4O1f0f6f5f4Q!#D|$4Q2s!t|&0!u;/!u801!u8'!ts&Q1B!s/'!#D~E0Q1Lf!tq$S2tQ1N!s2'u!uC&<f1O!#5e&v!#5e43Q2uO2S2wO1Q!sF%!s:$wO2Q2w!#5e2u!#5e2x!#5e,xO!#5e-x!#5e'vO!#5e,vO2S2yO1S2zQ1\!#WJ$O1S2{!si$!s?$|!ts&!#Dy,3O!#62&2|Q2{!sY%}O!#B>,!sH$!#B>1yQ2}O2S2~!#6L13Q1lf3!#6L/!se'!}+4~!#6L+3!~D&~O1S30!}4&31O1S32Q1uQ!s1%3!}4+3Q1xQ3!u/'33Q32!}4+34!}4,3!z5$W!s-$!u7&31!#6L=3O1Q30!#6L8~!#6L/!u$$!sW$O2Q!u%,5!#6L+35!sI-!sD%6O1S37!uG$!s1$8!#6L1!s{$u!uZ06!uZ'8Q37!#6L539O1!v511eQ39!tG+S3:!#6L+3:!w-%3:O!#6L+3;!vN-;!vN&;!vN,9!vN236!#6LA!vG+!vn,!tX%<O1S3=!tW$!s1$>!x>2<!ub'>Q3=!tn,?!tn-?!tn&?!tn,<!#6L`!zw+27f3!u6$y!#B>&zQ2|!tU'O!#SPC1!#5r06f5f3f2Q29f2Q2:!#Q3$V!#3K%!#5a&tO!#5a&1!#5a-t!#5a%t!#5a8!#8]2e!#f6&17mf5O1!#f:Gi262IH!s2$6!#g8$f0O4!s0%o").
Qed.
Lemma dolen_ok : forall k x s here f, fres_ok (dolen k x s here f).
Proof. induction k as [|k IH]; intros x s here f; cbn [dolen]; [exact I|]. cbv zeta. fres_tac; [apply dodist_ok| apply IH]. Qed.
Lemma fast_trip_ok : forall x s f, fres_ok (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. cbv zeta. apply dolen_ok. Qed.
(** the mode [inflate_fast] leaves: unchanged, TYPE or BAD *)
Lemma inflate_fast_mode : forall w,
  is_mode (w_s (inflate_fast w)) = is_mode (w_s w) \/ is_mode (w_s (inflate_fast w)) = BAD \/ is_mode (w_s (inflate_fast w)) = TYPE.
Proof.
  intros w. unfold inflate_fast. cbv zeta.
  match goal with |- context [iterZ ?n ?st ?df ?a] =>
    rewrite (iterZ_nat n st df a);
    assert (OK : forall k b, match iterK_nat k st b with inl _ => True | inr (_, None) => True | inr (_, Some (mode, _)) => mode = BAD \/ mode = TYPE end)
  end.
  { induction k as [|k IH]; intros b; cbn [iterK_nat]; [exact I|].
    match goal with |- context [fast_trip ?x ?s0 b] => pose proof (fast_trip_ok x s0 b) as FT; destruct (fast_trip x s0 b) as [f'|f' mode msg] end;
      [destruct (_ && _); [apply IH| exact I]| exact FT]. }
  match goal with |- context [iterK_nat ?k ?st ?a] => specialize (OK k a); destruct (iterK_nat k st a) as [f0|[f0 [[mode msg]|]]] end.
  - cbn [w_s]. left. destruct (w_s w); reflexivity.
  - destruct msg; cbn [w_s]; right; (destruct OK as [-> | ->]; [left| right]); destruct (w_s w); reflexivity.
  - cbn [w_s]. left. destruct (w_s w); reflexivity.
Qed.

Section KeepP.
  Context {T : Type}.
  Variable pi : inflate_state -> T.
  Variable G : inflate_state -> Prop.
  (** the modes the loop may set: a predicate holding of every mode literal (trivial for frame projections; "legal" for the
      mode-legality instance) *)
  Variable PM : Z -> Prop.
  (** the guard is a function of the projection (so it survives every keeping step) *)
  Hypothesis G_pi : forall s s', pi s' = pi s -> G s -> G s'.
  (** the setters the mode loop uses keep the projection: [iset_mode] for PM modes on guarded states, the other 24 always ... *)
  Hypothesis p_mode : forall s v, PM v -> G s -> pi (iset_mode s v) = pi s.
  Definition MODES : list Z :=
    [HEAD; FLAGS; TIME; OS; EXLEN; EXTRA; NAME; COMMENT; HCRC; DICTID; DICT; TYPE; TYPEDO; STORED; COPY_; COPY; TABLE; LENLENS;
     CODELENS; LEN_; LEN; LENEXT; DIST; DISTEXT; MATCH; LIT; CHECK; LENGTH; DONE; BAD; MEM; SYNC].
  Hypothesis PM_lits : forall v, In v MODES -> PM v.
  (** ... and the current mode of a guarded state is one of them (trivially so for the frame instances) *)
  Hypothesis G_PM : forall s, G s -> PM (is_mode s).
  Hypothesis p_last : forall s v, pi (iset_last s v) = pi s.
  Hypothesis p_flags : forall s v, pi (iset_flags s v) = pi s.
  Hypothesis p_dmax : forall s v, pi (iset_dmax s v) = pi s.
  Hypothesis p_check : forall s v, pi (iset_check s v) = pi s.
  Hypothesis p_total : forall s v, pi (iset_total s v) = pi s.
  Hypothesis p_hold : forall s v, pi (iset_hold s v) = pi s.
  Hypothesis p_bits : forall s v, pi (iset_bits s v) = pi s.
  Hypothesis p_length : forall s v, pi (iset_length s v) = pi s.
  Hypothesis p_offset : forall s v, pi (iset_offset s v) = pi s.
  Hypothesis p_extra : forall s v, pi (iset_extra s v) = pi s.
  Hypothesis p_lencode : forall s v, pi (iset_lencode s v) = pi s.
  Hypothesis p_distcode : forall s v, pi (iset_distcode s v) = pi s.
  Hypothesis p_lenbits : forall s v, pi (iset_lenbits s v) = pi s.
  Hypothesis p_distbits : forall s v, pi (iset_distbits s v) = pi s.
  Hypothesis p_ncode : forall s v, pi (iset_ncode s v) = pi s.
  Hypothesis p_nlen : forall s v, pi (iset_nlen s v) = pi s.
  Hypothesis p_ndist : forall s v, pi (iset_ndist s v) = pi s.
  Hypothesis p_have : forall s v, pi (iset_have s v) = pi s.
  Hypothesis p_next : forall s v, pi (iset_next s v) = pi s.
  Hypothesis p_lens : forall s v, pi (iset_lens s v) = pi s.
  Hypothesis p_work : forall s v, pi (iset_work s v) = pi s.
  Hypothesis p_codes : forall s v, pi (iset_codes s v) = pi s.
  Hypothesis p_back : forall s v, pi (iset_back s v) = pi s.
  Hypothesis p_was : forall s v, pi (iset_was s v) = pi s.
  (** ... and [iset_wbits] either keeps it too, or is never reached under the guard (HEAD writes wbits only when it is 0) *)
  (*            third case (arm 20, streams whose wbits may still be 0 at a header): the projection tolerates the LEGAL window
     sizes HEAD can adopt — 15 for a gzip member, 8 + BITS 4 <= 23 for a zlib one (the issued inflate.c: no patch 07;
     pc-inflate           ) *)
  Hypothesis p_wbits : (forall s v, pi (iset_wbits s v) = pi s) \/ (forall s, G s -> (is_wbits s =? 0) = false)
                       \/ (forall s v, G s -> 8 <= v <= 23 -> pi (iset_wbits s v) = pi s).

  (** the judgement: an [AM] action keeps [pi] on guarded worlds *)
  Definition keepsP {A} (m : AM A) : Prop :=
    forall w, G (w_s w) -> pi (w_s (res_w (m w))) = pi (w_s w).

  Lemma p_fixedtables : forall s, pi (fixedtables s) = pi s.
  Proof. intros s. unfold fixedtables. rewrite p_distbits, p_distcode, p_lenbits, p_lencode. reflexivity. Qed.

  (* ---- kit ---- *)
  Lemma keepsP_ret : forall {A} (a : A), keepsP (aret a).
  Proof. intros A a w Hg; reflexivity. Qed.
  Lemma keepsP_leave : forall {A}, keepsP (@aleave A).
  Proof. intros A w Hg; reflexivity. Qed.
  Lemma keepsP_return : forall {A} rc, keepsP (@areturn A rc).
  Proof. intros A rc w Hg; reflexivity. Qed.
  Lemma keepsP_bind : forall {A B} (m : AM A) (f : A -> AM B),
    keepsP m -> (forall a, keepsP (f a)) -> keepsP (abind m f).
  Proof.
    intros A B m f Hm Hf w Hg. unfold abind. specialize (Hm w Hg).
    destruct (m w) as [a w'|w'|rc w']; cbn in Hm |- *; [| exact Hm | exact Hm].
    rewrite <- Hm. apply Hf. exact (G_pi _ _ Hm Hg).
  Qed.
  (** the bind of a state read, keeping the correlation with the guard *)
  Lemma keepsP_gs_bind : forall {A B} (g : inflate_state -> A) (f : A -> AM B),
    (forall s, G s -> keepsP (f (g s))) -> keepsP (abind (gs g) f).
  Proof. intros A B g f Hf w Hg. unfold abind. cbn [gs]. apply (Hf (w_s w) Hg w Hg). Qed.
  Lemma keepsP_gs : forall {A} (f : inflate_state -> A), keepsP (gs f).
  Proof. intros A f w Hg; reflexivity. Qed.
  Lemma keepsP_gr : forall {A} (f : iregs -> A), keepsP (gr f).
  Proof. intros A f w Hg; reflexivity. Qed.
  Lemma keepsP_gc : forall {A} (f : icall -> A), keepsP (gc f).
  Proof. intros A f w Hg; reflexivity. Qed.
  Lemma keepsP_aget : keepsP aget.
  Proof. intros w Hg; reflexivity. Qed.
  Lemma keepsP_agets : forall {A} (f : iw -> A), keepsP (agets f).
  Proof. intros A f w Hg; reflexivity. Qed.
  Lemma keepsP_ur : forall f, keepsP (ur f).
  Proof. intros f w Hg; reflexivity. Qed.
  Lemma keepsP_uc : forall f, keepsP (uc f).
  Proof. intros f w Hg; reflexivity. Qed.
  Lemma keepsP_us : forall f, (forall s, G s -> pi (f s) = pi s) -> keepsP (us f).
  Proof. intros f Hf w Hg. cbn. apply Hf. exact Hg. Qed.
  Lemma keepsP_amodify : forall f, (forall w, G (w_s w) -> pi (w_s (f w)) = pi (w_s w)) -> keepsP (amodify f).
  Proof. intros f Hf w Hg. cbn. apply Hf. exact Hg. Qed.
  (** the mode literal obligations *)
  Local Ltac PMtac := repeat match goal with |- PM (if ?c then _ else _) => destruct c end;
                      apply PM_lits; cbv; repeat (first [left; reflexivity| right]).
  Lemma keepsP_if : forall {A} (b : bool) (m1 m2 : AM A), keepsP m1 -> keepsP m2 -> keepsP (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

  (** the macros *)
  Lemma keepsP_PULLBYTE : keepsP PULLBYTE.
  Proof. intros w Hg. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.
  Lemma keepsP_NEEDBITS_k : forall k n, keepsP (NEEDBITS_k k n).
  Proof.
    induction k as [|k IH]; intros n; cbn [NEEDBITS_k].
    - apply keepsP_ret.
    - apply keepsP_bind; [apply keepsP_gr|]. intros bits. destruct (bits <? n); [|apply keepsP_ret].
      apply keepsP_bind; [apply keepsP_PULLBYTE | intros; apply IH].
  Qed.
  Lemma keepsP_NEEDBITS : forall n, keepsP (NEEDBITS n).
  Proof. intros n. apply keepsP_NEEDBITS_k. Qed.
  Lemma keepsP_BITS : forall n, keepsP (BITS n). Proof. intros n. apply keepsP_gr. Qed.
  (** [BITS n] answers a masked (hence nonnegative) value; its continuation may use that *)
  Lemma BITSv_nonneg : forall hold n, 0 <= BITSv hold n.
  Proof. intros hold n. unfold BITSv, wrap32. apply Z.land_nonneg. left. apply Z.land_nonneg. right. lia. Qed.
  Lemma keepsP_bind_BITS : forall {B} n (f : Z -> AM B), (forall b, 0 <= b -> keepsP (f b)) -> keepsP (abind (BITS n) f).
  Proof. intros B n f Hf w Hg. unfold abind, BITS, gr. apply Hf; [apply BITSv_nonneg| exact Hg]. Qed.
  (** [BITS 4] is below 16 (HEAD's window size [8 + BITS 4] is at most 23; pc-inflate           ) *)
  Lemma BITSv_4_lt : forall hold, BITSv hold 4 < 16.
  Proof.
    intros hold. unfold BITSv. change (zmask 4) with (Z.ones 4). rewrite Z.land_ones by lia.
    exact (proj2 (Z.mod_pos_bound (wrap32 hold) 16 eq_refl)).
  Qed.
  Lemma keepsP_bind_BITS4 : forall {B} (f : Z -> AM B), (forall b, 0 <= b < 16 -> keepsP (f b)) -> keepsP (abind (BITS 4) f).
  Proof. intros B f Hf w Hg. unfold abind, BITS, gr. apply Hf; [split; [apply BITSv_nonneg| apply BITSv_4_lt]| exact Hg]. Qed.
  Lemma keepsP_HOLD : keepsP HOLD. Proof. apply keepsP_gr. Qed.
  Lemma keepsP_DROPBITS : forall n, keepsP (DROPBITS n). Proof. intros n. apply keepsP_ur. Qed.
  Lemma keepsP_INITBITS : keepsP INITBITS. Proof. apply keepsP_ur. Qed.
  Lemma keepsP_BYTEBITS : keepsP BYTEBITS. Proof. apply keepsP_ur. Qed.
  Lemma keepsP_set_mode : forall m, PM m -> keepsP (set_mode m).
  Proof. intros m Hm. apply keepsP_us. intros s0 Hg; cbn beta; apply p_mode; assumption. Qed.
  Lemma keepsP_set_msg : forall m, keepsP (set_msg m). Proof. intros m. apply keepsP_uc. Qed.
  Lemma keepsP_go_bad : forall m, keepsP (go_bad m).
  Proof. intros m. apply keepsP_bind; [apply keepsP_set_msg | intros; apply keepsP_set_mode; PMtac]. Qed.
  Lemma keepsP_set_adler_check : forall v, keepsP (set_adler_check v).
  Proof. intros v. apply keepsP_bind; [apply keepsP_us; intros s0 _; cbn beta; apply p_check | intros; apply keepsP_uc]. Qed.
  Lemma keepsP_CRC2 : forall v, keepsP (CRC2 v). Proof. intros v. apply keepsP_us. intros s0 _; cbn beta; apply p_check. Qed.
  Lemma keepsP_CRC4 : forall v, keepsP (CRC4 v). Proof. intros v. apply keepsP_us. intros s0 _; cbn beta; apply p_check. Qed.
  Lemma keepsP_crc_input : forall n, keepsP (crc_input n).
  Proof. intros n w Hg. unfold crc_input. cbn [res_w wset_s w_s]. apply p_check. Qed.
  Lemma keepsP_aux : forall iv f, (forall s, G s -> pi (f s) = pi s) -> keepsP (aux iv f).
  Proof. intros iv f Hf. unfold aux. destruct (iv_aux iv); [apply keepsP_us; exact Hf | apply keepsP_ret]. Qed.
  Lemma keepsP_set_back : forall iv v, keepsP (set_back iv v).
  Proof. intros iv v. unfold set_back. apply keepsP_aux. intros s _; apply p_back. Qed.
  Lemma keepsP_add_back : forall iv v, keepsP (add_back iv v).
  Proof. intros iv v. unfold add_back. apply keepsP_aux. intros s _; apply p_back. Qed.
  Lemma keepsP_RESTORE : forall w, pi (w_s (RESTORE w)) = pi (w_s w).
  Proof. intros w. unfold RESTORE. cbn [w_s]. rewrite p_bits, p_hold. reflexivity. Qed.
  Lemma keepsP_LOAD : forall w, pi (w_s (LOAD w)) = pi (w_s w).
  Proof. intros w. reflexivity. Qed.

  Create HintDb kpdb discriminated.
  #[local] Hint Rewrite p_mode p_last p_flags p_dmax p_check p_total p_hold p_bits p_length p_offset p_extra p_lencode
    p_distcode p_lenbits p_distbits p_ncode p_nlen p_ndist p_have p_next p_lens p_work p_codes p_back p_was p_fixedtables
    keepsP_RESTORE keepsP_LOAD : kpdb.
  (** close [pi (setters s) = pi s] under a guard hypothesis: unconditional setters by rewriting; an [iset_mode] inside needs
      its literal in PM and the guard transported to the inner state *)
  Local Ltac kclose :=
    cbn beta; dmatchP; autorewrite with kpdb;
    first [ reflexivity
          | rewrite p_mode; [autorewrite with kpdb; reflexivity| PMtac
                            | match goal with Hg : G _ |- G _ => apply (G_pi _ _ ltac:(autorewrite with kpdb; reflexivity) Hg) end] ].

  Lemma is_mode_set_mode : forall s v, is_mode (iset_mode s v) = v.  Proof. intros s v; destruct s; reflexivity. Qed.
  Lemma is_mode_set_bits : forall s v, is_mode (iset_bits s v) = is_mode s.  Proof. intros s v; destruct s; reflexivity. Qed.
  Lemma is_mode_set_hold : forall s v, is_mode (iset_hold s v) = is_mode s.  Proof. intros s v; destruct s; reflexivity. Qed.
  Lemma keepsP_inflate_fast : forall w, G (w_s w) -> pi (w_s (inflate_fast w)) = pi (w_s w).
  Proof.
    intros w Hg. pose proof (inflate_fast_mode w) as HM. revert HM. unfold inflate_fast.
    destruct (iterZ _ _ _ _) as [f mm]. cbv zeta.
    destruct mm as [[mode msg]|].
    - destruct msg as [msg|]; cbn [w_s]; rewrite is_mode_set_mode; intros HM;
        (assert (PMm : PM mode) by (destruct HM as [-> |[-> | ->]]; [apply G_PM; exact Hg| PMtac| PMtac]));
        match goal with |- pi (iset_mode ?s1 mode) = _ =>
          rewrite (p_mode s1 mode PMm); [autorewrite with kpdb; reflexivity| apply (G_pi (w_s w)); [autorewrite with kpdb; reflexivity| exact Hg]] end.
    - cbn [w_s]. intros _. autorewrite with kpdb. reflexivity.
  Qed.

  (** ONE syntactic step, keyed on the head symbol of the action — no case lets unification unfold an action against a lemma
      about another one; [cbv zeta] first so a [let x := .. in ..] continuation shows its head (the step mz's pass lacked) *)
  Local Ltac kstep0 :=
    cbv zeta;
    lazymatch goal with
    | |- keepsP (NEEDBITS _) => apply keepsP_NEEDBITS
    | |- keepsP (NEEDBITS_k _ _) => apply keepsP_NEEDBITS_k
    | |- keepsP HOLD => apply keepsP_HOLD
    | |- keepsP (BITS _) => apply keepsP_BITS
    | |- keepsP (DROPBITS _) => apply keepsP_DROPBITS
    | |- keepsP INITBITS => apply keepsP_INITBITS
    | |- keepsP BYTEBITS => apply keepsP_BYTEBITS
    | |- keepsP PULLBYTE => apply keepsP_PULLBYTE
    | |- keepsP (set_mode _) => apply keepsP_set_mode; PMtac
    | |- keepsP (set_msg _) => apply keepsP_set_msg
    | |- keepsP (go_bad _) => apply keepsP_go_bad
    | |- keepsP (set_adler_check _) => apply keepsP_set_adler_check
    | |- keepsP (CRC2 _) => apply keepsP_CRC2
    | |- keepsP (CRC4 _) => apply keepsP_CRC4
    | |- keepsP (crc_input _) => apply keepsP_crc_input
    | |- keepsP (set_back _ _) => apply keepsP_set_back
    | |- keepsP (add_back _ _) => apply keepsP_add_back
    | |- keepsP (gs _) => apply keepsP_gs
    | |- keepsP (gr _) => apply keepsP_gr
    | |- keepsP (gc _) => apply keepsP_gc
    | |- keepsP aget => apply keepsP_aget
    | |- keepsP (agets _) => apply keepsP_agets
    | |- keepsP (ur _) => apply keepsP_ur
    | |- keepsP (uc _) => apply keepsP_uc
    | |- keepsP (aret _) => apply keepsP_ret
    | |- keepsP aleave => apply keepsP_leave
    | |- keepsP (areturn _) => apply keepsP_return
    | |- keepsP (aux _ _) => apply keepsP_aux; intros ? ?; kclose
    | |- keepsP (us _) => apply keepsP_us; intros ? ?; kclose
    | |- keepsP (amodify _) => apply keepsP_amodify; intros ? ?; kclose
    | |- keepsP (if _ then _ else _) => apply keepsP_if
    | |- keepsP (match ?x with _ => _ end) => destruct x
    | |- keepsP (abind _ _) => apply keepsP_bind; [|intros ?]
    | |- keepsP (fun _ => _) => intros ?w ?Hg; cbn beta; unfold res_w; dmatchP;
                                cbn [w_s wset_r wset_c wset_s]; autorewrite with kpdb; reflexivity
    end.
  Local Ltac kbase0 := repeat kstep0.

  Lemma keepsP_DECODE_k : forall k p ix nd, keepsP (DECODE_k k p ix nd).
  Proof. induction k as [|k IH]; intros p ix nd; cbn [DECODE_k]; kbase0. all: apply IH. Qed.
  Lemma keepsP_DECODE1 : forall p n, keepsP (DECODE1 p n). Proof. intros; apply keepsP_DECODE_k. Qed.
  Lemma keepsP_DECODE2 : forall p l, keepsP (DECODE2 p l). Proof. intros; apply keepsP_DECODE_k. Qed.
  Lemma keepsP_set_lens : forall i v, keepsP (set_lens i v). Proof. intros. unfold set_lens. kbase0. Qed.
  Lemma keepsP_lens_repeat : forall c l, keepsP (lens_repeat c l). Proof. intros. unfold lens_repeat. kbase0. Qed.

  (** the full step: + the named helpers (each keyed on its head symbol) *)
  Local Ltac kstep :=
    cbv zeta;
    lazymatch goal with
    | |- keepsP (DECODE1 _ _) => apply keepsP_DECODE1
    | |- keepsP (DECODE2 _ _) => apply keepsP_DECODE2
    | |- keepsP (DECODE_k _ _ _ _) => apply keepsP_DECODE_k
    | |- keepsP (set_lens _ _) => apply keepsP_set_lens
    | |- keepsP (lens_repeat _ _) => apply keepsP_lens_repeat
    | |- _ => kstep0
    end.
  Local Ltac kbase := repeat kstep.

  Section Arms.
    Variable iv : ivariant.
    Variable flush : Z.

    Lemma keepsP_arm_DONE : keepsP (arm_DONE). Proof. unfold arm_DONE. kbase. Qed.
    Lemma keepsP_arm_LENGTH : keepsP (arm_LENGTH). Proof. unfold arm_LENGTH. kbase. all: apply keepsP_arm_DONE. Qed.
    Lemma keepsP_arm_CHECK : keepsP (arm_CHECK). Proof. unfold arm_CHECK. kbase. all: apply keepsP_arm_LENGTH. Qed.
    Lemma keepsP_arm_LIT : keepsP (arm_LIT). Proof. unfold arm_LIT. kbase. Qed.
    Lemma keepsP_arm_MATCH : keepsP (arm_MATCH iv). Proof. unfold arm_MATCH. kbase. Qed.
    Lemma keepsP_arm_DISTEXT : keepsP (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. kbase. all: apply keepsP_arm_MATCH. Qed.
    Lemma keepsP_arm_DIST : keepsP (arm_DIST iv). Proof. unfold arm_DIST. kbase. all: apply keepsP_arm_DISTEXT. Qed.
    Lemma keepsP_arm_LENEXT : keepsP (arm_LENEXT iv). Proof. unfold arm_LENEXT. kbase. all: apply keepsP_arm_DIST. Qed.
    Lemma keepsP_fastw : forall w, G (w_s w) -> pi (w_s (LOAD (inflate_fast (RESTORE w)))) = pi (w_s w).
    Proof.
      intros w Hg. rewrite keepsP_LOAD, keepsP_inflate_fast, keepsP_RESTORE; [reflexivity|].
      apply (G_pi (w_s w)); [apply keepsP_RESTORE| exact Hg].
    Qed.
    Lemma keepsP_arm_LEN : keepsP (arm_LEN iv).
    Proof. unfold arm_LEN. kbase. all: try (apply keepsP_amodify; exact keepsP_fastw). all: kbase. all: apply keepsP_arm_LENEXT. Qed.
    Lemma keepsP_arm_LEN_ : keepsP (arm_LEN_ iv). Proof. unfold arm_LEN_. kbase. all: apply keepsP_arm_LEN. Qed.
    Lemma keepsP_codelens_body : keepsP (codelens_body). Proof. unfold codelens_body. kbase. Qed.
    Lemma keepsP_codelens_while : forall k, keepsP (codelens_while k).
    Proof. induction k as [|k IH]; cbn [codelens_while]; kbase. all: first [apply keepsP_codelens_body | apply IH]. Qed.
    Lemma keepsP_arm_CODELENS : keepsP (arm_CODELENS iv flush).
    Proof. unfold arm_CODELENS. kbase. all: first [apply keepsP_codelens_while | apply keepsP_arm_LEN_]. Qed.
    Lemma keepsP_lenlens_while1 : forall k, keepsP (lenlens_while1 k).
    Proof. induction k as [|k IH]; cbn [lenlens_while1]; kbase. all: apply IH. Qed.
    Lemma keepsP_lenlens_while2 : forall k, keepsP (lenlens_while2 k).
    Proof. induction k as [|k IH]; cbn [lenlens_while2]; kbase. all: apply IH. Qed.
    Lemma keepsP_arm_LENLENS : keepsP (arm_LENLENS iv flush).
    Proof. unfold arm_LENLENS. kbase. all: first [apply keepsP_lenlens_while1 | apply keepsP_lenlens_while2 | apply keepsP_arm_CODELENS]. Qed.
    Lemma keepsP_arm_TABLE : keepsP (arm_TABLE iv flush). Proof. unfold arm_TABLE. kbase. all: apply keepsP_arm_LENLENS. Qed.
    Lemma keepsP_arm_COPY : keepsP (arm_COPY). Proof. unfold arm_COPY. kbase. Qed.
    Lemma keepsP_arm_COPY_ : keepsP (arm_COPY_). Proof. unfold arm_COPY_. kbase. all: apply keepsP_arm_COPY. Qed.
    Lemma keepsP_arm_STORED : keepsP (arm_STORED iv flush). Proof. unfold arm_STORED. kbase. all: apply keepsP_arm_COPY_. Qed.
    Lemma keepsP_arm_TYPEDO : keepsP (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. kbase. Qed.
    Lemma keepsP_arm_TYPE : keepsP (arm_TYPE iv flush). Proof. unfold arm_TYPE. kbase. all: apply keepsP_arm_TYPEDO. Qed.
    Lemma keepsP_arm_DICT : keepsP (arm_DICT iv flush). Proof. unfold arm_DICT. kbase. all: apply keepsP_arm_TYPE. Qed.
    Lemma keepsP_arm_DICTID : keepsP (arm_DICTID iv flush). Proof. unfold arm_DICTID. kbase. all: apply keepsP_arm_DICT. Qed.
    Lemma keepsP_arm_HCRC : keepsP (arm_HCRC). Proof. unfold arm_HCRC. kbase. Qed.
    Lemma keepsP_name_like : forall f, keepsP (name_like f). Proof. intros f. unfold name_like. kbase. Qed.
    Lemma keepsP_arm_COMMENT : keepsP (arm_COMMENT).
    Proof. unfold arm_COMMENT. kbase. all: first [apply keepsP_name_like | apply keepsP_arm_HCRC]. Qed.
    Lemma keepsP_arm_NAME : keepsP (arm_NAME).
    Proof. unfold arm_NAME. kbase. all: first [apply keepsP_name_like | apply keepsP_arm_COMMENT]. Qed.
    Lemma keepsP_arm_EXTRA : keepsP (arm_EXTRA). Proof. unfold arm_EXTRA. kbase. all: apply keepsP_arm_NAME. Qed.
    Lemma keepsP_arm_EXLEN : keepsP (arm_EXLEN). Proof. unfold arm_EXLEN. kbase. all: apply keepsP_arm_EXTRA. Qed.
    Lemma keepsP_arm_OS : keepsP (arm_OS). Proof. unfold arm_OS. kbase. all: apply keepsP_arm_EXLEN. Qed.
    Lemma keepsP_arm_TIME : keepsP (arm_TIME). Proof. unfold arm_TIME. kbase. all: apply keepsP_arm_OS. Qed.
    Lemma keepsP_arm_FLAGS : keepsP (arm_FLAGS). Proof. unfold arm_FLAGS. kbase. all: apply keepsP_arm_TIME. Qed.
    (** the one arm that writes [is_wbits]: either the projection ignores wbits, or the guard decides both conditionals *)
    Lemma keepsP_arm_HEAD : keepsP (arm_HEAD iv).
    Proof.
      unfold arm_HEAD. destruct p_wbits as [PW|[GW|PW3]].
      - kbase. all: try (apply keepsP_us; intros ? ?; cbn beta; apply PW). all: apply keepsP_arm_FLAGS.
      - (* the adoption guard is [wbits =? 0] alone: the gzip one reads the arm's entry state, the zlib one (after
           the header check, zlib patch 20) the state read just before the check *)
        apply keepsP_gs_bind. intros s Gs. cbn beta. rewrite !(GW s Gs). cbn iota.
        repeat (first [ lazymatch goal with |- keepsP (abind (gs (fun s0 => s0)) _) =>
                          apply keepsP_gs_bind; intros ?s1 ?Gs1; cbn beta; rewrite ?(GW _ Gs1); cbn iota end
                      | kstep ]).
        all: apply keepsP_arm_FLAGS.
      - (* (c): HEAD writes 15, or 8 + BITS 4 (at most 23: the issued inflate.c has no patch 07) *)
        assert (L15 : forall s, keepsP (if is_wbits s =? 0 then us (fun s0 => iset_wbits s0 15) else aret tt)).
        { intros s. apply keepsP_if; [apply keepsP_us; intros s0 G0; apply (PW3 s0 15 G0); lia| apply keepsP_ret]. }
        assert (Llen : forall s b, 0 <= b < 16 -> keepsP (if is_wbits s =? 0 then us (fun s0 => iset_wbits s0 (b + 8)) else aret tt)).
        { intros s b Hb. apply keepsP_if; [apply keepsP_us; intros s0 G0; apply (PW3 s0 (b + 8) G0); lia| apply keepsP_ret]. }
        apply keepsP_gs_bind. intros s Gs. cbn beta.
        repeat (first [ apply L15
                      | (apply Llen; assumption)
                      | lazymatch goal with |- keepsP (abind (BITS 4) _) => apply keepsP_bind_BITS4; intros ? ? end
                      | lazymatch goal with |- keepsP (abind (BITS _) _) => apply keepsP_bind_BITS; intros ? ? end
                      | kstep ]).
        all: apply keepsP_arm_FLAGS.
    Qed.
    Lemma keepsP_arm_BAD : keepsP (arm_BAD). Proof. unfold arm_BAD. kbase. Qed.
    Lemma keepsP_arm_MEM : keepsP (arm_MEM). Proof. unfold arm_MEM. kbase. Qed.
    Lemma keepsP_arm_SYNC : keepsP (arm_SYNC). Proof. unfold arm_SYNC. kbase. Qed.

    Theorem dispatch_keepsP : keepsP (dispatch iv flush).
    Proof.
      unfold dispatch. apply keepsP_bind; [apply keepsP_gs | intros s].
      repeat (apply keepsP_if; [first [ apply keepsP_arm_HEAD | apply keepsP_arm_FLAGS | apply keepsP_arm_TIME
                                      | apply keepsP_arm_OS | apply keepsP_arm_EXLEN | apply keepsP_arm_EXTRA
                                      | apply keepsP_arm_NAME | apply keepsP_arm_COMMENT | apply keepsP_arm_HCRC
                                      | apply keepsP_arm_DICTID | apply keepsP_arm_DICT | apply keepsP_arm_TYPE
                                      | apply keepsP_arm_TYPEDO | apply keepsP_arm_STORED | apply keepsP_arm_COPY_
                                      | apply keepsP_arm_COPY | apply keepsP_arm_TABLE | apply keepsP_arm_LENLENS
                                      | apply keepsP_arm_CODELENS | apply keepsP_arm_LEN_ | apply keepsP_arm_LEN
                                      | apply keepsP_arm_LENEXT | apply keepsP_arm_DIST | apply keepsP_arm_DISTEXT
                                      | apply keepsP_arm_MATCH | apply keepsP_arm_LIT | apply keepsP_arm_CHECK
                                      | apply keepsP_arm_LENGTH | apply keepsP_arm_DONE | apply keepsP_arm_BAD
                                      | apply keepsP_arm_MEM ] |]).
      apply keepsP_arm_SYNC.
    Qed.

    (** the mode loop *)
    Theorem inf_loop_keepsP : forall w, G (w_s w) ->
      pi (w_s (snd (inf_loop iv flush w))) = pi (w_s w) /\ G (w_s (snd (inf_loop iv flush w))).
    Proof.
      intros w Hg. unfold inf_loop. rewrite iterZ_nat.
      set (stepA := fun w0 : iw => match dispatch iv flush w0 with
                                   | ARun _ w' => inl w' | ALeave w' => inr (SLeave, w') | ARet rc w' => inr (SRet rc, w') end).
      assert (STEP : forall w0, G (w_s w0) ->
                pi (w_s (match stepA w0 with inl w' => w' | inr (_, w') => w' end)) = pi (w_s w0)).
      { intros w0 G0. subst stepA. cbn beta. pose proof (dispatch_keepsP w0 G0) as K. unfold res_w in K.
        destruct (dispatch iv flush w0) as [a w'|w'|rc w']; exact K. }
      assert (ITER : forall k w0, G (w_s w0) ->
                pi (w_s (match iterK_nat k stepA w0 with inl w' => w' | inr (_, w') => w' end)) = pi (w_s w0)).
      { induction k as [|k IH]; intros w0 G0; cbn [iterK_nat]; [reflexivity|].
        pose proof (STEP w0 G0) as K. destruct (stepA w0) as [w'|[st w']]; [| exact K].
        rewrite <- K. apply IH. exact (G_pi _ _ K G0). }
      pose proof (ITER (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w Hg) as K.
      destruct (iterK_nat _ stepA w) as [w'|[st w']]; cbn [snd]; (split; [exact K| exact (G_pi _ _ K Hg)]).
    Qed.
  End Arms.
End KeepP.

(* ======================================================================== *)
(** ** Instance 1: [is_head] (mz's premise [dispatch_keeps_head]), hence the premise-free entry theorems *)
(* ======================================================================== *)
Theorem dispatch_keeps : forall iv flush, dispatch_keeps_head iv flush.
Proof.
  intros iv flush w.
  apply (dispatch_keepsP is_head (fun _ => True) (fun _ => True) (fun _ _ _ _ => I)
           (fun s v _ _ => ih_mode s v) (fun _ _ => I) (fun _ _ => I)
           ih_last ih_flags ih_dmax ih_check ih_total ih_hold ih_bits ih_length ih_offset ih_extra ih_lencode
           ih_distcode ih_lenbits ih_distbits ih_ncode ih_nlen ih_ndist ih_have ih_next ih_lens ih_work ih_codes ih_back ih_was
           (or_introl ih_wbits) iv flush w I).
Qed.

Theorem inf_loop_h_headless : forall iv flush w h, is_head (w_s w) = 0 ->
  inf_loop_h iv flush (w, h) = (fst (inf_loop iv flush w), (snd (inf_loop iv flush w), h)).
Proof. intros iv flush w h H. apply (inf_loop_h_sim iv flush (dispatch_keeps iv flush) w h H). Qed.

Theorem inflate_hm_headless' : forall iv {St} (hooks : zhooks St) flush s zc hd,
  is_head s = 0 ->
  inflate_hm iv hooks s zc flush hd = (ZIface.sbind (inflate_mh iv hooks s zc flush) (fun r => sret (r, hd))).
Proof. intros. apply inflate_hm_headless; [apply dispatch_keeps | assumption]. Qed.

(* ======================================================================== *)
(** ** Instance 2: the block ids and wbits, under the guard wbits <> 0 *)
(* ======================================================================== *)
Definition ibk (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_wbits s, is_head s).
Definition wbnz (s : inflate_state) : Prop := (is_wbits s =? 0) = false.

Lemma ibk_wbits : forall s s', ibk s' = ibk s -> is_wbits s' = is_wbits s.
Proof. intros s s' E. unfold ibk in E. injection E. intros _ E1 _ _. exact E1. Qed.
Lemma ibk_self : forall s s', ibk s' = ibk s -> is_self_blk s' = is_self_blk s.
Proof. intros s s' E. unfold ibk in E. injection E. intros _ _ _ E1. exact E1. Qed.
Lemma ibk_wblk : forall s s', ibk s' = ibk s -> is_window_blk s' = is_window_blk s.
Proof. intros s s' E. unfold ibk in E. injection E. intros _ _ E1 _. exact E1. Qed.
Lemma ibk_head : forall s s', ibk s' = ibk s -> is_head s' = is_head s.
Proof. intros s s' E. unfold ibk in E. injection E. intros E1 _ _ _. exact E1. Qed.
Lemma ibk_wbnz : forall s s', ibk s' = ibk s -> wbnz s -> wbnz s'.
Proof. intros s s' E Hg. unfold wbnz in *. rewrite (ibk_wbits s s' E). exact Hg. Qed.
Lemma wbnz_false : forall s, wbnz s -> (is_wbits s =? 0) = false.
Proof. intros s H. exact H. Qed.

Lemma ib_mode : forall s v, ibk (iset_mode s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_last : forall s v, ibk (iset_last s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_flags : forall s v, ibk (iset_flags s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_dmax : forall s v, ibk (iset_dmax s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_check : forall s v, ibk (iset_check s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_total : forall s v, ibk (iset_total s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_hold : forall s v, ibk (iset_hold s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_bits : forall s v, ibk (iset_bits s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_length : forall s v, ibk (iset_length s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_offset : forall s v, ibk (iset_offset s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_extra : forall s v, ibk (iset_extra s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_lencode : forall s v, ibk (iset_lencode s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_distcode : forall s v, ibk (iset_distcode s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_lenbits : forall s v, ibk (iset_lenbits s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_distbits : forall s v, ibk (iset_distbits s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_ncode : forall s v, ibk (iset_ncode s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_nlen : forall s v, ibk (iset_nlen s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_ndist : forall s v, ibk (iset_ndist s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_have : forall s v, ibk (iset_have s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_next : forall s v, ibk (iset_next s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_lens : forall s v, ibk (iset_lens s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_work : forall s v, ibk (iset_work s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_codes : forall s v, ibk (iset_codes s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_back : forall s v, ibk (iset_back s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_was : forall s v, ibk (iset_was s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
(** the setters OUTSIDE the loop that ZLogUncompress meets (updatewindow, the leave path) *)
Lemma ib_wsize : forall s v, ibk (iset_wsize s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_whave : forall s v, ibk (iset_whave s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_wnext : forall s v, ibk (iset_wnext s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma ib_window : forall s v, ibk (iset_window s v) = ibk s. Proof. intros s v; destruct s; reflexivity. Qed.

Theorem dispatch_keepsB : forall iv flush, keepsP ibk wbnz (dispatch iv flush).
Proof.
  intros iv flush.
  exact (dispatch_keepsP ibk wbnz (fun _ => True) ibk_wbnz
           (fun s v _ _ => ib_mode s v) (fun _ _ => I) (fun _ _ => I) ib_last ib_flags ib_dmax ib_check ib_total ib_hold ib_bits ib_length ib_offset ib_extra ib_lencode
           ib_distcode ib_lenbits ib_distbits ib_ncode ib_nlen ib_ndist ib_have ib_next ib_lens ib_work ib_codes ib_back ib_was
           (or_intror (or_introl wbnz_false)) iv flush).
Qed.

Theorem inf_loop_keepsB : forall iv flush w, wbnz (w_s w) ->
  ibk (w_s (snd (inf_loop iv flush w))) = ibk (w_s w) /\ wbnz (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w Hg.
  exact (inf_loop_keepsP ibk wbnz (fun _ => True) ibk_wbnz
           (fun s v _ _ => ib_mode s v) (fun _ _ => I) (fun _ _ => I) ib_last ib_flags ib_dmax ib_check ib_total ib_hold ib_bits ib_length ib_offset ib_extra ib_lencode
           ib_distcode ib_lenbits ib_distbits ib_ncode ib_nlen ib_ndist ib_have ib_next ib_lens ib_work ib_codes ib_back ib_was
           (or_intror (or_introl wbnz_false)) iv flush w Hg).
Qed.

(* ======================================================================== *)
(** ** Instance 3: MODE LEGALITY — the loop only ever stores the 32 mode literals, all inside [HEAD, SYNC], so a legal mode
      stays legal ([inflateStateCheck] stays false: what inflateEnd needs to free the stream's blocks) *)
(* ======================================================================== *)
Definition mode_okb (m : Z) : bool := (HEAD <=? m) && (m <=? SYNC).
Definition pmode (s : inflate_state) : bool := mode_okb (is_mode s).
Definition gmode (s : inflate_state) : Prop := pmode s = true.

Lemma gmode_check : forall s, gmode s <-> inflateStateCheck s = false.
Proof.
  intros s. unfold gmode, pmode, mode_okb, inflateStateCheck.
  rewrite Bool.andb_true_iff, Bool.orb_false_iff, !Z.leb_le, !Z.ltb_ge. tauto.
Qed.
Lemma MODES_ok : Forall (fun v => mode_okb v = true) (MODES).
Proof. unfold MODES. repeat constructor. Qed.

Lemma pm_last : forall s v, pmode (iset_last s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_flags : forall s v, pmode (iset_flags s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_dmax : forall s v, pmode (iset_dmax s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_check : forall s v, pmode (iset_check s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_total : forall s v, pmode (iset_total s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_hold : forall s v, pmode (iset_hold s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_bits : forall s v, pmode (iset_bits s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_length : forall s v, pmode (iset_length s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_offset : forall s v, pmode (iset_offset s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_extra : forall s v, pmode (iset_extra s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_lencode : forall s v, pmode (iset_lencode s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_distcode : forall s v, pmode (iset_distcode s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_lenbits : forall s v, pmode (iset_lenbits s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_distbits : forall s v, pmode (iset_distbits s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_ncode : forall s v, pmode (iset_ncode s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_nlen : forall s v, pmode (iset_nlen s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_ndist : forall s v, pmode (iset_ndist s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_have : forall s v, pmode (iset_have s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_next : forall s v, pmode (iset_next s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_lens : forall s v, pmode (iset_lens s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_work : forall s v, pmode (iset_work s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_codes : forall s v, pmode (iset_codes s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_back : forall s v, pmode (iset_back s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_was : forall s v, pmode (iset_was s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_wbits : forall s v, pmode (iset_wbits s v) = pmode s. Proof. intros s v; destruct s; reflexivity. Qed.
Lemma pm_mode : forall s v, mode_okb v = true -> gmode s -> pmode (iset_mode s v) = pmode s.
Proof. intros s v Hv Hg. unfold gmode in Hg. rewrite Hg. unfold pmode. rewrite is_mode_set_mode. exact Hv. Qed.
Lemma gmode_pi : forall s s', pmode s' = pmode s -> gmode s -> gmode s'.
Proof. intros s s' E Hg. unfold gmode in *. rewrite E. exact Hg. Qed.
Lemma MODES_PM : forall v, In v MODES -> mode_okb v = true.
Proof. intros v Hin. exact (proj1 (Forall_forall _ _) MODES_ok v Hin). Qed.
Lemma gmode_PM : forall s, gmode s -> mode_okb (is_mode s) = true.
Proof. intros s Hg. exact Hg. Qed.

Theorem inf_loop_mode : forall iv flush w, gmode (w_s w) -> gmode (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w Hg.
  exact (proj2 (inf_loop_keepsP pmode gmode (fun v => mode_okb v = true) gmode_pi
           pm_mode MODES_PM gmode_PM pm_last pm_flags pm_dmax pm_check pm_total pm_hold pm_bits pm_length pm_offset pm_extra pm_lencode
           pm_distcode pm_lenbits pm_distbits pm_ncode pm_nlen pm_ndist pm_have pm_next pm_lens pm_work pm_codes pm_back pm_was
           (or_introl pm_wbits) iv flush w Hg)).
Qed.
