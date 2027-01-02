(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate HarnessFacts.
Local Open Scope Z_scope.

 
Definition wrw (w : iw) (h : Z) : iw := mkW (iset_reqwrap (w_s w) h) (w_c w) (w_r w).

Definition amap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

 
Definition robw {A} (m : AM A) : Prop := forall w h, m (wrw w h) = amap (fun w' => wrw w' h) (m w).

 
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall y, f y = g y) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  intros A B n. induction n as [|n IH]; intros f g a E; [reflexivity|].
  cbn [iterK_nat]. rewrite E. destruct (g a); [apply IH; exact E| reflexivity].
Qed.
Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall y, f y = g y) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a E. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ f g a E). reflexivity. Qed.

Lemma iterK_nat_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  R a a' -> match iterK_nat n f a, iterK_nat n g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end.
Proof.
  intros A A' B B' R Q n. induction n as [|n IH]; intros f g a a' H Ra; cbn [iterK_nat]; [exact Ra|].
  pose proof (H a a' Ra) as Ha. destruct (f a), (g a'); try contradiction; [apply IH; assumption| exact Ha].
Qed.
Lemma iterZ_rel : forall {A A' B B'} (R : A -> A' -> Prop) (Q : B -> B' -> Prop) n (f : A -> A + B) (g : A' -> A' + B')
                         (d : A -> B) (d' : A' -> B') a a',
  (forall a a', R a a' -> match f a, g a' with inl x, inl x' => R x x' | inr b, inr b' => Q b b' | _, _ => False end) ->
  (forall a a', R a a' -> Q (d a) (d' a')) -> R a a' -> Q (iterZ n f d a) (iterZ n g d' a').
Proof.
  intros A A' B B' R Q n f g d d' a a' H Hd Ra. rewrite !iterZ_nat.
  pose proof (iterK_nat_rel R Q (Z.to_nat n) f g a a' H Ra) as X.
  destruct (iterK_nat _ f a), (iterK_nat _ g a'); try contradiction; [apply Hd; exact X| exact X].
Qed.

 
Lemma code_at_rqw : forall s h p i, code_at (iset_reqwrap s h) p i = code_at s p i.
Proof. intros s h [o| |] i; reflexivity. Qed.


Lemma zprq_dodist_fun_rqw : forall k x s h, dodist k x (iset_reqwrap s h) = dodist k x s.
Proof.
  induction k as [|k IH]; intros x s h; [reflexivity|].
  cbn beta iota delta [dodist]. rewrite IH. reflexivity.
Qed.
Lemma dodist_rqw : forall k x s h here f, dodist k x (iset_reqwrap s h) here f = dodist k x s here f.
Proof. intros k x s h here f. rewrite zprq_dodist_fun_rqw. reflexivity. Qed.
Lemma dolen_rqw : forall k x s h here f, dolen k x (iset_reqwrap s h) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s h here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_rqw, ?dodist_rqw, ?IH. reflexivity.
Qed.
Lemma fast_trip_rqw : forall x s h f, fast_trip x (iset_reqwrap s h) f = fast_trip x s f.
Proof. intros x s h f. unfold fast_trip. cbv zeta. rewrite code_at_rqw, dolen_rqw. reflexivity. Qed.

Lemma robw_inflate_fast : forall w h, inflate_fast (wrw w h) = wrw (inflate_fast w) h.
Proof.
  intros [s c r] h. unfold inflate_fast, wrw. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_rqw; reflexivity].
  destruct s. cbn [InflateState.iset_reqwrap InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

 
Lemma robw_ret : forall {A} (a : A), robw (aret a).
Proof. intros A a w h. reflexivity. Qed.
Lemma robw_leave : forall {A}, robw (@aleave A).
Proof. intros A w h. reflexivity. Qed.
Lemma robw_return : forall {A} rc, robw (@areturn A rc).
Proof. intros A rc w h. reflexivity. Qed.
Lemma robw_bind : forall {A B} (m : AM A) (k : A -> AM B), robw m -> (forall a, robw (k a)) -> robw (abind m k).
Proof.
  intros A B m k Hm Hk w h. unfold abind. rewrite Hm.
  destruct (m w) as [a w'|w'|rc w']; cbn [amap]; [apply Hk| reflexivity| reflexivity].
Qed.
Lemma robw_if : forall {A} (b : bool) (m1 m2 : AM A), robw m1 -> robw m2 -> robw (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma robw_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s h, k (iset_reqwrap s h) = k s) -> (forall s, robw (k s)) -> robw (abind (gs (fun s => s)) k).
Proof. intros B k Hk Hs [s c r] h. unfold abind, gs. cbn [w_s wrw]. rewrite Hk. exact (Hs s (mkW s c r) h). Qed.
Lemma robw_gs : forall {A} (f : inflate_state -> A), (forall s h, f (iset_reqwrap s h) = f s) -> robw (gs f).
Proof. intros A f Hf [s c r] h. unfold gs. cbn [w_s wrw amap]. rewrite Hf. reflexivity. Qed.
Lemma robw_gr : forall {A} (f : iregs -> A), robw (gr f).
Proof. intros A f w h. reflexivity. Qed.
Lemma robw_ur : forall f, robw (ur f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma robw_uc : forall f, robw (uc f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma robw_us : forall f, (forall s h, f (iset_reqwrap s h) = iset_reqwrap (f s) h) -> robw (us f).
Proof. intros f Hf [s c r] h. unfold us, wset_s. cbn [w_s w_c w_r wrw amap]. rewrite Hf. reflexivity. Qed.
Lemma robw_aget : forall {B} (k : iw -> AM B), (forall w h, k (wrw w h) = k w) -> (forall w, robw (k w)) -> robw (abind aget k).
Proof. intros B k Hk Hw w h. unfold abind, aget. rewrite Hk. apply Hw. Qed.
Lemma robw_amodify : forall f, (forall w h, f (wrw w h) = wrw (f w) h) -> robw (amodify f).
Proof. intros f Hf w h. unfold amodify. cbn [amap]. rewrite Hf. reflexivity. Qed.
Lemma robw_PULLBYTE : robw PULLBYTE.
Proof. intros [s c r] h. unfold PULLBYTE. cbn [w_r w_c wrw]. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma robw_NEEDBITS_k : forall k n, robw (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply robw_ret|].
  apply robw_bind; [apply robw_gr| intros b; apply robw_if; [apply robw_bind; [apply robw_PULLBYTE| intros _; apply IH]| apply robw_ret]].
Qed.
Lemma robw_DECODE_k : forall k p idx need, robw (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply robw_bind; [apply robw_gr| intros hd; apply robw_gs; intros s h; apply code_at_rqw].
  - apply robw_bind; [apply robw_gr| intros hd]. apply robw_bind; [apply robw_gr| intros b].
    apply robw_bind; [apply robw_gs; intros s h; apply code_at_rqw| intros here].
    apply robw_if; [apply robw_ret| apply robw_bind; [apply robw_PULLBYTE| intros _; apply IH]].
Qed.
Lemma robw_crc_input : forall n, robw (crc_input n).
Proof. intros n [s c r] h. reflexivity. Qed.
Lemma robw_fast : robw (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. apply robw_amodify. intros w h. change (RESTORE (wrw w h)) with (wrw (RESTORE w) h). rewrite robw_inflate_fast. reflexivity. Qed.

 
Lemma is_check_rqw : forall s h, is_check (iset_reqwrap s h) = is_check s.
Proof. reflexivity. Qed.
Lemma check_rqw : forall s h v, iset_check (iset_reqwrap s h) v = iset_reqwrap (iset_check s v) h.
Proof. reflexivity. Qed.
Lemma is_window_rqw : forall s h, is_window (iset_reqwrap s h) = is_window s.
Proof. reflexivity. Qed.
Ltac us_comm_rqw := let s := fresh "s" in let h := fresh "h" in intros s h;
  first [(cbv beta; rewrite is_check_rqw, check_rqw; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].

Ltac robw_t := first [assumption | robw_t0]
with robw_t0 :=
  lazymatch goal with
  | |- robw (abind (gs (fun s => s)) _) => apply robw_gs_id; [intros ? ?; reflexivity| intros ?; robw_t]
  | |- robw (abind aget _) => apply robw_aget; [intros ? ?; reflexivity| intros ?; robw_t]
  | |- robw (abind _ _) => apply robw_bind; [robw_t| intros ?; robw_t]
  | |- robw (if _ then _ else _) => apply robw_if; robw_t
  | |- robw (match ?e with pair _ _ => _ end) => destruct e; robw_t
  | |- robw (match ?e with Some _ => _ | None => _ end) => destruct e; robw_t
  | |- robw (aret _) => apply robw_ret
  | |- robw aleave => apply robw_leave
  | |- robw (areturn _) => apply robw_return
  | |- robw (gr _) => apply robw_gr
  | |- robw (ur _) => apply robw_ur
  | |- robw (uc _) => apply robw_uc
  | |- robw (gs _) => apply robw_gs; intros ? ?; reflexivity
  | |- robw (us _) => apply robw_us; us_comm_rqw
  | |- robw PULLBYTE => apply robw_PULLBYTE
  | |- robw (NEEDBITS_k _ _) => apply robw_NEEDBITS_k
  | |- robw (DECODE_k _ _ _ _) => apply robw_DECODE_k
  | |- robw (crc_input _) => apply robw_crc_input
  | |- robw (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact robw_fast
  | |- robw (amodify RESTORE) => apply robw_amodify; intros ? ?; reflexivity
  | |- robw (fun w => _) => let h := fresh "h" in intros [? ? ?] h; cbv beta; unfold wrw; cbn [w_s w_c w_r];
                            rewrite ?is_window_rqw;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            reflexivity
  | |- robw _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; robw_t
  | |- robw _ => progress cbv zeta; robw_t
  end.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma robw_lenlens_while1 : forall k, robw (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; robw_t. Qed.
  Lemma robw_lenlens_while2 : forall k, robw (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; robw_t. Qed.
  Lemma robw_codelens_body : robw codelens_body.
  Proof. unfold codelens_body. robw_t. Qed.
  Lemma robw_codelens_while : forall k, robw (codelens_while k).
  Proof. pose proof robw_codelens_body. induction k as [|k IH]; cbn [codelens_while]; robw_t. Qed.

  Lemma robw_dispatch : robw (dispatch iv flush).
  Proof.
    pose proof (robw_lenlens_while1 19) as W1. pose proof (robw_lenlens_while2 19) as W2.
    pose proof (robw_codelens_while 321) as W3.
    unfold dispatch. apply robw_gs_id; [intros ? ?; reflexivity| intros s]. cbv zeta.
    repeat apply robw_if.
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: robw_t.
  Qed.

   
  Lemma inf_loop_rqw : forall w h,
    inf_loop iv flush (wrw w h) = (fst (inf_loop iv flush w), wrw (snd (inf_loop iv flush w)) h).
  Proof.
    intros w h. unfold inf_loop. change (w_c (wrw w h)) with (w_c w).
    apply (iterZ_rel (fun x y => x = wrw y h) (fun a b => a = (fst b, wrw (snd b) h))); [| | reflexivity].
    - intros x y ->. cbv beta. rewrite robw_dispatch. destruct (dispatch iv flush y); reflexivity.
    - intros x y ->. reflexivity.
  Qed.
End Arms.

 
 
 

 
Section WinFields.
  Variables (s : inflate_state) (v : Z) (a : arr).
  Lemma wsize_wsize : is_wsize (iset_wsize s v) = v. Proof. reflexivity. Qed.
  Lemma wsize_whave : is_wsize (iset_whave s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_wnext : is_wsize (iset_wnext s v) = is_wsize s. Proof. reflexivity. Qed.
  Lemma wsize_window : is_wsize (iset_window s a) = is_wsize s. Proof. reflexivity. Qed.
  Lemma whave_wsize : is_whave (iset_wsize s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_whave : is_whave (iset_whave s v) = v. Proof. reflexivity. Qed.
  Lemma whave_wnext : is_whave (iset_wnext s v) = is_whave s. Proof. reflexivity. Qed.
  Lemma whave_window : is_whave (iset_window s a) = is_whave s. Proof. reflexivity. Qed.
  Lemma wnext_wsize : is_wnext (iset_wsize s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_whave : is_wnext (iset_whave s v) = is_wnext s. Proof. reflexivity. Qed.
  Lemma wnext_wnext : is_wnext (iset_wnext s v) = v. Proof. reflexivity. Qed.
  Lemma wnext_window : is_wnext (iset_window s a) = is_wnext s. Proof. reflexivity. Qed.
  Lemma window_wsize : is_window (iset_wsize s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_whave : is_window (iset_whave s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_wnext : is_window (iset_wnext s v) = is_window s. Proof. reflexivity. Qed.
  Lemma window_window : is_window (iset_window s a) = a. Proof. reflexivity. Qed.
  Lemma wbits_wsize : is_wbits (iset_wsize s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_whave : is_wbits (iset_whave s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_wnext : is_wbits (iset_wnext s v) = is_wbits s. Proof. reflexivity. Qed.
  Lemma wbits_window : is_wbits (iset_window s a) = is_wbits s. Proof. reflexivity. Qed.
End WinFields.

 
Section ReqFields.
  Variables (s : inflate_state) (h v : Z) (a : arr).
  Lemma wsize_rqw : iset_wsize (iset_reqwrap s h) v = iset_reqwrap (iset_wsize s v) h. Proof. reflexivity. Qed.
  Lemma whave_rqw : iset_whave (iset_reqwrap s h) v = iset_reqwrap (iset_whave s v) h. Proof. reflexivity. Qed.
  Lemma wnext_rqw : iset_wnext (iset_reqwrap s h) v = iset_reqwrap (iset_wnext s v) h. Proof. reflexivity. Qed.
  Lemma window_rqw : iset_window (iset_reqwrap s h) a = iset_reqwrap (iset_window s a) h. Proof. reflexivity. Qed.
  Lemma total_rqw : iset_total (iset_reqwrap s h) v = iset_reqwrap (iset_total s v) h. Proof. reflexivity. Qed.
  Lemma mode_rqw : iset_mode (iset_reqwrap s h) v = iset_reqwrap (iset_mode s v) h. Proof. reflexivity. Qed.
  Lemma hold_rqw : iset_hold (iset_reqwrap s h) v = iset_reqwrap (iset_hold s v) h. Proof. reflexivity. Qed.
  Lemma bits_rqw : iset_bits (iset_reqwrap s h) v = iset_reqwrap (iset_bits s v) h. Proof. reflexivity. Qed.
  Lemma is_wsize_rqw : is_wsize (iset_reqwrap s h) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_rqw : is_whave (iset_reqwrap s h) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_rqw : is_wnext (iset_reqwrap s h) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_wbits_rqw : is_wbits (iset_reqwrap s h) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_window_blk_rqw : is_window_blk (iset_reqwrap s h) = is_window_blk s. Proof. reflexivity. Qed.
  Lemma is_total_rqw : is_total (iset_reqwrap s h) = is_total s. Proof. reflexivity. Qed.
  Lemma is_wrap_rqw : is_wrap (iset_reqwrap s h) = is_wrap s. Proof. reflexivity. Qed.
  Lemma is_bits_rqw : is_bits (iset_reqwrap s h) = is_bits s. Proof. reflexivity. Qed.
  Lemma is_last_rqw : is_last (iset_reqwrap s h) = is_last s. Proof. reflexivity. Qed.
  Lemma is_mode_rqw : is_mode (iset_reqwrap s h) = is_mode s. Proof. reflexivity. Qed.
  Lemma ucb_rqw : UPDATE_CHECK_bytes (iset_reqwrap s h) = UPDATE_CHECK_bytes s. Proof. reflexivity. Qed.
  Lemma leave_need_rqw : forall flush c r, leave_need flush (iset_reqwrap s h) c r = leave_need flush s c r.
  Proof. reflexivity. Qed.
  Lemma uw_fresh_rqw : forall b g, uw_fresh (iset_reqwrap s h) b g = iset_reqwrap (uw_fresh s b g) h.
  Proof. reflexivity. Qed.
End ReqFields.
#[local] Hint Rewrite wsize_rqw whave_rqw wnext_rqw window_rqw total_rqw mode_rqw hold_rqw bits_rqw check_rqw
  is_wsize_rqw is_whave_rqw is_wnext_rqw is_window_rqw is_wbits_rqw is_window_blk_rqw is_total_rqw is_wrap_rqw
  is_check_rqw is_bits_rqw is_last_rqw is_mode_rqw ucb_rqw leave_need_rqw uw_fresh_rqw
  wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window wnext_wsize
  wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize wbits_whave
  wbits_wnext wbits_window : rqwdb.



Lemma zprq_uwg_if_rqw : forall (g : inflate_state -> inflate_state) (b : bool) x y,
  (if b then g x else g y) = g (if b then x else y).
Proof. intros g [|] x y; reflexivity. Qed.

Lemma zprq_uw_core_g_rqw : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s src e cp, uw_core (g s) src e cp = g (uw_core s src e cp).
Proof.
  intros g Gsz Ghv Gnx Gwn Gwb Csz Chv Cnx Cwn s src e cp. unfold uw_core.
  rewrite Gsz, Gwb, Csz, Cnx, Chv, (zprq_uwg_if_rqw g).
  set (t := if is_wsize s =? 0 then _ else _). clearbody t. cbv zeta.
  

  rewrite ?Gsz, ?Gnx.
  destruct (is_wsize t <=? cp); cbv beta iota.
  - repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqw g)).
    reflexivity.
  - match goal with |- context [if negb (?c =? 0) then _ else _] => destruct (negb (c =? 0)) end; cbv beta iota.
    + repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqw g)).
      reflexivity.
    + repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqw g)).
      reflexivity.
Qed.

Lemma uw_core_rqw : forall s h src e cp, uw_core (iset_reqwrap s h) src e cp = iset_reqwrap (uw_core s src e cp) h.
Proof.
  intros s h src e cp.
  exact (zprq_uw_core_g_rqw (fun s => iset_reqwrap s h) (fun s => is_wsize_rqw s h) (fun s => is_whave_rqw s h)
           (fun s => is_wnext_rqw s h) (fun s => is_window_rqw s h) (fun s => is_wbits_rqw s h)
           (fun s v => wsize_rqw s h v) (fun s v => whave_rqw s h v) (fun s v => wnext_rqw s h v)
           (fun s a => window_rqw s h a) s src e cp).
Qed.
#[local] Hint Rewrite uw_core_rqw : rqwdb.

Lemma leave_tail_rqw : forall flush s h c r,
  leave_tail flush (iset_reqwrap s h) c r = (iset_reqwrap (fst (leave_tail flush s c r)) h, snd (leave_tail flush s c r)).
Proof.
  intros flush s h c r. unfold leave_tail. cbv zeta. autorewrite with rqwdb.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; autorewrite with rqwdb; reflexivity.
Qed.

Lemma inf_leave_p_rqw : forall ans flush w h,
  inf_leave_p ans flush (wrw w h) = let '((s', z), a) := inf_leave_p ans flush w in ((iset_reqwrap s' h, z), a).
Proof.
  intros ans flush [s c r] h. unfold inf_leave_p, wrw, RESTORE. cbn [w_s w_c w_r]. cbv zeta. autorewrite with rqwdb.
  destruct (leave_need flush _ _ _); [| rewrite leave_tail_rqw; destruct (leave_tail _ _ _ _); reflexivity].
  destruct (is_window_blk _); [rewrite leave_tail_rqw; destruct (leave_tail _ _ _ _); reflexivity|].
  destruct ans as [[b g]|]; autorewrite with rqwdb; [rewrite leave_tail_rqw; destruct (leave_tail _ _ _ _)|]; reflexivity.
Qed.

 
Definition sent (s : inflate_state) : inflate_state := if is_mode s =? TYPE then iset_mode s TYPEDO else s.
Definition wentry (s : inflate_state) (c : icall) : iw :=
  let w := LOAD (mkW s c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
  wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK).

Lemma inflate_p_entry : forall iv ans s zc flush, inflateStateCheck s = false ->
  inflate_p iv ans s zc flush =
    let '(stop, w) := inf_loop iv flush (wentry (sent s) (icall_of_zcall zc)) in
    match stop with SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None) | SLeave => inf_leave_p ans flush w end.
Proof. intros iv ans s zc flush Hc. unfold inflate_p. rewrite Hc. reflexivity. Qed.

Lemma sent_rqw : forall s h, sent (iset_reqwrap s h) = iset_reqwrap (sent s) h.
Proof. intros s h. unfold sent. rewrite is_mode_rqw. destruct (is_mode s =? TYPE); reflexivity. Qed.
Lemma wentry_rqw : forall s h c, wentry (iset_reqwrap s h) c = wrw (wentry s c) h.
Proof. reflexivity. Qed.

Theorem inflate_p_rqw : forall iv ans s zc flush h,
  inflate_p iv ans (iset_reqwrap s h) zc flush = let '((s', z), a) := inflate_p iv ans s zc flush in ((iset_reqwrap s' h, z), a).
Proof.
  intros iv ans s zc flush h. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. change (inflateStateCheck (iset_reqwrap s h)) with (inflateStateCheck s). rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv ans (iset_reqwrap s h) zc flush) by exact Hc. rewrite (inflate_p_entry iv ans s zc flush Hc).
    rewrite sent_rqw, wentry_rqw, inf_loop_rqw.
    destruct (inf_loop iv flush (wentry (sent s) (icall_of_zcall zc))) as [[|rc] w]; cbn [fst snd];
      [rewrite inf_leave_p_rqw; reflexivity| reflexivity].
Qed.

 
Lemma inf_loop_entry_rqw : forall iv flush s h c,
  inf_loop iv flush (wentry (sent (iset_reqwrap s h)) c)
  = (fst (inf_loop iv flush (wentry (sent s) c)), wrw (snd (inf_loop iv flush (wentry (sent s) c))) h).
Proof. intros iv flush s h c. rewrite sent_rqw, wentry_rqw. apply inf_loop_rqw. Qed.

 
Lemma iset_reqwrap_eta : forall s, iset_reqwrap s (is_reqwrap s) = s.
Proof. intros []. reflexivity. Qed.

Lemma inflate_p_keep_rqw : forall iv ans s zc fl, is_reqwrap (fst (fst (inflate_p iv ans s zc fl))) = is_reqwrap s.
Proof.
  intros iv ans s zc fl. pose proof (inflate_p_rqw iv ans s zc fl (is_reqwrap s)) as E.
  rewrite iset_reqwrap_eta in E. destruct (inflate_p iv ans s zc fl) as [[s' z] a]. cbn [fst].
  apply (f_equal (fun p => is_reqwrap (fst (fst p)))) in E. cbn [fst] in E. rewrite E. reflexivity.
Qed.

Lemma inf_loop_keep_rqw : forall iv flush w, is_reqwrap (w_s (snd (inf_loop iv flush w))) = is_reqwrap (w_s w).
Proof.
  intros iv flush [s c r]. pose proof (inf_loop_rqw iv flush (mkW s c r) (is_reqwrap s)) as E.
  unfold wrw in E. cbn [w_s w_c w_r] in E. rewrite iset_reqwrap_eta in E.
  destruct (inf_loop iv flush (mkW s c r)) as [stop [s' c' r']]. cbn [fst snd w_s w_c w_r] in E |- *.
  apply (f_equal (fun p => is_reqwrap (w_s (snd p)))) in E. cbn [snd w_s] in E. rewrite E. reflexivity.
Qed.
