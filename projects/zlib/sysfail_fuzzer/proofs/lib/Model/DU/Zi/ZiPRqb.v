(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate HarnessFacts.
Local Open Scope Z_scope.

 
Definition wrb (w : iw) (h : Z) : iw := mkW (iset_reqbits (w_s w) h) (w_c w) (w_r w).

Definition amap {A} (f : iw -> iw) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (f w)
  | ALeave w => ALeave (f w)
  | ARet rc w => ARet rc (f w)
  end.

 
Definition robb {A} (m : AM A) : Prop := forall w h, m (wrb w h) = amap (fun w' => wrb w' h) (m w).

 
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

 
Lemma code_at_rqb : forall s h p i, code_at (iset_reqbits s h) p i = code_at s p i.
Proof. intros s h [o| |] i; reflexivity. Qed.


Lemma zprq_dodist_fun_rqb : forall k x s h, dodist k x (iset_reqbits s h) = dodist k x s.
Proof.
  induction k as [|k IH]; intros x s h; [reflexivity|].
  cbn beta iota delta [dodist]. rewrite IH. reflexivity.
Qed.
Lemma dodist_rqb : forall k x s h here f, dodist k x (iset_reqbits s h) here f = dodist k x s here f.
Proof. intros k x s h here f. rewrite zprq_dodist_fun_rqb. reflexivity. Qed.
Lemma dolen_rqb : forall k x s h here f, dolen k x (iset_reqbits s h) here f = dolen k x s here f.
Proof.
  induction k as [|k IH]; intros x s h here f; [reflexivity|].
  cbn [dolen]. cbv zeta. rewrite ?code_at_rqb, ?dodist_rqb, ?IH. reflexivity.
Qed.
Lemma fast_trip_rqb : forall x s h f, fast_trip x (iset_reqbits s h) f = fast_trip x s f.
Proof. intros x s h f. unfold fast_trip. cbv zeta. rewrite code_at_rqb, dolen_rqb. reflexivity. Qed.

Lemma robb_inflate_fast : forall w h, inflate_fast (wrb w h) = wrb (inflate_fast w) h.
Proof.
  intros [s c r] h. unfold inflate_fast, wrb. cbn [w_s w_c w_r].
  erewrite iterZ_ext; [| intros y; rewrite fast_trip_rqb; reflexivity].
  destruct s. cbn [InflateState.iset_reqbits InflateState.is_wsize InflateState.is_whave InflateState.is_wnext InflateState.is_window
                  InflateState.is_lenbits InflateState.is_distbits InflateState.is_sane InflateState.is_hold InflateState.is_bits].
  destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; reflexivity.
Qed.

 
Lemma robb_ret : forall {A} (a : A), robb (aret a).
Proof. intros A a w h. reflexivity. Qed.
Lemma robb_leave : forall {A}, robb (@aleave A).
Proof. intros A w h. reflexivity. Qed.
Lemma robb_return : forall {A} rc, robb (@areturn A rc).
Proof. intros A rc w h. reflexivity. Qed.
Lemma robb_bind : forall {A B} (m : AM A) (k : A -> AM B), robb m -> (forall a, robb (k a)) -> robb (abind m k).
Proof.
  intros A B m k Hm Hk w h. unfold abind. rewrite Hm.
  destruct (m w) as [a w'|w'|rc w']; cbn [amap]; [apply Hk| reflexivity| reflexivity].
Qed.
Lemma robb_if : forall {A} (b : bool) (m1 m2 : AM A), robb m1 -> robb m2 -> robb (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma robb_gs_id : forall {B} (k : inflate_state -> AM B),
  (forall s h, k (iset_reqbits s h) = k s) -> (forall s, robb (k s)) -> robb (abind (gs (fun s => s)) k).
Proof. intros B k Hk Hs [s c r] h. unfold abind, gs. cbn [w_s wrb]. rewrite Hk. exact (Hs s (mkW s c r) h). Qed.
Lemma robb_gs : forall {A} (f : inflate_state -> A), (forall s h, f (iset_reqbits s h) = f s) -> robb (gs f).
Proof. intros A f Hf [s c r] h. unfold gs. cbn [w_s wrb amap]. rewrite Hf. reflexivity. Qed.
Lemma robb_gr : forall {A} (f : iregs -> A), robb (gr f).
Proof. intros A f w h. reflexivity. Qed.
Lemma robb_ur : forall f, robb (ur f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma robb_uc : forall f, robb (uc f).
Proof. intros f [s c r] h. reflexivity. Qed.
Lemma robb_us : forall f, (forall s h, f (iset_reqbits s h) = iset_reqbits (f s) h) -> robb (us f).
Proof. intros f Hf [s c r] h. unfold us, wset_s. cbn [w_s w_c w_r wrb amap]. rewrite Hf. reflexivity. Qed.
Lemma robb_aget : forall {B} (k : iw -> AM B), (forall w h, k (wrb w h) = k w) -> (forall w, robb (k w)) -> robb (abind aget k).
Proof. intros B k Hk Hw w h. unfold abind, aget. rewrite Hk. apply Hw. Qed.
Lemma robb_amodify : forall f, (forall w h, f (wrb w h) = wrb (f w) h) -> robb (amodify f).
Proof. intros f Hf w h. unfold amodify. cbn [amap]. rewrite Hf. reflexivity. Qed.
Lemma robb_PULLBYTE : robb PULLBYTE.
Proof. intros [s c r] h. unfold PULLBYTE. cbn [w_r w_c wrb]. destruct (ir_have r =? 0); reflexivity. Qed.
Lemma robb_NEEDBITS_k : forall k n, robb (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply robb_ret|].
  apply robb_bind; [apply robb_gr| intros b; apply robb_if; [apply robb_bind; [apply robb_PULLBYTE| intros _; apply IH]| apply robb_ret]].
Qed.
Lemma robb_DECODE_k : forall k p idx need, robb (DECODE_k k p idx need).
Proof.
  induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
  - apply robb_bind; [apply robb_gr| intros hd; apply robb_gs; intros s h; apply code_at_rqb].
  - apply robb_bind; [apply robb_gr| intros hd]. apply robb_bind; [apply robb_gr| intros b].
    apply robb_bind; [apply robb_gs; intros s h; apply code_at_rqb| intros here].
    apply robb_if; [apply robb_ret| apply robb_bind; [apply robb_PULLBYTE| intros _; apply IH]].
Qed.
Lemma robb_crc_input : forall n, robb (crc_input n).
Proof. intros n [s c r] h. reflexivity. Qed.
Lemma robb_fast : robb (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof. apply robb_amodify. intros w h. change (RESTORE (wrb w h)) with (wrb (RESTORE w) h). rewrite robb_inflate_fast. reflexivity. Qed.

 
Lemma is_check_rqb : forall s h, is_check (iset_reqbits s h) = is_check s.
Proof. reflexivity. Qed.
Lemma check_rqb : forall s h v, iset_check (iset_reqbits s h) v = iset_reqbits (iset_check s v) h.
Proof. reflexivity. Qed.
Lemma is_window_rqb : forall s h, is_window (iset_reqbits s h) = is_window s.
Proof. reflexivity. Qed.
Ltac us_comm_rqb := let s := fresh "s" in let h := fresh "h" in intros s h;
  first [(cbv beta; rewrite is_check_rqb, check_rqb; reflexivity)
        | reflexivity
        | (destruct s; cbn -[loopZ iterZ icrc32_upd iadler32_upd]; cbv beta zeta;
           repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end; reflexivity)].

Ltac robb_t := first [assumption | robb_t0]
with robb_t0 :=
  lazymatch goal with
  | |- robb (abind (gs (fun s => s)) _) => apply robb_gs_id; [intros ? ?; reflexivity| intros ?; robb_t]
  | |- robb (abind aget _) => apply robb_aget; [intros ? ?; reflexivity| intros ?; robb_t]
  | |- robb (abind _ _) => apply robb_bind; [robb_t| intros ?; robb_t]
  | |- robb (if _ then _ else _) => apply robb_if; robb_t
  | |- robb (match ?e with pair _ _ => _ end) => destruct e; robb_t
  | |- robb (match ?e with Some _ => _ | None => _ end) => destruct e; robb_t
  | |- robb (aret _) => apply robb_ret
  | |- robb aleave => apply robb_leave
  | |- robb (areturn _) => apply robb_return
  | |- robb (gr _) => apply robb_gr
  | |- robb (ur _) => apply robb_ur
  | |- robb (uc _) => apply robb_uc
  | |- robb (gs _) => apply robb_gs; intros ? ?; reflexivity
  | |- robb (us _) => apply robb_us; us_comm_rqb
  | |- robb PULLBYTE => apply robb_PULLBYTE
  | |- robb (NEEDBITS_k _ _) => apply robb_NEEDBITS_k
  | |- robb (DECODE_k _ _ _ _) => apply robb_DECODE_k
  | |- robb (crc_input _) => apply robb_crc_input
  | |- robb (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact robb_fast
  | |- robb (amodify RESTORE) => apply robb_amodify; intros ? ?; reflexivity
  | |- robb (fun w => _) => let h := fresh "h" in intros [? ? ?] h; cbv beta; unfold wrb; cbn [w_s w_c w_r];
                            rewrite ?is_window_rqb;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            reflexivity
  | |- robb _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; robb_t
  | |- robb _ => progress cbv zeta; robb_t
  end.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma robb_lenlens_while1 : forall k, robb (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; robb_t. Qed.
  Lemma robb_lenlens_while2 : forall k, robb (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; robb_t. Qed.
  Lemma robb_codelens_body : robb codelens_body.
  Proof. unfold codelens_body. robb_t. Qed.
  Lemma robb_codelens_while : forall k, robb (codelens_while k).
  Proof. pose proof robb_codelens_body. induction k as [|k IH]; cbn [codelens_while]; robb_t. Qed.

  Lemma robb_dispatch : robb (dispatch iv flush).
  Proof.
    pose proof (robb_lenlens_while1 19) as W1. pose proof (robb_lenlens_while2 19) as W2.
    pose proof (robb_codelens_while 321) as W3.
    unfold dispatch. apply robb_gs_id; [intros ? ?; reflexivity| intros s]. cbv zeta.
    repeat apply robb_if.
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: robb_t.
  Qed.

   
  Lemma inf_loop_rqb : forall w h,
    inf_loop iv flush (wrb w h) = (fst (inf_loop iv flush w), wrb (snd (inf_loop iv flush w)) h).
  Proof.
    intros w h. unfold inf_loop. change (w_c (wrb w h)) with (w_c w).
    apply (iterZ_rel (fun x y => x = wrb y h) (fun a b => a = (fst b, wrb (snd b) h))); [| | reflexivity].
    - intros x y ->. cbv beta. rewrite robb_dispatch. destruct (dispatch iv flush y); reflexivity.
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
  Lemma wsize_rqb : iset_wsize (iset_reqbits s h) v = iset_reqbits (iset_wsize s v) h. Proof. reflexivity. Qed.
  Lemma whave_rqb : iset_whave (iset_reqbits s h) v = iset_reqbits (iset_whave s v) h. Proof. reflexivity. Qed.
  Lemma wnext_rqb : iset_wnext (iset_reqbits s h) v = iset_reqbits (iset_wnext s v) h. Proof. reflexivity. Qed.
  Lemma window_rqb : iset_window (iset_reqbits s h) a = iset_reqbits (iset_window s a) h. Proof. reflexivity. Qed.
  Lemma total_rqb : iset_total (iset_reqbits s h) v = iset_reqbits (iset_total s v) h. Proof. reflexivity. Qed.
  Lemma mode_rqb : iset_mode (iset_reqbits s h) v = iset_reqbits (iset_mode s v) h. Proof. reflexivity. Qed.
  Lemma hold_rqb : iset_hold (iset_reqbits s h) v = iset_reqbits (iset_hold s v) h. Proof. reflexivity. Qed.
  Lemma bits_rqb : iset_bits (iset_reqbits s h) v = iset_reqbits (iset_bits s v) h. Proof. reflexivity. Qed.
  Lemma is_wsize_rqb : is_wsize (iset_reqbits s h) = is_wsize s. Proof. reflexivity. Qed.
  Lemma is_whave_rqb : is_whave (iset_reqbits s h) = is_whave s. Proof. reflexivity. Qed.
  Lemma is_wnext_rqb : is_wnext (iset_reqbits s h) = is_wnext s. Proof. reflexivity. Qed.
  Lemma is_wbits_rqb : is_wbits (iset_reqbits s h) = is_wbits s. Proof. reflexivity. Qed.
  Lemma is_window_blk_rqb : is_window_blk (iset_reqbits s h) = is_window_blk s. Proof. reflexivity. Qed.
  Lemma is_total_rqb : is_total (iset_reqbits s h) = is_total s. Proof. reflexivity. Qed.
  Lemma is_wrap_rqb : is_wrap (iset_reqbits s h) = is_wrap s. Proof. reflexivity. Qed.
  Lemma is_bits_rqb : is_bits (iset_reqbits s h) = is_bits s. Proof. reflexivity. Qed.
  Lemma is_last_rqb : is_last (iset_reqbits s h) = is_last s. Proof. reflexivity. Qed.
  Lemma is_mode_rqb : is_mode (iset_reqbits s h) = is_mode s. Proof. reflexivity. Qed.
  Lemma ucb_rqb : UPDATE_CHECK_bytes (iset_reqbits s h) = UPDATE_CHECK_bytes s. Proof. reflexivity. Qed.
  Lemma leave_need_rqb : forall flush c r, leave_need flush (iset_reqbits s h) c r = leave_need flush s c r.
  Proof. reflexivity. Qed.
  Lemma uw_fresh_rqb : forall b g, uw_fresh (iset_reqbits s h) b g = iset_reqbits (uw_fresh s b g) h.
  Proof. reflexivity. Qed.
End ReqFields.
#[local] Hint Rewrite wsize_rqb whave_rqb wnext_rqb window_rqb total_rqb mode_rqb hold_rqb bits_rqb check_rqb
  is_wsize_rqb is_whave_rqb is_wnext_rqb is_window_rqb is_wbits_rqb is_window_blk_rqb is_total_rqb is_wrap_rqb
  is_check_rqb is_bits_rqb is_last_rqb is_mode_rqb ucb_rqb leave_need_rqb uw_fresh_rqb
  wsize_wsize wsize_whave wsize_wnext wsize_window whave_wsize whave_whave whave_wnext whave_window wnext_wsize
  wnext_whave wnext_wnext wnext_window window_wsize window_whave window_wnext window_window wbits_wsize wbits_whave
  wbits_wnext wbits_window : rqbdb.



Lemma zprq_uwg_if_rqb : forall (g : inflate_state -> inflate_state) (b : bool) x y,
  (if b then g x else g y) = g (if b then x else y).
Proof. intros g [|] x y; reflexivity. Qed.

Lemma zprq_uw_core_g_rqb : forall (g : inflate_state -> inflate_state),
  (forall s, is_wsize (g s) = is_wsize s) -> (forall s, is_whave (g s) = is_whave s) ->
  (forall s, is_wnext (g s) = is_wnext s) -> (forall s, is_window (g s) = is_window s) ->
  (forall s, is_wbits (g s) = is_wbits s) ->
  (forall s v, iset_wsize (g s) v = g (iset_wsize s v)) -> (forall s v, iset_whave (g s) v = g (iset_whave s v)) ->
  (forall s v, iset_wnext (g s) v = g (iset_wnext s v)) -> (forall s a, iset_window (g s) a = g (iset_window s a)) ->
  forall s src e cp, uw_core (g s) src e cp = g (uw_core s src e cp).
Proof.
  intros g Gsz Ghv Gnx Gwn Gwb Csz Chv Cnx Cwn s src e cp. unfold uw_core.
  rewrite Gsz, Gwb, Csz, Cnx, Chv, (zprq_uwg_if_rqb g).
  set (t := if is_wsize s =? 0 then _ else _). clearbody t. cbv zeta.
  

  rewrite ?Gsz, ?Gnx.
  destruct (is_wsize t <=? cp); cbv beta iota.
  - repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqb g)).
    reflexivity.
  - match goal with |- context [if negb (?c =? 0) then _ else _] => destruct (negb (c =? 0)) end; cbv beta iota.
    + repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqb g)).
      reflexivity.
    + repeat progress (rewrite ?Gsz, ?Ghv, ?Gnx, ?Gwn, ?Gwb, ?Csz, ?Chv, ?Cnx, ?Cwn, ?(zprq_uwg_if_rqb g)).
      reflexivity.
Qed.

Lemma uw_core_rqb : forall s h src e cp, uw_core (iset_reqbits s h) src e cp = iset_reqbits (uw_core s src e cp) h.
Proof.
  intros s h src e cp.
  exact (zprq_uw_core_g_rqb (fun s => iset_reqbits s h) (fun s => is_wsize_rqb s h) (fun s => is_whave_rqb s h)
           (fun s => is_wnext_rqb s h) (fun s => is_window_rqb s h) (fun s => is_wbits_rqb s h)
           (fun s v => wsize_rqb s h v) (fun s v => whave_rqb s h v) (fun s v => wnext_rqb s h v)
           (fun s a => window_rqb s h a) s src e cp).
Qed.
#[local] Hint Rewrite uw_core_rqb : rqbdb.

Lemma leave_tail_rqb : forall flush s h c r,
  leave_tail flush (iset_reqbits s h) c r = (iset_reqbits (fst (leave_tail flush s c r)) h, snd (leave_tail flush s c r)).
Proof.
  intros flush s h c r. unfold leave_tail. cbv zeta. autorewrite with rqbdb.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end;
    cbv beta iota delta [fst snd]; autorewrite with rqbdb; reflexivity.
Qed.

Lemma inf_leave_p_rqb : forall ans flush w h,
  inf_leave_p ans flush (wrb w h) = let '((s', z), a) := inf_leave_p ans flush w in ((iset_reqbits s' h, z), a).
Proof.
  intros ans flush [s c r] h. unfold inf_leave_p, wrb, RESTORE. cbn [w_s w_c w_r]. cbv zeta. autorewrite with rqbdb.
  destruct (leave_need flush _ _ _); [| rewrite leave_tail_rqb; destruct (leave_tail _ _ _ _); reflexivity].
  destruct (is_window_blk _); [rewrite leave_tail_rqb; destruct (leave_tail _ _ _ _); reflexivity|].
  destruct ans as [[b g]|]; autorewrite with rqbdb; [rewrite leave_tail_rqb; destruct (leave_tail _ _ _ _)|]; reflexivity.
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

Lemma sent_rqb : forall s h, sent (iset_reqbits s h) = iset_reqbits (sent s) h.
Proof. intros s h. unfold sent. rewrite is_mode_rqb. destruct (is_mode s =? TYPE); reflexivity. Qed.
Lemma wentry_rqb : forall s h c, wentry (iset_reqbits s h) c = wrb (wentry s c) h.
Proof. reflexivity. Qed.

Theorem inflate_p_rqb : forall iv ans s zc flush h,
  inflate_p iv ans (iset_reqbits s h) zc flush = let '((s', z), a) := inflate_p iv ans s zc flush in ((iset_reqbits s' h, z), a).
Proof.
  intros iv ans s zc flush h. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. change (inflateStateCheck (iset_reqbits s h)) with (inflateStateCheck s). rewrite Hc. reflexivity.
  - rewrite (inflate_p_entry iv ans (iset_reqbits s h) zc flush) by exact Hc. rewrite (inflate_p_entry iv ans s zc flush Hc).
    rewrite sent_rqb, wentry_rqb, inf_loop_rqb.
    destruct (inf_loop iv flush (wentry (sent s) (icall_of_zcall zc))) as [[|rc] w]; cbn [fst snd];
      [rewrite inf_leave_p_rqb; reflexivity| reflexivity].
Qed.

 
Lemma inf_loop_entry_rqb : forall iv flush s h c,
  inf_loop iv flush (wentry (sent (iset_reqbits s h)) c)
  = (fst (inf_loop iv flush (wentry (sent s) c)), wrb (snd (inf_loop iv flush (wentry (sent s) c))) h).
Proof. intros iv flush s h c. rewrite sent_rqb, wentry_rqb. apply inf_loop_rqb. Qed.

 
Lemma iset_reqbits_eta : forall s, iset_reqbits s (is_reqbits s) = s.
Proof. intros []. reflexivity. Qed.

Lemma inflate_p_keep_rqb : forall iv ans s zc fl, is_reqbits (fst (fst (inflate_p iv ans s zc fl))) = is_reqbits s.
Proof.
  intros iv ans s zc fl. pose proof (inflate_p_rqb iv ans s zc fl (is_reqbits s)) as E.
  rewrite iset_reqbits_eta in E. destruct (inflate_p iv ans s zc fl) as [[s' z] a]. cbn [fst].
  apply (f_equal (fun p => is_reqbits (fst (fst p)))) in E. cbn [fst] in E. rewrite E. reflexivity.
Qed.

Lemma inf_loop_keep_rqb : forall iv flush w, is_reqbits (w_s (snd (inf_loop iv flush w))) = is_reqbits (w_s w).
Proof.
  intros iv flush [s c r]. pose proof (inf_loop_rqb iv flush (mkW s c r) (is_reqbits s)) as E.
  unfold wrb in E. cbn [w_s w_c w_r] in E. rewrite iset_reqbits_eta in E.
  destruct (inf_loop iv flush (mkW s c r)) as [stop [s' c' r']]. cbn [fst snd w_s w_c w_r] in E |- *.
  apply (f_equal (fun p => is_reqbits (w_s (snd p)))) in E. cbn [snd w_s] in E. rewrite E. reflexivity.
Qed.
