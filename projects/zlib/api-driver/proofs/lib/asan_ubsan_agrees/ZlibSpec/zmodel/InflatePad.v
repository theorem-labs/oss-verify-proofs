(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9p model part,           ): PADc, the decoder commutes with the input padding of InflateInvC.wpad (4 zero
   bytes in front of the input, next_in and next shifted by 4). A relational simulation over the AM monad: the padded run
   [m1 (wpad w)] against the plain run [m2 w], values related by RA (equal, or the padded registers / work record). *)
From Stdlib Require Import ZArith List Bool Lia.
From Stdlib Require Import FSets.FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInvC.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(** *** the padding on each part of the work record                 *)
(* ------------------------------------------------------------------ *)
Definition padc (c : icall) : icall := icset_next_in (icset_input c (arr_pad4 (ic_input c))) (ic_next_in c + 4).
Definition padr (r : iregs) : iregs := irset_in (irset_next r (ir_next r + 4)) (ir_in r + 4).
Lemma wpad_eq : forall w, wpad w = mkW (w_s w) (padc (w_c w)) (padr (w_r w)).
Proof. reflexivity. Qed.

(** the padded input reads the plain one 4 places earlier (0 below) *)
Lemma arr_get_pad4 : forall a i, arr_get (arr_pad4 a) i = arr_get a (i - 4).
Proof.
  intros a i. unfold arr_pad4, arr_init, arr_get at 1. destruct (_ && _); [rewrite PositiveMap.gempty|]; reflexivity.
Qed.
Lemma arr_get_pad4' : forall a i, arr_get (arr_pad4 a) (i + 4) = arr_get a i.
Proof. intros a i. rewrite arr_get_pad4. f_equal. lia. Qed.
Lemma arr_slice_nat_pad4 : forall a ofs n, arr_slice_nat (arr_pad4 a) (ofs + 4) n = arr_slice_nat a ofs n.
Proof.
  intros a ofs n. revert ofs. induction n as [|n IH]; intros ofs; cbn [arr_slice_nat]; [reflexivity|].
  rewrite arr_get_pad4'. f_equal. replace (ofs + 4 + 1) with (ofs + 1 + 4) by lia. apply IH.
Qed.
Lemma arr_slice_pad4 : forall a ofs n, arr_slice (arr_pad4 a) (ofs + 4) n = arr_slice a ofs n.
Proof. intros a ofs n. unfold arr_slice. apply arr_slice_nat_pad4. Qed.

(* ------------------------------------------------------------------ *)
(** *** the relational simulation                                    *)
(* ------------------------------------------------------------------ *)
(* [14]                           (route P,           s3): zlib 1.4's DICT arm adds in - avail_in to total_in before
   returning Z_NEED_DICT (inflate.c l.709-712). padr shifts ir_in by 4, so on that one return the padded record's
   total_in differs from the plain one's; every other outcome stays exact. [tin_set] puts a given total_in in. *)
Definition tin_set (w : iw) (t : Z) : iw := wset_c w (icset_total_in (w_c w) t).

Definition ares_R {A} (RA : A -> A -> Prop) (a1 a2 : ares A) : Prop :=
  match a1, a2 with
  | ARun x1 w1, ARun x2 w2 => RA x1 x2 /\ w1 = wpad w2
  | ALeave w1, ALeave w2 => w1 = wpad w2
  | ARet rc1 w1, ARet rc2 w2 =>
      rc1 = rc2 /\ (w1 = wpad w2 \/ (rc2 = Z_NEED_DICT /\ w1 = wpad (tin_set w2 (ic_total_in (w_c w1)))))
  | _, _ => False
  end.
Definition sim2 {A} (RA : A -> A -> Prop) (m1 m2 : AM A) : Prop := forall w, ares_R RA (m1 (wpad w)) (m2 w).

Lemma sim_bind : forall {A B} (RA : A -> A -> Prop) (RB : B -> B -> Prop) (m1 m2 : AM A) (f1 f2 : A -> AM B),
  sim2 RA m1 m2 -> (forall a1 a2, RA a1 a2 -> sim2 RB (f1 a1) (f2 a2)) -> sim2 RB (abind m1 f1) (abind m2 f2).
Proof.
  intros A B RA RB m1 m2 f1 f2 H Hf w. unfold abind. specialize (H w).
  destruct (m1 (wpad w)) as [x1 w1|w1|rc1 w1]; destruct (m2 w) as [x2 w2|w2|rc2 w2]; cbn in H; try contradiction.
  - destruct H as [Hx ->]. exact (Hf _ _ Hx w2).
  - subst w1. exact eq_refl.
  - destruct H as [-> H]. split; [reflexivity | exact H].   (* [14] *)
Qed.
Lemma sim_ret : forall {A} (RA : A -> A -> Prop) a1 a2, RA a1 a2 -> sim2 RA (aret a1) (aret a2).
Proof. intros A RA a1 a2 H w. split; [exact H| reflexivity]. Qed.
Lemma sim_leave : forall {A} (RA : A -> A -> Prop), sim2 RA aleave aleave.
Proof. intros A RA w. reflexivity. Qed.
Lemma sim_return : forall {A} (RA : A -> A -> Prop) rc, sim2 RA (areturn rc) (areturn rc).
Proof. intros A RA rc w. split; [reflexivity | left; reflexivity]. Qed.   (* [14] *)
Lemma sim_gs : forall {A} (f : inflate_state -> A), sim2 eq (gs f) (gs f).
Proof. intros A f w. split; reflexivity. Qed.
Lemma sim_gr_id : sim2 (fun r1 r2 => r1 = padr r2) (gr (fun r => r)) (gr (fun r => r)).
Proof. intros w. split; reflexivity. Qed.
Lemma sim_gr : forall {A} (f : iregs -> A), (forall r, f (padr r) = f r) -> sim2 eq (gr f) (gr f).
Proof. intros A f H w. split; [exact (H (w_r w))| reflexivity]. Qed.
Lemma sim_gc : forall {A} (f : icall -> A), (forall c, f (padc c) = f c) -> sim2 eq (gc f) (gc f).
Proof. intros A f H w. split; [exact (H (w_c w))| reflexivity]. Qed.
Lemma sim_aget : sim2 (fun w1 w2 => w1 = wpad w2) aget aget.
Proof. intros w. split; reflexivity. Qed.
(** a read that does not see the input view *)
Lemma sim_peek : forall {A} (f : iw -> A), (forall w, f (wpad w) = f w) -> sim2 eq (fun w => ARun (f w) w) (fun w => ARun (f w) w).
Proof. intros A f H w. split; [exact (H w)| reflexivity]. Qed.
Lemma sim_us : forall f, sim2 eq (us f) (us f).
Proof. intros f w. split; reflexivity. Qed.
Lemma sim_ur : forall f1 f2, (forall r, f1 (padr r) = padr (f2 r)) -> sim2 eq (ur f1) (ur f2).
Proof. intros f1 f2 H w. split; [reflexivity|]. unfold ur. rewrite !wpad_eq. unfold wset_r. cbn [w_s w_c w_r]. rewrite H. reflexivity. Qed.
Lemma sim_uc : forall f1 f2, (forall c, f1 (padc c) = padc (f2 c)) -> sim2 eq (uc f1) (uc f2).
Proof. intros f1 f2 H w. split; [reflexivity|]. unfold uc. rewrite !wpad_eq. unfold wset_c. cbn [w_s w_c w_r]. rewrite H. reflexivity. Qed.
Lemma sim_weaken : forall {A} (RA RA' : A -> A -> Prop) m1 m2, sim2 RA m1 m2 -> (forall a1 a2, RA a1 a2 -> RA' a1 a2) -> sim2 RA' m1 m2.
Proof.
  intros A RA RA' m1 m2 H HR w. specialize (H w).
  destruct (m1 (wpad w)); destruct (m2 w); cbn in H |- *; try contradiction; try exact H.
  destruct H as [Hx Hw]. exact (conj (HR _ _ Hx) Hw).
Qed.

(* ------------------------------------------------------------------ *)
(** *** the bit primitives                                           *)
(* ------------------------------------------------------------------ *)
Lemma sim_PULLBYTE : sim2 eq PULLBYTE PULLBYTE.
Proof.
  intros [s c [nx hv pt lf hd bt i o rt]]. rewrite wpad_eq. unfold PULLBYTE, padr. cbn [w_s w_c w_r ir_have ir_next ir_in irset_next irset_in].
  destruct (hv =? 0); cbn [ares_R]; [reflexivity|]. split; [reflexivity|].
  rewrite wpad_eq. unfold wset_r, padr, padc. cbn [w_s w_c w_r ir_next ir_in irset_next irset_in ic_input icset_next_in icset_input].
  rewrite arr_get_pad4'. unfold irset_next, irset_in. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  do 2 f_equal. lia.
Qed.
Lemma sim_NEEDBITS_k : forall k n, sim2 eq (NEEDBITS_k k n) (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply sim_ret; reflexivity|].
  eapply sim_bind; [apply sim_gr; intros r; reflexivity|]. intros b1 b2 <-.
  destruct (b1 <? n); [eapply sim_bind; [exact sim_PULLBYTE| intros _ _ _; apply IH]| apply sim_ret; reflexivity].
Qed.
Lemma sim_NEEDBITS : forall n, sim2 eq (NEEDBITS n) (NEEDBITS n).
Proof. intros n. apply sim_NEEDBITS_k. Qed.
Lemma sim_BITS : forall n, sim2 eq (BITS n) (BITS n).
Proof. intros n. apply sim_gr. intros r. reflexivity. Qed.
Lemma sim_HOLD : sim2 eq HOLD HOLD.
Proof. apply sim_gr. intros r. reflexivity. Qed.
Lemma sim_DROPBITS : forall n, sim2 eq (DROPBITS n) (DROPBITS n).
Proof. intros n. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_INITBITS : sim2 eq INITBITS INITBITS.
Proof. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_BYTEBITS : sim2 eq BYTEBITS BYTEBITS.
Proof. apply sim_ur. intros [? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_set_mode : forall m, sim2 eq (set_mode m) (set_mode m).
Proof. intros m. apply sim_us. Qed.
Lemma sim_set_msg : forall m, sim2 eq (set_msg m) (set_msg m).
Proof. intros m. apply sim_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.
Lemma sim_go_bad : forall m, sim2 eq (go_bad m) (go_bad m).
Proof. intros m. eapply sim_bind; [apply sim_set_msg| intros _ _ _; apply sim_set_mode]. Qed.

(* ------------------------------------------------------------------ *)
(** *** loops over the input, and the arms' input reads              *)
(* ------------------------------------------------------------------ *)
Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall x, f x = g x) -> iterK_nat n f a = iterK_nat n g a.
Proof. intros A B n f g. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|]. rewrite H. destruct (g a); [apply IH; exact H| reflexivity]. Qed.
Lemma loopZ_ext : forall {A} n (f g : A -> bool * A) a, (forall x, f x = g x) -> loopZ n f a = loopZ n g a.
Proof.
  intros A n f g a H. unfold loopZ. rewrite !iterZ_nat. erewrite iterK_nat_ext; [reflexivity|].
  intros x. cbv beta. rewrite H. reflexivity.
Qed.
Lemma arr_blit_nat_pad4 : forall (dst : arr) dofs (src : arr) sofs n,
  arr_blit_nat dst dofs (arr_pad4 src) (sofs + 4) n = arr_blit_nat dst dofs src sofs n.
Proof.
  intros dst dofs src sofs n. revert dst dofs sofs. induction n as [|n IH]; intros dst dofs sofs; cbn [arr_blit_nat]; [reflexivity|].
  rewrite arr_get_pad4'. replace (sofs + 4 + 1) with (sofs + 1 + 4) by lia. apply IH.
Qed.
Lemma arr_blit_pad4 : forall (dst : arr) dofs (src : arr) sofs n, arr_blit dst dofs (arr_pad4 src) (sofs + 4) n = arr_blit dst dofs src sofs n.
Proof. intros. unfold arr_blit. apply arr_blit_nat_pad4. Qed.

Lemma crc_input_sim : forall copy, sim2 eq (crc_input copy) (crc_input copy).
Proof.
  intros copy [s c r]. rewrite wpad_eq. unfold crc_input, padr, padc. cbn [w_s w_c w_r ir_next ir_in irset_next irset_in ic_input icset_next_in icset_input ares_R].
  rewrite arr_slice_pad4. split; [reflexivity|]. rewrite wpad_eq. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(** *** inflate_fast under the padding: the input and its positions shift by 4 *)
(* ------------------------------------------------------------------ *)
Definition fpadx (x : ffx) : ffx :=
  mkFX (arr_pad4 (x_input x)) (x_last x + 4) (x_beg x) (x_end x) (x_wsize x) (x_whave x) (x_wnext x) (x_window x)
       (x_lmask x) (x_dmask x) (x_sane x).
Definition fpadf (f : ffs) : ffs := fset_in f (f_in f + 4).
Definition fspad (st : fstep) : fstep :=
  match st with FCont f => FCont (fpadf f) | FBreak f m g => FBreak (fpadf f) m g end.

(** generic iteration under a map of the state and of the result *)
Lemma iterK_nat_comm : forall {A B} (g : A -> A) (h : B -> B) (s1 s2 : A -> A + B) n a,
  (forall a, s1 (g a) = match s2 a with inl a' => inl (g a') | inr b => inr (h b) end) ->
  iterK_nat n s1 (g a) = match iterK_nat n s2 a with inl a' => inl (g a') | inr b => inr (h b) end.
Proof.
  intros A B g h s1 s2 n. induction n as [|n IH]; intros a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (s2 a) as [a'|b]; [apply IH; exact H| reflexivity].
Qed.
Lemma iterZ_comm : forall {A B} (g : A -> A) (h : B -> B) (s1 s2 : A -> A + B) (d1 d2 : A -> B) n a,
  (forall a, s1 (g a) = match s2 a with inl a' => inl (g a') | inr b => inr (h b) end) -> (forall a, d1 (g a) = h (d2 a)) ->
  iterZ n s1 d1 (g a) = h (iterZ n s2 d2 a).
Proof.
  intros A B g h s1 s2 d1 d2 n a H D. rewrite !iterZ_nat. rewrite (iterK_nat_comm g h s1 s2 _ a H).
  destruct (iterK_nat _ s2 a); [apply D| reflexivity].
Qed.
Lemma loopZ_comm : forall {A} (g : A -> A) (s1 s2 : A -> bool * A) n a,
  (forall a, s1 (g a) = (fst (s2 a), g (snd (s2 a)))) -> loopZ n s1 (g a) = g (loopZ n s2 a).
Proof.
  intros A g s1 s2 n a H. unfold loopZ. apply (iterZ_comm g g); [| reflexivity].
  intros a0. cbv beta. rewrite H. destruct (s2 a0) as [[|] a']; reflexivity.
Qed.

(** the record facts *)
Lemma f_in_pad : forall f, f_in (fpadf f) = f_in f + 4.   Proof. reflexivity. Qed.
Lemma f_out_pad : forall f, f_out (fpadf f) = f_out f.    Proof. reflexivity. Qed.
Lemma f_hold_pad : forall f, f_hold (fpadf f) = f_hold f.  Proof. reflexivity. Qed.
Lemma f_bits_pad : forall f, f_bits (fpadf f) = f_bits f.  Proof. reflexivity. Qed.
Lemma f_len_pad : forall f, f_len (fpadf f) = f_len f.    Proof. reflexivity. Qed.
Lemma f_dist_pad : forall f, f_dist (fpadf f) = f_dist f.  Proof. reflexivity. Qed.
Lemma f_op_pad : forall f, f_op (fpadf f) = f_op f.      Proof. reflexivity. Qed.
Lemma f_from_pad : forall f, f_from (fpadf f) = f_from f.  Proof. reflexivity. Qed.
Lemma f_ob_pad : forall f, f_ob (fpadf f) = f_ob f.      Proof. reflexivity. Qed.
Lemma fset_out_pad : forall f v, fset_out (fpadf f) v = fpadf (fset_out f v).     Proof. reflexivity. Qed.
Lemma fset_hold_pad : forall f v, fset_hold (fpadf f) v = fpadf (fset_hold f v).  Proof. reflexivity. Qed.
Lemma fset_bits_pad : forall f v, fset_bits (fpadf f) v = fpadf (fset_bits f v).  Proof. reflexivity. Qed.
Lemma fset_len_pad : forall f v, fset_len (fpadf f) v = fpadf (fset_len f v).     Proof. reflexivity. Qed.
Lemma fset_dist_pad : forall f v, fset_dist (fpadf f) v = fpadf (fset_dist f v).  Proof. reflexivity. Qed.
Lemma fset_op_pad : forall f v, fset_op (fpadf f) v = fpadf (fset_op f v).        Proof. reflexivity. Qed.
Lemma fset_from_pad : forall f v, fset_from (fpadf f) v = fpadf (fset_from f v).  Proof. reflexivity. Qed.
Lemma fset_ob_pad : forall f v, fset_ob (fpadf f) v = fpadf (fset_ob f v).        Proof. reflexivity. Qed.
Lemma fset_in_pad : forall f v, fset_in (fpadf f) (v + 4) = fpadf (fset_in f v).  Proof. reflexivity. Qed.
Lemma x_last_pad : forall x, x_last (fpadx x) = x_last x + 4.  Proof. reflexivity. Qed.
Lemma x_beg_pad : forall x, x_beg (fpadx x) = x_beg x.       Proof. reflexivity. Qed.
Lemma x_end_pad : forall x, x_end (fpadx x) = x_end x.       Proof. reflexivity. Qed.
Lemma x_wsize_pad : forall x, x_wsize (fpadx x) = x_wsize x.   Proof. reflexivity. Qed.
Lemma x_whave_pad : forall x, x_whave (fpadx x) = x_whave x.   Proof. reflexivity. Qed.
Lemma x_wnext_pad : forall x, x_wnext (fpadx x) = x_wnext x.   Proof. reflexivity. Qed.
Lemma x_lmask_pad : forall x, x_lmask (fpadx x) = x_lmask x.   Proof. reflexivity. Qed.
Lemma x_dmask_pad : forall x, x_dmask (fpadx x) = x_dmask x.   Proof. reflexivity. Qed.
Lemma x_sane_pad : forall x, x_sane (fpadx x) = x_sane x.     Proof. reflexivity. Qed.

(** the input read and the window / output copies *)
Lemma fpull_pad : forall x f, fpull (fpadx x) (fpadf f) = fpadf (fpull x f).
Proof.
  intros x [i o h b l d op fr ob]. unfold fpull, fpadf, fpadx, fset_in, fset_hold, fset_bits.
  cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob x_input].
  rewrite arr_get_pad4'. f_equal. lia.
Qed.
Lemma fpull2_if_pad : forall x f, fpull2_if (fpadx x) (fpadf f) = fpadf (fpull2_if x f).
Proof. intros x f. unfold fpull2_if. rewrite f_bits_pad. destruct (f_bits f <? 15); [rewrite !fpull_pad|]; reflexivity. Qed.
Lemma fdrop_pad : forall f op, fdrop (fpadf f) op = fpadf (fdrop f op).
Proof. reflexivity. Qed.
Lemma cp1_pad : forall x f, cp1 (fpadx x) (fpadf f) = fpadf (cp1 x f).
Proof. intros x [? ? ? ? ? ? ? fr ?]. destruct fr; reflexivity. Qed.
Lemma copy_op_pad : forall x f, copy_op (fpadx x) (fpadf f) = fpadf (copy_op x f).
Proof.
  intros x f. unfold copy_op. rewrite f_op_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite cp1_pad, fset_op_pad, !f_op_pad. cbn [fst snd]. reflexivity.
Qed.
Lemma copy_while3_pad : forall x f, copy_while3 (fpadx x) (fpadf f) = fpadf (copy_while3 x f).
Proof.
  intros x f. unfold copy_while3. rewrite f_len_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite f_len_pad. destruct (2 <? f_len a); [rewrite !cp1_pad, fset_len_pad, !f_len_pad|]; cbn [fst snd]; reflexivity.
Qed.
Lemma copy_do3_pad : forall x f, copy_do3 (fpadx x) (fpadf f) = fpadf (copy_do3 x f).
Proof.
  intros x f. unfold copy_do3. rewrite f_len_pad. apply (loopZ_comm fpadf). intros a. cbv beta zeta.
  rewrite !cp1_pad, fset_len_pad, !f_len_pad. cbn [fst snd]. reflexivity.
Qed.
Lemma copy_tail_pad : forall x f, copy_tail (fpadx x) (fpadf f) = fpadf (copy_tail x f).
Proof.
  intros x f. unfold copy_tail. cbv zeta. rewrite f_len_pad. destruct (negb (f_len f =? 0)); [| reflexivity].
  rewrite cp1_pad, f_len_pad. destruct (1 <? f_len (cp1 x f)); [rewrite cp1_pad|]; reflexivity.
Qed.

Create Rewrite HintDb fpad.
#[local] Hint Rewrite f_in_pad f_out_pad f_hold_pad f_bits_pad f_len_pad f_dist_pad f_op_pad f_from_pad f_ob_pad
  fset_out_pad fset_hold_pad fset_bits_pad fset_len_pad fset_dist_pad fset_op_pad fset_from_pad fset_ob_pad
  x_last_pad x_beg_pad x_end_pad x_wsize_pad x_whave_pad x_wnext_pad x_lmask_pad x_dmask_pad x_sane_pad
  fpull_pad fpull2_if_pad fdrop_pad cp1_pad copy_op_pad copy_while3_pad copy_do3_pad copy_tail_pad : fpad.

(** the step functions keep their [let]s: each [let] is crossed by one lemma, never inlined (inlining the [let]s of
    [dodist] multiplies its size by the reuse of each bound record) *)
Lemma let_st : forall {T} (t t' : T) (b1 b2 : T -> fstep), t = t' -> (forall y, b1 y = fspad (b2 y)) ->
  (let y := t in b1 y) = fspad (let y := t' in b2 y).
Proof. intros T t t' b1 b2 -> H. exact (H t'). Qed.
Lemma letf_st : forall (t t' : ffs) (b1 b2 : ffs -> fstep), t = fpadf t' -> (forall y, b1 (fpadf y) = fspad (b2 y)) ->
  (let y := t in b1 y) = fspad (let y := t' in b2 y).
Proof. intros t t' b1 b2 -> H. exact (H t'). Qed.
Lemma if_st : forall (b b' : bool) (l1 l2 r1 r2 : fstep), b = b' -> l1 = fspad r1 -> l2 = fspad r2 ->
  (if b then l1 else l2) = fspad (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.
Lemma let_pf : forall {T} (t t' : T) (b1 b2 : T -> ffs), t = t' -> (forall y, b1 y = fpadf (b2 y)) ->
  (let y := t in b1 y) = fpadf (let y := t' in b2 y).
Proof. intros T t t' b1 b2 -> H. exact (H t'). Qed.
Lemma letf_pf : forall (t t' : ffs) (b1 b2 : ffs -> ffs), t = fpadf t' -> (forall y, b1 (fpadf y) = fpadf (b2 y)) ->
  (let y := t in b1 y) = fpadf (let y := t' in b2 y).
Proof. intros t t' b1 b2 -> H. exact (H t'). Qed.
Lemma if_pf : forall (b b' : bool) (l1 l2 r1 r2 : ffs), b = b' -> l1 = fpadf r1 -> l2 = fpadf r2 ->
  (if b then l1 else l2) = fpadf (if b' then r1 else r2).
Proof. intros b b' l1 l2 r1 r2 -> H1 H2. destruct b'; assumption. Qed.

Ltac padleaf := autorewrite with fpad; try reflexivity.
Ltac padsim :=
  lazymatch goal with
  | |- (let y := ?t in @?B1 y) = fspad (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letf_st t t' B1 B2 _ _); [padsim| let y := fresh "y" in intros y; cbv beta; padsim]
      | _ => refine (let_st t t' B1 B2 _ _); [padleaf| let y := fresh "y" in intros y; cbv beta; padsim]
      end
  | |- (let y := ?t in @?B1 y) = fpadf (let y' := ?t' in @?B2 y') =>
      lazymatch type of t with
      | ffs => refine (letf_pf t t' B1 B2 _ _); [padsim| let y := fresh "y" in intros y; cbv beta; padsim]
      | _ => refine (let_pf t t' B1 B2 _ _); [padleaf| let y := fresh "y" in intros y; cbv beta; padsim]
      end
  | |- (if ?b then _ else _) = fspad (if ?b' then _ else _) => refine (if_st b b' _ _ _ _ _ _ _); [padleaf| padsim| padsim]
  | |- (if ?b then _ else _) = fpadf (if ?b' then _ else _) => refine (if_pf b b' _ _ _ _ _ _ _); [padleaf| padsim| padsim]
  | |- _ => padleaf
  end.

Lemma dodist_pad : forall k x s here f, dodist k (fpadx x) s here (fpadf f) = fspad (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn beta iota delta [dodist]; [reflexivity|].
  padsim. all: rewrite IH; reflexivity.
Qed.
#[local] Hint Rewrite dodist_pad : fpad.
Lemma dolen_pad : forall k x s here f, dolen k (fpadx x) s here (fpadf f) = fspad (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; cbn beta iota delta [dolen]; [reflexivity|].
  padsim. all: rewrite IH; reflexivity.
Qed.
#[local] Hint Rewrite dolen_pad : fpad.
Lemma fast_trip_pad : forall x s f, fast_trip (fpadx x) s (fpadf f) = fspad (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. cbv zeta. autorewrite with fpad. reflexivity. Qed.

(** the main loop of [inflate_fast], named *)
Definition fstepF (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition fx_of (w : iw) : ffx :=
  let s := w_s w in let c := w_c w in let r := w_r w in
  let in_ := ic_next_in c in
  let last := in_ + wrap32 (ic_avail_in c - 5) in
  let out := ic_next_out c in
  let beg := out - wrap32 (ir_out r - ic_avail_out c) in
  let end_ := out + wrap32 (ic_avail_out c - 257) in
  mkFX (ic_input c) last beg end_ (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition f0_of (w : iw) : ffs :=
  mkF (ic_next_in (w_c w)) (ic_next_out (w_c w)) (is_hold (w_s w)) (is_bits (w_s w)) 0 0 0 (FOut 0) (ic_outbuf (w_c w)).
Definition fast_fin (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (p : ffs * option (Z * option Z)) : iw :=
  let '(f, mm) := p in
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  let f := fset_hold f (Z.land (f_hold f) (zmask (f_bits f))) in
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.
Lemma inflate_fast_eq : forall w, inflate_fast w =
  fast_fin (w_s w) (w_c w) (w_r w) (fx_of w)
    (iterZ (8 * ic_avail_in (w_c w) + ic_avail_out (w_c w) + 80) (fstepF (fx_of w) (w_s w)) (fun f => (f, None)) (f0_of w)).
Proof. reflexivity. Qed.

Definition fhpad (p : ffs * option (Z * option Z)) : ffs * option (Z * option Z) := (fpadf (fst p), snd p).
Lemma ltb_add4 : forall a b, (a + 4 <? b + 4) = (a <? b).
Proof. intros a b. destruct (Z.ltb_spec (a + 4) (b + 4)), (Z.ltb_spec a b); try reflexivity; lia. Qed.
Lemma fstepF_pad : forall x s f, fstepF (fpadx x) s (fpadf f) =
  match fstepF x s f with inl f' => inl (fpadf f') | inr p => inr (fhpad p) end.
Proof.
  intros x s f. unfold fstepF. rewrite fast_trip_pad. destruct (fast_trip x s f) as [f'|f' mode msg]; cbn [fspad]; [| reflexivity].
  rewrite f_in_pad, f_out_pad, x_last_pad, x_end_pad, ltb_add4. destruct (_ && _); reflexivity.
Qed.
Lemma fx_of_pad : forall w, fx_of (wpad w) = fpadx (fx_of w).
Proof.
  intros [s c r]. rewrite wpad_eq. unfold fx_of, fpadx, padc, padr.
  cbn [w_s w_c w_r icset_next_in icset_input irset_in irset_next ic_input ic_next_in ic_avail_in ic_next_out ic_avail_out
       ir_out x_input x_last x_beg x_end x_wsize x_whave x_wnext x_window x_lmask x_dmask x_sane].
  f_equal. lia.
Qed.
Lemma f0_of_pad : forall w, f0_of (wpad w) = fpadf (f0_of w).
Proof. reflexivity. Qed.
Lemma avail_pad : forall a b, (if a + 4 <? b + 4 then 5 + (b + 4 - (a + 4)) else 5 - (a + 4 - (b + 4))) =
  (if a <? b then 5 + (b - a) else 5 - (a - b)).
Proof. intros a b. rewrite ltb_add4. destruct (a <? b); lia. Qed.
Lemma fset_in_pad_sub : forall f v, fset_in (fpadf f) (f_in f + 4 - v) = fpadf (fset_in f (f_in f - v)).
Proof. intros f v. replace (f_in f + 4 - v) with (f_in f - v + 4) by lia. apply fset_in_pad. Qed.
Lemma fast_fin_pad : forall s c r x p, fast_fin s (padc c) (padr r) (fpadx x) (fhpad p) = wpad (fast_fin s c r x p).
Proof.
  intros s c r x [f mm]. unfold fast_fin, fhpad. cbn [fst snd]. cbv zeta.
  rewrite !f_bits_pad, !f_in_pad, fset_in_pad_sub.
  (*     speed (         ): the nine rules this goal needs, not the 35-rule autorewrite over the zeta-expanded goal (3.3 s) *)
  repeat progress (rewrite ?fset_bits_pad, ?fset_hold_pad, ?f_bits_pad, ?f_hold_pad, ?f_ob_pad, ?f_in_pad, ?f_out_pad,
                           ?x_last_pad, ?x_end_pad).
  rewrite avail_pad.
  destruct mm as [[mode [msg|]]|]; reflexivity.
Qed.
Lemma iterF_pad : forall n x s f, iterZ n (fstepF (fpadx x) s) (fun f => (f, None)) (fpadf f) =
  fhpad (iterZ n (fstepF x s) (fun f => (f, None)) f).
Proof. intros n x s f. apply (iterZ_comm fpadf fhpad); [apply fstepF_pad| intros a; reflexivity]. Qed.

(** PADc for [inflate_fast] *)
Lemma inflate_fast_pad : forall w, inflate_fast (wpad w) = wpad (inflate_fast w).
Proof.
  intros w. rewrite !inflate_fast_eq. rewrite fx_of_pad, f0_of_pad.
  change (w_s (wpad w)) with (w_s w). change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)).
  change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  rewrite iterF_pad. change (w_c (wpad w)) with (padc (w_c w)). change (w_r (wpad w)) with (padr (w_r w)).
  apply fast_fin_pad.
Qed.

Section ArmsPad.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma scan_zero_pad4 : forall a next have, scan_zero (arr_pad4 a) (next + 4) have = scan_zero a next have.
  Proof.
    intros a next have. unfold scan_zero. apply loopZ_ext. intros [copy len]. cbv beta iota.
    replace (next + 4 + copy) with (next + copy + 4) by lia. rewrite arr_get_pad4'. reflexivity.
  Qed.

  (** one step of the simulation tactic *)
  Ltac rnorm := cbn [padr irset_next irset_in ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                     wpad w_s w_c w_r padc icset_next_in icset_input ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out
                     ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg] in *.
  Ltac rec_eq := intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9];
    first [ reflexivity
          | cbv [padr irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret];
            cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret]; f_equal; lia ].
  Ltac ic_eq := intros [cq1 cq2 cq3 cq4 cq5 cq6 cq7 cq8 cq9 cq10 cq11];
    first [ reflexivity
          | cbv [padc icset_next_in icset_input icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
                 icset_adler icset_data_type icset_msg];
            cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
            try rewrite arr_blit_pad4; f_equal; lia ].
  Ltac sim_leaf :=
    first [ exact sim_PULLBYTE | apply sim_NEEDBITS | exact sim_HOLD | apply sim_BITS | apply sim_DROPBITS | exact sim_INITBITS
          | exact sim_BYTEBITS | apply sim_set_mode | apply sim_set_msg | apply sim_go_bad | apply crc_input_sim
          | apply sim_gs | apply sim_us | apply sim_leave | apply sim_return
          | apply sim_ret; reflexivity
          | apply sim_gr; intros [? ? ? ? ? ? ? ? ?]; reflexivity
          | apply sim_ur; rec_eq
          | apply sim_uc; ic_eq ].
  Ltac sim_t :=
    repeat first
      [ progress rnorm
      | eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply sim_bind; [solve [sim_leaf]| let H := fresh in intros ? ? H; subst]
      | eapply sim_bind; [solve [sim_t]| let H := fresh in intros ? ? H; subst]
      | solve [sim_leaf]
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end ].

  Lemma sim_RESTORE : sim2 eq (amodify RESTORE) (amodify RESTORE).
  Proof. intros [s [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]]. split; reflexivity. Qed.
  Lemma sim_aux : forall f, sim2 eq (aux iv f) (aux iv f).
  Proof. intros f. unfold aux. destruct (iv_aux iv); [apply sim_us| apply sim_ret; reflexivity]. Qed.
  Lemma sim_set_adler_check : forall v, sim2 eq (set_adler_check v) (set_adler_check v).
  Proof. intros v. eapply sim_bind; [apply sim_us| intros _ _ _]. apply sim_uc. intros [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.

  Ltac hypsim := match goal with H : sim2 eq ?a _ |- sim2 eq ?b _ => constr_eq a b; exact H end.
  Ltac sim_leaf2 := first [ hypsim | apply sim_RESTORE | apply sim_aux | apply sim_set_adler_check | sim_leaf
                          | apply sim_peek; intros [? [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]]; reflexivity ].
  Ltac sim_t2 :=
    repeat first
      [ solve [hypsim]
      | progress rnorm
      | eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
      | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
      | eapply (sim_bind eq); [solve [sim_leaf2]| let H := fresh in intros ? ? H; subst]
      | eapply (sim_bind eq); [solve [sim_t2]| let H := fresh in intros ? ? H; subst]
      | solve [sim_leaf2]
      | progress rewrite ?scan_zero_pad4
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | match goal with |- context [scan_zero ?a ?b ?c] => destruct (scan_zero a b c) end ].

  Lemma sim_arm_DONE : sim2 eq arm_DONE arm_DONE.
  Proof. unfold arm_DONE. sim_t2. Qed.
  Lemma sim_arm_HCRC : sim2 eq arm_HCRC arm_HCRC.
  Proof. unfold arm_HCRC. sim_t2. Qed.
  Lemma sim_arm_COMMENT : sim2 eq arm_COMMENT arm_COMMENT.
  Proof. pose proof sim_arm_HCRC. unfold arm_COMMENT, name_like. sim_t2. Qed.
  Lemma sim_arm_NAME : sim2 eq arm_NAME arm_NAME.
  Proof. pose proof sim_arm_COMMENT. unfold arm_NAME, name_like. sim_t2. Qed.
  Lemma sim_arm_EXTRA : sim2 eq arm_EXTRA arm_EXTRA.
  Proof. pose proof sim_arm_NAME. unfold arm_EXTRA. sim_t2. Qed.
  Lemma sim_arm_EXLEN : sim2 eq arm_EXLEN arm_EXLEN.
  Proof. pose proof sim_arm_EXTRA. unfold arm_EXLEN. sim_t2. Qed.
  Lemma sim_arm_OS : sim2 eq arm_OS arm_OS.
  Proof. pose proof sim_arm_EXLEN. unfold arm_OS. sim_t2. Qed.
  Lemma sim_arm_TIME : sim2 eq arm_TIME arm_TIME.
  Proof. pose proof sim_arm_OS. unfold arm_TIME. sim_t2. Qed.
  Lemma sim_arm_FLAGS : sim2 eq arm_FLAGS arm_FLAGS.
  Proof. pose proof sim_arm_TIME. unfold arm_FLAGS. sim_t2. Qed.
  Lemma sim_arm_BAD : sim2 eq arm_BAD arm_BAD.
  Proof. unfold arm_BAD. sim_t2. Qed.
  Lemma sim_arm_MEM : sim2 eq arm_MEM arm_MEM.
  Proof. unfold arm_MEM. sim_t2. Qed.
  Lemma sim_arm_SYNC : sim2 eq arm_SYNC arm_SYNC.
  Proof. unfold arm_SYNC. sim_t2. Qed.
  Lemma sim_arm_LENGTH : sim2 eq arm_LENGTH arm_LENGTH.
  Proof. pose proof sim_arm_DONE. unfold arm_LENGTH. sim_t2. Qed.
  Lemma sim_arm_CHECK : sim2 eq arm_CHECK arm_CHECK.
  Proof. pose proof sim_arm_LENGTH. unfold arm_CHECK. sim_t2. Qed.
  (*     speed (         ,        k85-k93): sim_t2 over arm_COPY met its three writes with the copy length's nested [if]
     inlined, and the Qed took 4.2 s; the register write alone, proved by cbv over the setters, kept 2-3.5 s of kernel time
     even with the length a variable. Now: the writes once, the length a variable (copy_tailP), the register write by its
     explicit record (change) and one rewrite: each Qed ~0 s. Statements of the old names unchanged. *)
  Definition copy_tailP (put next copy : Z) : AM unit :=
    (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) next copy)) ;;
     ur (fun r => irset_put (irset_left (irset_next (irset_have r
             (wrap32 (ir_have r - copy))) (ir_next r + copy)) (wrap32 (ir_left r - copy))) (ir_put r + copy)) ;;
     us (fun s => iset_length s (wrap32 (is_length s - copy))))%am.
  Definition copy_regsP (copy : Z) (r : iregs) : iregs := irset_put (irset_left (irset_next (irset_have r
                 (wrap32 (ir_have r - copy))) (ir_next r + copy)) (wrap32 (ir_left r - copy))) (ir_put r + copy).
  Lemma sim_copy_uc : forall put next copy,
    sim2 eq (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) (next + 4) copy)))
            (uc (fun c => icset_outbuf c (arr_blit (ic_outbuf c) put (ic_input c) next copy))).
  Proof. intros put next copy. apply sim_uc. ic_eq. Qed.
  Lemma sim_copy_ur : forall copy, sim2 eq (ur (copy_regsP copy)) (ur (copy_regsP copy)).
  Proof.
    intros copy. apply sim_ur. intros r.
    assert (A4 : forall n c : Z, n + 4 + c = n + c + 4) by (intros; lia).
    change (copy_regsP copy (padr r)) with
      (mkIR (ir_next r + 4 + copy) (wrap32 (ir_have r - copy)) (ir_put r + copy) (wrap32 (ir_left r - copy))
            (ir_hold r) (ir_bits r) (ir_in r + 4) (ir_out r) (ir_ret r)).
    change (padr (copy_regsP copy r)) with
      (mkIR (ir_next r + copy + 4) (wrap32 (ir_have r - copy)) (ir_put r + copy) (wrap32 (ir_left r - copy))
            (ir_hold r) (ir_bits r) (ir_in r + 4) (ir_out r) (ir_ret r)).
    rewrite A4. reflexivity.
  Qed.
  Lemma sim_copy_tail : forall put next copy, sim2 eq (copy_tailP put (next + 4) copy) (copy_tailP put next copy).
  Proof.
    intros put next copy. unfold copy_tailP.
    eapply (sim_bind eq); [apply sim_copy_uc| intros ? ? <-]. cbv beta.
    eapply (sim_bind eq); [exact (sim_copy_ur copy)| intros ? ? <-]. cbv beta.
    apply sim_us.
  Qed.
  Lemma sim_arm_COPY : sim2 eq arm_COPY arm_COPY.
  Proof.
    unfold arm_COPY.
    eapply (sim_bind eq); [apply sim_gs| intros s1 s2 <-]. rnorm.
    match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end; [| apply sim_set_mode].
    eapply sim_bind; [exact sim_gr_id| intros r1 r2 Hr; cbv beta in Hr; subst r1]. rnorm.
    match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end; [apply sim_leave|].
    refine (sim_copy_tail _ _ _).
  Qed.
  Lemma sim_arm_COPY_ : sim2 eq arm_COPY_ arm_COPY_.
  Proof. pose proof sim_arm_COPY. unfold arm_COPY_. sim_t2. Qed.
  Lemma sim_arm_STORED : sim2 eq (arm_STORED iv flush) (arm_STORED iv flush).
  Proof. pose proof sim_arm_COPY_. unfold arm_STORED. sim_t2. Qed.
  Lemma sim_arm_TYPEDO : sim2 eq (arm_TYPEDO iv flush) (arm_TYPEDO iv flush).
  Proof. unfold arm_TYPEDO. sim_t2. Qed.
  Lemma sim_arm_TYPE : sim2 eq (arm_TYPE iv flush) (arm_TYPE iv flush).
  Proof. pose proof sim_arm_TYPEDO. unfold arm_TYPE. sim_t2. Qed.
  Lemma sim_arm_DICT : sim2 eq (arm_DICT iv flush) (arm_DICT iv flush).
  Proof.
    pose proof sim_arm_TYPE. unfold arm_DICT.
    eapply (sim_bind eq); [apply sim_gs | intros s1 s2 <-].
    destruct (is_havedict s1 =? 0).
    - (* [14] the need-dictionary return: the padded total_in is the plain one plus the padded ir_in's 4 *)
      intros [s [? ? ? ? ? ? ? ? ? ? ?] [? ? ? ? ? ? ? ? ?]].
      split; [reflexivity|]. right. split; reflexivity.
    - sim_t2.
  Qed.
  Lemma sim_arm_DICTID : sim2 eq (arm_DICTID iv flush) (arm_DICTID iv flush).
  Proof. pose proof sim_arm_DICT. unfold arm_DICTID. sim_t2. Qed.
  Lemma sim_arm_HEAD : sim2 eq (arm_HEAD iv) (arm_HEAD iv).
  Proof. unfold arm_HEAD. sim_t2. Qed.
  Lemma sim_arm_LIT : sim2 eq arm_LIT arm_LIT.
  Proof. unfold arm_LIT. sim_t2. Qed.
  Lemma sim_DECODE_k : forall k p index need, sim2 eq (DECODE_k k p index need) (DECODE_k k p index need).
  Proof.
    induction k as [|k IH]; intros p index need; cbn [DECODE_k].
    - eapply (sim_bind eq); [exact sim_HOLD| intros a1 a2 <-]. apply sim_gs.
    - eapply (sim_bind eq); [exact sim_HOLD| intros h1 h2 <-].
      eapply (sim_bind eq); [apply sim_gr; intros r; reflexivity| intros b1 b2 <-].
      eapply (sim_bind eq); [apply sim_gs| intros e1 e2 <-].
      destruct (need e1 <=? b1); [apply sim_ret; reflexivity|].
      eapply (sim_bind eq); [exact sim_PULLBYTE| intros _ _ _; apply IH].
  Qed.
  (** MATCH's window / output copy: no input read *)
  Lemma sim_match_copy_w : forall from copy,
    sim2 eq (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
                      ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put)))
            (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
                      ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
  Proof.
    intros from copy [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]. rewrite wpad_eq.
    cbn [w_s w_c w_r padc padr irset_next irset_in icset_next_in icset_input ic_outbuf ir_put].
    destruct (match_copy _ _) as [[[ob put] ?] ?]. split; reflexivity.
  Qed.

  (** the leaves, dispatched on the program's head symbol: no unification against an unknown head (an [apply] there would
      reduce e.g. [inflate_table CODES .. 19 ..] by unfolding) *)
  Ltac sim_leaf_h :=
    lazymatch goal with
    | |- sim2 _ PULLBYTE _ => exact sim_PULLBYTE
    | |- sim2 _ (NEEDBITS _) _ => apply sim_NEEDBITS
    | |- sim2 _ HOLD _ => exact sim_HOLD
    | |- sim2 _ (BITS _) _ => apply sim_BITS
    | |- sim2 _ (DROPBITS _) _ => apply sim_DROPBITS
    | |- sim2 _ INITBITS _ => exact sim_INITBITS
    | |- sim2 _ BYTEBITS _ => exact sim_BYTEBITS
    | |- sim2 _ (set_mode _) _ => apply sim_set_mode
    | |- sim2 _ (set_msg _) _ => apply sim_set_msg
    | |- sim2 _ (go_bad _) _ => apply sim_go_bad
    | |- sim2 _ (crc_input _) _ => apply crc_input_sim
    | |- sim2 _ (gs _) _ => apply sim_gs
    | |- sim2 _ (us _) _ => apply sim_us
    | |- sim2 _ aleave _ => apply sim_leave
    | |- sim2 _ (areturn _) _ => apply sim_return
    | |- sim2 _ (aret _) _ => apply sim_ret; reflexivity
    | |- sim2 _ (gr _) _ => apply sim_gr; intros [rq1 rq2 rq3 rq4 rq5 rq6 rq7 rq8 rq9]; reflexivity
    | |- sim2 _ (ur _) _ => apply sim_ur; rec_eq
    | |- sim2 _ (uc _) _ => apply sim_uc; ic_eq
    | |- sim2 _ (amodify RESTORE) _ => apply sim_RESTORE
    | |- sim2 _ (aux _ _) _ => apply sim_aux
    | |- sim2 _ (set_back _ _) _ => unfold set_back; apply sim_aux
    | |- sim2 _ (add_back _ _) _ => unfold add_back; apply sim_aux
    | |- sim2 _ (set_adler_check _) _ => apply sim_set_adler_check
    | |- sim2 _ (DECODE_k _ _ _ _) _ => apply sim_DECODE_k
    | |- sim2 _ (DECODE1 _ _) _ => unfold DECODE1; apply sim_DECODE_k
    | |- sim2 _ (DECODE2 _ _) _ => unfold DECODE2; apply sim_DECODE_k
    | |- sim2 _ (CRC2 _) _ => apply sim_us
    | |- sim2 _ (CRC4 _) _ => apply sim_us
    | |- sim2 _ (set_lens _ _) _ => apply sim_us
    | |- sim2 _ (lens_repeat _ _) _ => apply sim_us
    | |- sim2 _ (fun _ => match match_copy _ _ with _ => _ end) _ => apply sim_match_copy_w
    | |- sim2 _ (fun _ => ARun _ _) _ => apply sim_peek; intros [? [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity
    | |- _ => hypsim
    end.
  Ltac sim_t3 :=
    repeat first
      [ solve [hypsim]
      | progress rnorm
      | match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
          destruct (inflate_table a b c d e f g h) as [[[[? ?] ?] ?] ?] end
      | progress rewrite ?scan_zero_pad4
      | match goal with |- context [scan_zero ?a ?b ?c] => destruct (scan_zero a b c) end
      | match goal with x : option (_ * _) |- _ => destruct x as [[? ?]|] end
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | lazymatch goal with
        | |- sim2 _ (abind _ _) _ =>
            first [ eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
                  | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
                  | eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3]| let H := fresh in intros ? ? H; subst] ]
        end
      | solve [sim_leaf_h] ].
  Ltac sim_t3g := repeat first [ progress sim_t3 | match goal with |- context [if ?b then _ else _] => destruct b end ].
  (*     speed (         , timed in       k91): on a bind whose first program is an [if] (codelens_body's
     `do lc <- if code_val here =? 16 then .. else ..`), sim_t3 first tried `exact sim_gr_id` and `exact sim_aget`; each
     failed only after 4.7 s of unfolding. sim_t3h sends such a bind straight to the cases that sim_t3 then took (the leaf,
     else sim_t3h on the [if] itself); every other goal goes the sim_t3 way. *)
  Ltac sim_t3h :=
    repeat first
      [ solve [hypsim]
      | progress rnorm
      | match goal with |- context [inflate_table ?a ?b ?c ?d ?e ?f ?g ?h] =>
          destruct (inflate_table a b c d e f g h) as [[[[? ?] ?] ?] ?] end
      | progress rewrite ?scan_zero_pad4
      | match goal with |- context [scan_zero ?a ?b ?c] => destruct (scan_zero a b c) end
      | match goal with x : option (_ * _) |- _ => destruct x as [[? ?]|] end
      | match goal with |- sim2 _ (if ?b then _ else _) (if ?b then _ else _) => destruct b end
      | lazymatch goal with
        | |- sim2 _ (abind (if _ then _ else _) _) _ =>
            first [ eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3h]| let H := fresh in intros ? ? H; subst] ]
        | |- sim2 _ (abind _ _) _ =>
            first [ eapply sim_bind; [exact sim_gr_id| let H := fresh in intros ?r1 ?r2 H; cbv beta in H; subst]
                  | eapply sim_bind; [exact sim_aget| let H := fresh in intros ?w1 ?w2 H; cbv beta in H; subst]
                  | eapply (sim_bind eq); [solve [sim_leaf_h]| let H := fresh in intros ? ? H; subst]
                  | eapply (sim_bind eq); [solve [sim_t3h]| let H := fresh in intros ? ? H; subst] ]
        end
      | solve [sim_leaf_h] ].

  Lemma sim_arm_MATCH : sim2 eq (arm_MATCH iv) (arm_MATCH iv).
  Proof. unfold arm_MATCH. sim_t3g. Qed.
  Lemma sim_arm_DISTEXT : sim2 eq (arm_DISTEXT iv) (arm_DISTEXT iv).
  Proof. pose proof sim_arm_MATCH. unfold arm_DISTEXT. sim_t3. Qed.
  Lemma sim_arm_DIST : sim2 eq (arm_DIST iv) (arm_DIST iv).
  Proof. pose proof sim_arm_DISTEXT. unfold arm_DIST. sim_t3. Qed.
  Lemma sim_arm_LENEXT : sim2 eq (arm_LENEXT iv) (arm_LENEXT iv).
  Proof. pose proof sim_arm_DIST. unfold arm_LENEXT. sim_t3. Qed.
  Lemma sim_lenlens_while1 : forall k, sim2 eq (lenlens_while1 k) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; sim_t3. Qed.
  Lemma sim_lenlens_while2 : forall k, sim2 eq (lenlens_while2 k) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; sim_t3. Qed.
  Lemma sim_codelens_body : sim2 eq codelens_body codelens_body.
  Proof. unfold codelens_body. sim_t3h. Qed.
  Lemma sim_codelens_while : forall k, sim2 eq (codelens_while k) (codelens_while k).
  Proof. pose proof sim_codelens_body. induction k as [|k IH]; cbn [codelens_while]; sim_t3. Qed.


  (** the arms that reach inflate_fast *)
  Lemma sim_fastmod : sim2 eq (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    intros w. split; [reflexivity|]. unfold amodify.
    assert (ER : forall w0, RESTORE (wpad w0) = wpad (RESTORE w0)) by (intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    assert (EL : forall w0, LOAD (wpad w0) = wpad (LOAD w0)) by (intros [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] [q0 q1 q2 q3 q4 q5 q6 q7 q8]]; reflexivity).
    rewrite ER, inflate_fast_pad, EL. reflexivity.
  Qed.
  Lemma sim_arm_LEN : sim2 eq (arm_LEN iv) (arm_LEN iv).
  Proof. pose proof sim_arm_LENEXT. pose proof sim_fastmod. unfold arm_LEN. sim_t3. Qed.
  Lemma sim_arm_LEN_ : sim2 eq (arm_LEN_ iv) (arm_LEN_ iv).
  Proof. pose proof sim_arm_LEN. unfold arm_LEN_. sim_t3. Qed.
  Lemma sim_arm_CODELENS : sim2 eq (arm_CODELENS iv flush) (arm_CODELENS iv flush).
  Proof. pose proof sim_arm_LEN_. pose proof (sim_codelens_while 321). unfold arm_CODELENS. sim_t3. Qed.
  Lemma sim_arm_LENLENS : sim2 eq (arm_LENLENS iv flush) (arm_LENLENS iv flush).
  Proof. pose proof sim_arm_CODELENS. pose proof (sim_lenlens_while1 19). pose proof (sim_lenlens_while2 19). unfold arm_LENLENS. sim_t3. Qed.
  Lemma sim_arm_TABLE : sim2 eq (arm_TABLE iv flush) (arm_TABLE iv flush).
  Proof. pose proof sim_arm_LENLENS. unfold arm_TABLE. sim_t3. Qed.

  (** the dispatch on the mode *)
  Lemma sim_dispatch : sim2 eq (dispatch iv flush) (dispatch iv flush).
  Proof.
    pose proof sim_arm_HEAD. pose proof sim_arm_FLAGS. pose proof sim_arm_TIME. pose proof sim_arm_OS. pose proof sim_arm_EXLEN.
    pose proof sim_arm_EXTRA. pose proof sim_arm_NAME. pose proof sim_arm_COMMENT. pose proof sim_arm_HCRC.
    pose proof sim_arm_DICTID. pose proof sim_arm_DICT. pose proof sim_arm_TYPE. pose proof sim_arm_TYPEDO.
    pose proof sim_arm_STORED. pose proof sim_arm_COPY_. pose proof sim_arm_COPY. pose proof sim_arm_TABLE.
    pose proof sim_arm_LENLENS. pose proof sim_arm_CODELENS. pose proof sim_arm_LEN_. pose proof sim_arm_LEN.
    pose proof sim_arm_LENEXT. pose proof sim_arm_DIST. pose proof sim_arm_DISTEXT. pose proof sim_arm_MATCH.
    pose proof sim_arm_LIT. pose proof sim_arm_CHECK. pose proof sim_arm_LENGTH. pose proof sim_arm_DONE.
    pose proof sim_arm_BAD. pose proof sim_arm_MEM. pose proof sim_arm_SYNC.
    unfold dispatch. sim_t3.
  Qed.
End ArmsPad.

(** PADc: inflate's loop commutes with the padding.
    [14]                           (route P): exactly, except when the loop stops on zlib 1.4's need-dictionary return,
    where the padded total_in differs ([PRes]); [inf_loop_pad] keeps its 1.3.1 equation under "the stop is not
    SRet Z_NEED_DICT", and [inf_loop_pad_nd] gives the other case. *)
Definition PRes (b1 b2 : istop * iw) : Prop :=
  fst b1 = fst b2 /\
  (snd b1 = wpad (snd b2)
   \/ (fst b2 = SRet Z_NEED_DICT /\ snd b1 = wpad (tin_set (snd b2) (ic_total_in (w_c (snd b1)))))).

Definition pstep (iv : ivariant) (flush : Z) (w : iw) : iw + (istop * iw) :=
  match dispatch iv flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.

Lemma pstep_eq : forall iv flush w, pstep iv flush w =
  match dispatch iv flush w with
  | ARun _ w' => inl w'
  | ALeave w' => inr (SLeave, w')
  | ARet rc w' => inr (SRet rc, w')
  end.
Proof. reflexivity. Qed.

Lemma inf_loop_pstep : forall iv flush w,
  inf_loop iv flush w =
  match iterK_nat (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) (pstep iv flush) w with
  | inl w' => (SLeave, w')
  | inr b => b
  end.
Proof. intros iv flush w. unfold inf_loop, pstep. rewrite iterZ_nat. reflexivity. Qed.

Lemma iterK_pad : forall iv flush n a,
  match iterK_nat n (pstep iv flush) (wpad a), iterK_nat n (pstep iv flush) a with
  | inl a1, inl a2 => a1 = wpad a2
  | inr b1, inr b2 => PRes b1 b2
  | _, _ => False
  end.
Proof.
  intros iv flush n. induction n as [|n IH]; intros a; cbn [iterK_nat]; [reflexivity|].
  rewrite (pstep_eq iv flush (wpad a)), (pstep_eq iv flush a).
  pose proof (sim_dispatch iv flush a) as D.
  destruct (dispatch iv flush (wpad a)) as [u1 w1|w1|rc1 w1]; destruct (dispatch iv flush a) as [u2 w2|w2|rc2 w2];
    cbn [ares_R] in D; try contradiction.
  - destruct D as [_ ->]. apply IH.
  - subst w1. unfold PRes. cbn [fst snd]. split; [reflexivity | left; reflexivity].
  - destruct D as [-> D]. unfold PRes. cbn [fst snd]. split; [reflexivity|].
    destruct D as [E|[ND E]]; [left; exact E | right; split; [rewrite ND; reflexivity | exact E]].
Qed.

Theorem inf_loop_pad_gen : forall (iv : ivariant) (flush : Z) (w : iw),
  PRes (inf_loop iv flush (wpad w)) (inf_loop iv flush w).
Proof.
  intros iv flush w. rewrite !inf_loop_pstep.
  change (ic_avail_in (w_c (wpad w))) with (ic_avail_in (w_c w)). change (ic_avail_out (w_c (wpad w))) with (ic_avail_out (w_c w)).
  pose proof (iterK_pad iv flush (Z.to_nat (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) w) as K.
  destruct (iterK_nat _ (pstep iv flush) (wpad w)) as [a1|b1];
    destruct (iterK_nat _ (pstep iv flush) w) as [a2|b2]; try contradiction.
  - subst a1. unfold PRes. cbn [fst snd]. split; [reflexivity | left; reflexivity].
  - exact K.
Qed.

Theorem inf_loop_pad_fst : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush (wpad w)) = fst (inf_loop iv flush w).
Proof. intros iv flush w. exact (proj1 (inf_loop_pad_gen iv flush w)). Qed.

Theorem inf_loop_pad : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush w) <> SRet Z_NEED_DICT ->
  inf_loop iv flush (wpad w) = (fst (inf_loop iv flush w), wpad (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w H. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[ND _]]); [|contradiction].
  destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E. subst x y. reflexivity.
Qed.

Theorem inf_loop_pad_nd : forall (iv : ivariant) (flush : Z) (w : iw),
  fst (inf_loop iv flush w) = SRet Z_NEED_DICT ->
  inf_loop iv flush (wpad w)
  = (fst (inf_loop iv flush w),
     wpad (tin_set (snd (inf_loop iv flush w)) (ic_total_in (w_c (snd (inf_loop iv flush (wpad w))))))).
Proof.
  intros iv flush w H. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[_ E]]);
    destruct (inf_loop iv flush (wpad w)) as [x y]; cbn [fst snd] in F, E |- *; subst x.
  - subst y. destruct (inf_loop iv flush w) as [st [s c r]]. cbn [fst snd]. destruct c. reflexivity.
  - apply injective_projections; cbn [fst snd]; [reflexivity | exact E].
Qed.

Lemma tin_set_id : forall w, tin_set w (ic_total_in (w_c w)) = w.
Proof. intros [s [] r]. reflexivity. Qed.

Lemma tin_set_eq : forall s c r t, tin_set (mkW s c r) t = mkW s (icset_total_in c t) r.
Proof. reflexivity. Qed.

Lemma icset_total_in_id : forall c, icset_total_in c (ic_total_in c) = c.
Proof. intros []. reflexivity. Qed.

(** the readers' form: the padded run ends at the plain run's stop, at the plain final world padded with some total_in,
    which is the plain total_in unless the stop is SRet Z_NEED_DICT *)
Theorem inf_loop_pad_ex : forall (iv : ivariant) (flush : Z) (w : iw), exists t,
  inf_loop iv flush (wpad w) = (fst (inf_loop iv flush w), wpad (tin_set (snd (inf_loop iv flush w)) t)) /\
  (fst (inf_loop iv flush w) <> SRet Z_NEED_DICT -> t = ic_total_in (w_c (snd (inf_loop iv flush w)))).
Proof.
  intros iv flush w. destruct (inf_loop_pad_gen iv flush w) as (F & [E|[ND E]]).
  - exists (ic_total_in (w_c (snd (inf_loop iv flush w)))). rewrite tin_set_id. split; [| intros _; reflexivity].
    destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E. subst x y. reflexivity.
  - exists (ic_total_in (w_c (snd (inf_loop iv flush (wpad w))))). split; [| intros H; contradiction].
    destruct (inf_loop iv flush (wpad w)) as [x y]. cbn [fst snd] in F, E |- *. subst x. apply injective_projections; cbn [fst snd]; [reflexivity | exact E].
Qed.
