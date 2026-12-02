(*            (E24b, LEN's fast path): InfBack.inflate_fast_bk on the model's input array equals the run on just the
   unread bytes ([ib_normc]: the array from next_in on, next_in = 0), with next_in shifted back.  After in() serves,
   the model's array is the old unread bytes followed by in()'s, so only its unread part lies in one buffer, while
   IfBkSpec wants the call's whole input array in memory: LEN's fast call runs on the normalized copy. *)
From Stdlib Require Import ZArith List Bool Lia FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfBkNowin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the input from next_in on, as an array (arr_init: every index reads the original array, d further on) *)
Definition ib_normc (c : icall) : icall :=
  icset_next_in
    (icset_input c (arr_init (arr_len (ic_input c) - ic_next_in c) (fun j => arr_get (ic_input c) (j + ic_next_in c)))) 0.

Lemma arr_get_init_any : forall {A} n (g : Z -> A) j, arr_get (arr_init n g) j = g j.
Proof.
  intros A n g j. unfold arr_get, arr_init.
  destruct ((0 <=? j) && (j <? n)); [rewrite PositiveMap.gempty|]; reflexivity.
Qed.

(** f_in moved d further on *)
Definition shiftf (d : Z) (f : ffs) : ffs := fset_in f (f_in f + d).
Definition shift_fstep (d : Z) (r : fstep) : fstep :=
  match r with FCont f => FCont (shiftf d f) | FBreak f m g => FBreak (shiftf d f) m g end.

Lemma shiftf_in : forall d f, f_in (shiftf d f) = f_in f + d. Proof. reflexivity. Qed.
Lemma shiftf_out : forall d f, f_out (shiftf d f) = f_out f. Proof. reflexivity. Qed.
Lemma shiftf_hold : forall d f, f_hold (shiftf d f) = f_hold f. Proof. reflexivity. Qed.
Lemma shiftf_bits : forall d f, f_bits (shiftf d f) = f_bits f. Proof. reflexivity. Qed.
Lemma shiftf_len : forall d f, f_len (shiftf d f) = f_len f. Proof. reflexivity. Qed.
Lemma shiftf_dist : forall d f, f_dist (shiftf d f) = f_dist f. Proof. reflexivity. Qed.
Lemma shiftf_op : forall d f, f_op (shiftf d f) = f_op f. Proof. reflexivity. Qed.
Lemma shiftf_from : forall d f, f_from (shiftf d f) = f_from f. Proof. reflexivity. Qed.
Lemma shiftf_ob : forall d f, f_ob (shiftf d f) = f_ob f. Proof. reflexivity. Qed.
Lemma fdrop_shift : forall d f n, fdrop (shiftf d f) n = shiftf d (fdrop f n). Proof. intros d [] n; reflexivity. Qed.
Lemma fset_len_shift : forall d f v, fset_len (shiftf d f) v = shiftf d (fset_len f v). Proof. intros d [] v; reflexivity. Qed.
Lemma fset_dist_shift : forall d f v, fset_dist (shiftf d f) v = shiftf d (fset_dist f v). Proof. intros d [] v; reflexivity. Qed.
Lemma fset_op_shift : forall d f v, fset_op (shiftf d f) v = shiftf d (fset_op f v). Proof. intros d [] v; reflexivity. Qed.
Lemma fset_from_shift : forall d f v, fset_from (shiftf d f) v = shiftf d (fset_from f v). Proof. intros d [] v; reflexivity. Qed.
Lemma fset_ob_shift : forall d f v, fset_ob (shiftf d f) v = shiftf d (fset_ob f v). Proof. intros d [] v; reflexivity. Qed.
Lemma fset_out_shift : forall d f v, fset_out (shiftf d f) v = shiftf d (fset_out f v). Proof. intros d [] v; reflexivity. Qed.

(** x's input is xn's, d further on; every other field the fast path reads agrees *)
Definition xshift (d : Z) (x xn : ffx) : Prop :=
  (forall j, arr_get (x_input x) (j + d) = arr_get (x_input xn) j)
  /\ x_beg x = x_beg xn /\ x_whave x = x_whave xn /\ x_sane x = x_sane xn /\ x_wnext x = x_wnext xn
  /\ x_wsize x = x_wsize xn /\ x_lmask x = x_lmask xn /\ x_dmask x = x_dmask xn.

Lemma fpull_shift : forall d x xn f, xshift d x xn -> fpull x (shiftf d f) = shiftf d (fpull xn f).
Proof.
  intros d x xn [a1 a2 a3 a4 a5 a6 a7 a8 a9] (Hin & _).
  unfold fpull, shiftf, fset_in, fset_hold, fset_bits. cbn [f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob].
  rewrite (Hin a1). f_equal. lia.
Qed.
Lemma fpull2_if_shift : forall d x xn f, xshift d x xn -> fpull2_if x (shiftf d f) = shiftf d (fpull2_if xn f).
Proof.
  intros d x xn f H. unfold fpull2_if. rewrite shiftf_bits.
  destruct (f_bits f <? 15); [rewrite !(fpull_shift d x xn) by exact H|]; reflexivity.
Qed.

(** the copies move no input *)
Lemma loopZ_map : forall {A} (g : A -> A) n (step : A -> bool * A) a,
  (forall a, step (g a) = (fst (step a), g (snd (step a)))) -> loopZ n step (g a) = g (loopZ n step a).
Proof.
  intros A g n step a H. unfold loopZ. rewrite !iterZ_nat. generalize (Z.to_nat n) as k. intros k. revert a.
  induction k as [|k IH]; intros a; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (step a) as [c a']. cbn [fst snd]. destruct c; [apply IH | reflexivity].
Qed.
Lemma cp1_bk_shift : forall d x f, cp1_bk x (shiftf d f) = shiftf d (cp1_bk x f).
Proof. intros d x [a1 a2 a3 a4 a5 a6 a7 fr ob]. unfold cp1_bk, shiftf. destruct fr; reflexivity. Qed.
Lemma copy_op_bk_shift : forall d x f, copy_op_bk x (shiftf d f) = shiftf d (copy_op_bk x f).
Proof.
  intros d x f. unfold copy_op_bk. rewrite shiftf_op. apply loopZ_map.
  intros g. rewrite cp1_bk_shift, fset_op_shift. reflexivity.
Qed.
Lemma copy_while3_bk_shift : forall d x f, copy_while3_bk x (shiftf d f) = shiftf d (copy_while3_bk x f).
Proof.
  intros d x f. unfold copy_while3_bk. rewrite shiftf_len. apply loopZ_map.
  intros g. cbv beta zeta. repeat first [rewrite shiftf_len | rewrite cp1_bk_shift | rewrite fset_len_shift].
  destruct (2 <? f_len g); reflexivity.
Qed.
Lemma copy_do3_bk_shift : forall d x f, copy_do3_bk x (shiftf d f) = shiftf d (copy_do3_bk x f).
Proof.
  intros d x f. unfold copy_do3_bk. rewrite shiftf_len. apply loopZ_map.
  intros g. cbv beta zeta. repeat first [rewrite shiftf_len | rewrite cp1_bk_shift | rewrite fset_len_shift].
  reflexivity.
Qed.
Lemma copy_tail_bk_shift : forall d x f, copy_tail_bk x (shiftf d f) = shiftf d (copy_tail_bk x f).
Proof.
  intros d x f. unfold copy_tail_bk. rewrite shiftf_len.
  destruct (negb (f_len f =? 0)); [|reflexivity]. rewrite cp1_bk_shift, shiftf_len.
  destruct (1 <? f_len (cp1_bk x f)); [rewrite cp1_bk_shift|]; reflexivity.
Qed.

Local Ltac shift_rw x xn H :=
  repeat first
    [ rewrite fdrop_shift | rewrite fset_len_shift | rewrite fset_dist_shift | rewrite fset_op_shift
    | rewrite fset_from_shift | rewrite fset_ob_shift | rewrite fset_out_shift
    | rewrite shiftf_out | rewrite shiftf_hold | rewrite shiftf_bits | rewrite shiftf_len | rewrite shiftf_dist
    | rewrite shiftf_op | rewrite shiftf_from | rewrite shiftf_ob
    | rewrite (fpull_shift _ x xn _ H) | rewrite (fpull2_if_shift _ x xn _ H)
    | rewrite copy_op_bk_shift | rewrite copy_while3_bk_shift | rewrite copy_do3_bk_shift | rewrite copy_tail_bk_shift
    | rewrite (copy_op_bk_x xn x) | rewrite (copy_while3_bk_x xn x) | rewrite (copy_do3_bk_x xn x)
    | rewrite (copy_tail_bk_x xn x) ].
(* one condition at a time, never a literal true / false *)
Local Ltac if_sync :=
  repeat (match goal with
          | |- context [if ?c then _ else _] =>
              lazymatch c with true => fail | false => fail | _ => destruct c end
          end; cbv beta iota).

(** dodist_bk's body in slices, each its text verbatim.  [dodist_bk_S] / [dolen_bk_S] / [inflate_fast_bk_split]
    hand the kernel the one-step expansion to check against each side: converting the two folded sides
    directly (reflexivity, or the kernel on eq_refl) ran over 300 s; this takes 0.08 s. *)
Definition dd_pull (x : ffx) (op : Z) (f : ffs) : ffs :=
  if f_bits f <? op then
    let f := fpull x f in
    if f_bits f <? op then fpull x f else f
  else f.
Definition dw_cp (x : ffx) (f : ffs) : ffs :=
  let f := fset_len f (wrap32 (f_len f - f_op f)) in
  let f := copy_op_bk x f in
  fset_from f (FOut (f_out f - f_dist f)).
Definition dw_one (x : ffx) (f : ffs) : ffs := if f_op f <? f_len f then dw_cp x f else f.
Definition dw_wrap2 (x : ffx) (f : ffs) : ffs :=
  let f := fset_from f (FWin 0) in
  if x_wnext x <? f_len f then dw_cp x (fset_op f (x_wnext x)) else f.
Definition dw_wrap (x : ffx) (f : ffs) : ffs :=
  if f_op f <? f_len f then dw_wrap2 x (copy_op_bk x (fset_len f (wrap32 (f_len f - f_op f)))) else f.
Definition dd_win (x : ffx) (f : ffs) : ffs :=
  if x_wnext x =? 0 then dw_one x (fset_from f (FWin (x_wsize x - f_op f)))
  else if x_wnext x <? f_op f then
    let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
    dw_wrap x (fset_op f (wrap32 (f_op f - x_wnext x)))
  else dw_one x (fset_from f (FWin (x_wnext x - f_op f))).
Definition dd_far (x : ffx) (f : ffs) : fstep :=
  let op := wrap32 (f_out f - x_beg x) in
  if op <? f_dist f then
    let op := wrap32 (f_dist f - op) in
    if (x_whave x <? op) && negb (x_sane x =? 0) then
      FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
    else
    let f := fset_op f op in
    let f := dd_win x f in
    let f := copy_while3_bk x f in
    FCont (copy_tail_bk x f)
  else
    let f := fset_from f (FOut (f_out f - f_dist f)) in
    let f := copy_do3_bk x f in
    FCont (copy_tail_bk x f).
Definition dd_len (x : ffx) (here : Z) (f : ffs) : fstep :=
  let f := fset_dist f (code_val here) in
  let op := Z.land (code_op here) 15 in
  let f := dd_pull x op f in
  let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
  dd_far x (fdrop f op).
Definition dd_step (x : ffx) (s : inflate_state) (here : Z) (rec : Z -> ffs -> fstep) (f : ffs) : fstep :=
  let op := code_op here in
  if negb (Z.land op 16 =? 0) then dd_len x here f
  else if Z.land op 64 =? 0 then rec (code_at s (is_distcode s) (code_val here + Z.land (f_hold f) (zmask op))) f
  else FBreak f BAD (Some MSG_invalid_distance_code).

Lemma dodist_bk_S : forall k x s here f,
  dodist_bk (S k) x s here f = dd_step x s here (dodist_bk k x s) (fdrop f (code_bits here)).
Proof.
  intros k x s here f.
  match goal with |- ?L = _ => let e := eval cbn [dodist_bk] in L in exact_no_check (eq_refl e) end.
Qed.

Lemma dd_pull_shift : forall d x xn op f, xshift d x xn -> dd_pull x op (shiftf d f) = shiftf d (dd_pull xn op f).
Proof. intros d x xn op f H. unfold dd_pull. cbv beta zeta. shift_rw x xn H. if_sync; reflexivity. Qed.
Lemma dw_cp_shift : forall d x xn f, xshift d x xn -> dw_cp x (shiftf d f) = shiftf d (dw_cp xn f).
Proof. intros d x xn f H. unfold dw_cp. cbv beta zeta. shift_rw x xn H. reflexivity. Qed.
Lemma dw_one_shift : forall d x xn f, xshift d x xn -> dw_one x (shiftf d f) = shiftf d (dw_one xn f).
Proof.
  intros d x xn f H. unfold dw_one. shift_rw x xn H. rewrite (dw_cp_shift d x xn f H). if_sync; reflexivity.
Qed.
Lemma dw_wrap2_shift : forall d x xn f, xshift d x xn -> dw_wrap2 x (shiftf d f) = shiftf d (dw_wrap2 xn f).
Proof.
  intros d x xn f H. pose proof H as (_ & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold dw_wrap2. cbv beta zeta. rewrite Awn. shift_rw x xn H.
  rewrite (dw_cp_shift d x xn _ H). if_sync; reflexivity.
Qed.
Lemma dw_wrap_shift : forall d x xn f, xshift d x xn -> dw_wrap x (shiftf d f) = shiftf d (dw_wrap xn f).
Proof.
  intros d x xn f H. unfold dw_wrap. shift_rw x xn H. rewrite (dw_wrap2_shift d x xn _ H). if_sync; reflexivity.
Qed.
Lemma dd_win_shift : forall d x xn f, xshift d x xn -> dd_win x (shiftf d f) = shiftf d (dd_win xn f).
Proof.
  intros d x xn f H. pose proof H as (_ & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold dd_win. cbv beta zeta. rewrite Awn, Aws. shift_rw x xn H.
  repeat first [rewrite (dw_one_shift d x xn _ H) | rewrite (dw_wrap_shift d x xn _ H)].
  if_sync; reflexivity.
Qed.
Lemma dd_far_shift : forall d x xn f, xshift d x xn -> dd_far x (shiftf d f) = shift_fstep d (dd_far xn f).
Proof.
  intros d x xn f H. pose proof H as (_ & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold dd_far. cbv beta zeta. rewrite Abeg, Awh, Asane. shift_rw x xn H.
  rewrite (dd_win_shift d x xn _ H). shift_rw x xn H. if_sync; reflexivity.
Qed.
Lemma dd_len_shift : forall d x xn here f, xshift d x xn -> dd_len x here (shiftf d f) = shift_fstep d (dd_len xn here f).
Proof.
  intros d x xn here f H. unfold dd_len. cbv beta zeta. shift_rw x xn H.
  rewrite (dd_pull_shift d x xn _ _ H). shift_rw x xn H. apply dd_far_shift. exact H.
Qed.
Lemma dd_step_shift : forall d x xn s here rec recn f, xshift d x xn ->
  (forall h g, rec h (shiftf d g) = shift_fstep d (recn h g)) ->
  dd_step x s here rec (shiftf d f) = shift_fstep d (dd_step xn s here recn f).
Proof.
  intros d x xn s here rec recn f H Hr. unfold dd_step. cbv beta zeta.
  rewrite shiftf_hold, (dd_len_shift d x xn here f H), Hr. if_sync; reflexivity.
Qed.

Lemma dodist_bk_shift : forall k d x xn s here f, xshift d x xn ->
  dodist_bk k x s here (shiftf d f) = shift_fstep d (dodist_bk k xn s here f).
Proof.
  induction k as [|k IH]; intros d x xn s here f H; [reflexivity|].
  rewrite !dodist_bk_S, fdrop_shift. apply dd_step_shift; [exact H|].
  intros h g. apply IH. exact H.
Qed.

(** dolen_bk's body in slices *)
Definition dl_lenx (x : ffx) (op : Z) (f : ffs) : ffs :=
  if negb (op =? 0) then
    let f := if f_bits f <? op then fpull x f else f in
    let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
    fdrop f op
  else f.
Definition dl_len (x : ffx) (s : inflate_state) (here : Z) (f : ffs) : fstep :=
  let f := fset_len f (code_val here) in
  let f := dl_lenx x (Z.land (code_op here) 15) f in
  let f := fpull2_if x f in
  dodist_bk 4 x s (code_at s (is_distcode s) (Z.land (f_hold f) (x_dmask x))) f.
Definition dl_step (x : ffx) (s : inflate_state) (here : Z) (rec : Z -> ffs -> fstep) (f : ffs) : fstep :=
  let op := code_op here in
  if op =? 0 then
    let f := fset_ob f (arr_set (f_ob f) (f_out f) (wrap8 (code_val here))) in
    FCont (fset_out f (f_out f + 1))
  else if negb (Z.land op 16 =? 0) then dl_len x s here f
  else if Z.land op 64 =? 0 then rec (code_at s (is_lencode s) (code_val here + Z.land (f_hold f) (zmask op))) f
  else if negb (Z.land op 32 =? 0) then FBreak f TYPE None
  else FBreak f BAD (Some MSG_invalid_literal_length_code).

Lemma dolen_bk_S : forall k x s here f,
  dolen_bk (S k) x s here f = dl_step x s here (dolen_bk k x s) (fdrop f (code_bits here)).
Proof.
  intros k x s here f.
  match goal with |- ?L = _ => let e := eval cbn [dolen_bk] in L in exact_no_check (eq_refl e) end.
Qed.

Lemma dl_lenx_shift : forall d x xn op f, xshift d x xn -> dl_lenx x op (shiftf d f) = shiftf d (dl_lenx xn op f).
Proof.
  intros d x xn op f H. unfold dl_lenx. cbv beta zeta. shift_rw x xn H. if_sync; shift_rw x xn H; reflexivity.
Qed.
Lemma dl_len_shift : forall d x xn s here f, xshift d x xn ->
  dl_len x s here (shiftf d f) = shift_fstep d (dl_len xn s here f).
Proof.
  intros d x xn s here f H. pose proof H as (_ & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold dl_len. cbv beta zeta. rewrite Adm. shift_rw x xn H.
  rewrite (dl_lenx_shift d x xn _ _ H). shift_rw x xn H. apply dodist_bk_shift. exact H.
Qed.
Lemma dl_step_shift : forall d x xn s here rec recn f, xshift d x xn ->
  (forall h g, rec h (shiftf d g) = shift_fstep d (recn h g)) ->
  dl_step x s here rec (shiftf d f) = shift_fstep d (dl_step xn s here recn f).
Proof.
  intros d x xn s here rec recn f H Hr. unfold dl_step. cbv beta zeta. shift_rw x xn H.
  rewrite (dl_len_shift d x xn s here f H), Hr. if_sync; reflexivity.
Qed.

Lemma dolen_bk_shift : forall k d x xn s here f, xshift d x xn ->
  dolen_bk k x s here (shiftf d f) = shift_fstep d (dolen_bk k xn s here f).
Proof.
  induction k as [|k IH]; intros d x xn s here f H; [reflexivity|].
  rewrite !dolen_bk_S, fdrop_shift. apply dl_step_shift; [exact H|].
  intros h g. apply IH. exact H.
Qed.

Lemma fast_trip_bk_shift : forall d x xn s f, xshift d x xn ->
  fast_trip_bk x s (shiftf d f) = shift_fstep d (fast_trip_bk xn s f).
Proof.
  intros d x xn s f H. pose proof H as (_ & Abeg & Awh & Asane & Awn & Aws & Alm & Adm).
  unfold fast_trip_bk. cbv beta zeta. rewrite (fpull2_if_shift d x xn f H), shiftf_hold, Alm.
  apply dolen_bk_shift. exact H.
Qed.

(** the main loop *)
Lemma iterK_nat_map : forall {A B} (g : A -> A) (h : B -> B) n (st stn : A -> A + B) a,
  (forall a, st (g a) = match stn a with inl a' => inl (g a') | inr b => inr (h b) end) ->
  iterK_nat n st (g a) = match iterK_nat n stn a with inl a' => inl (g a') | inr b => inr (h b) end.
Proof.
  intros A B g h n st stn a H. revert a. induction n as [|n IH]; intros a; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (stn a) as [a'|b]; cbv beta iota; [apply IH | reflexivity].
Qed.
Lemma iterZ_map : forall {A B} (g : A -> A) (h : B -> B) n (st stn : A -> A + B) dflt dfltn a,
  (forall a, st (g a) = match stn a with inl a' => inl (g a') | inr b => inr (h b) end) ->
  (forall a, dflt (g a) = h (dfltn a)) ->
  iterZ n st dflt (g a) = h (iterZ n stn dfltn a).
Proof.
  intros A B g h n st stn dflt dfltn a H Hd. rewrite !iterZ_nat, (iterK_nat_map g h _ st stn a H).
  destruct (iterK_nat _ stn a); cbv beta iota; [apply Hd | reflexivity].
Qed.

Definition fl_step (x : ffx) (s : inflate_state) (f : ffs) : ffs + (ffs * option (Z * option Z)) :=
  match fast_trip_bk x s f with
  | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
  | FBreak f' mode msg => inr (f', Some (mode, msg))
  end.
Definition shift_res (d : Z) (r : ffs * option (Z * option Z)) : ffs * option (Z * option Z) :=
  let '(f, mm) := r in (shiftf d f, mm).

Lemma fl_step_shift : forall d x xn s f, xshift d x xn -> x_last x = x_last xn + d -> x_end x = x_end xn ->
  fl_step x s (shiftf d f) = match fl_step xn s f with inl f' => inl (shiftf d f') | inr b => inr (shift_res d b) end.
Proof.
  intros d x xn s f H Hl He. unfold fl_step. rewrite (fast_trip_bk_shift d x xn s f H).
  destruct (fast_trip_bk xn s f) as [g|g m msg]; cbn [shift_fstep]; [|reflexivity].
  rewrite shiftf_in, shiftf_out, Hl, He.
  replace (f_in g + d <? x_last xn + d) with (f_in g <? x_last xn).
  - destruct ((f_in g <? x_last xn) && (f_out g <? x_end xn)); reflexivity.
  - destruct (Z.ltb_spec (f_in g) (x_last xn)), (Z.ltb_spec (f_in g + d) (x_last xn + d));
      try reflexivity; exfalso; lia.
Qed.

Lemma fl_loop_shift : forall d x xn s N f, xshift d x xn -> x_last x = x_last xn + d -> x_end x = x_end xn ->
  iterZ N (fl_step x s) (fun f => (f, None)) (shiftf d f)
  = shift_res d (iterZ N (fl_step xn s) (fun f => (f, None)) f).
Proof.
  intros d x xn s N f H Hl He. apply (iterZ_map (shiftf d) (shift_res d)).
  - intros a. apply fl_step_shift; assumption.
  - intros a. reflexivity.
Qed.

(** inflate_fast_bk cut at its loop *)
Definition ifb_x (s : inflate_state) (c : icall) (r : iregs) : ffx :=
  mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
       (ic_next_out c - wrap32 (ir_out r - ic_avail_out c)) (ic_next_out c + wrap32 (ic_avail_out c - 257))
       (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
       (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s).
Definition ifb_post (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (res : ffs * option (Z * option Z)) : iw :=
  let '(f, mm) := res in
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

Lemma inflate_fast_bk_split : forall s c r,
  inflate_fast_bk (mkW s c r) =
  ifb_post s c r (ifb_x s c r)
    (iterZ (8 * ic_avail_in c + ic_avail_out c + 80) (fl_step (ifb_x s c r) s) (fun f => (f, None))
       (mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c))).
Proof.
  intros s c r.
  match goal with
  | |- ?L = _ => let e := eval cbv beta zeta delta [inflate_fast_bk] in L in exact_no_check (eq_refl e)
  end.
Qed.

Lemma ifb_f0_shift : forall s c,
  mkF (ic_next_in c) (ic_next_out c) (is_hold s) (is_bits s) 0 0 0 (FOut 0) (ic_outbuf c)
  = shiftf (ic_next_in c)
      (mkF (ic_next_in (ib_normc c)) (ic_next_out (ib_normc c)) (is_hold s) (is_bits s) 0 0 0 (FOut 0)
           (ic_outbuf (ib_normc c))).
Proof. reflexivity. Qed.

(** the top: the run on the model's input = the run on the unread bytes, next_in moved back and the input put back *)
Theorem inflate_fast_bk_normc : forall s c r,
  inflate_fast_bk (mkW s c r) =
  let w' := inflate_fast_bk (mkW s (ib_normc c) r) in
  mkW (w_s w') (icset_input (icset_next_in (w_c w') (ic_next_in (w_c w') + ic_next_in c)) (ic_input c)) (w_r w').
Proof.
  intros s c r. rewrite !inflate_fast_bk_split, (ifb_f0_shift s c).
  change (ic_avail_in (ib_normc c)) with (ic_avail_in c). change (ic_avail_out (ib_normc c)) with (ic_avail_out c).
  assert (Hx : xshift (ic_next_in c) (ifb_x s c r) (ifb_x s (ib_normc c) r)).
  { split; [|repeat split].
    intros j. unfold ifb_x, ib_normc, icset_next_in, icset_input. cbn [x_input ic_input].
    rewrite arr_get_init_any. reflexivity. }
  assert (Hl : x_last (ifb_x s c r) = x_last (ifb_x s (ib_normc c) r) + ic_next_in c).
  { unfold ifb_x, ib_normc, icset_next_in, icset_input. cbn [x_last ic_next_in ic_avail_in]. lia. }
  rewrite (fl_loop_shift (ic_next_in c) (ifb_x s c r) (ifb_x s (ib_normc c) r) s _ _ Hx Hl eq_refl).
  destruct (iterZ _ (fl_step (ifb_x s (ib_normc c) r) s) _ _) as [fn mm].
  destruct fn as [a1 a2 a3 a4 a5 a6 a7 a8 a9]. destruct c as [i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11].
  destruct mm as [[m [g|]]|];
  cbv beta iota zeta delta [ifb_post shift_res ifb_x ib_normc shiftf fset_in fset_bits fset_hold
    icset_input icset_next_in icset_outbuf icset_next_out icset_avail_in icset_avail_out icset_msg
    ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
    ic_data_type ic_msg f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob x_last x_end w_s w_c w_r];
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end; cbv beta iota;
  try (exfalso; lia); f_equal; f_equal; try lia; f_equal; lia.
Qed.
