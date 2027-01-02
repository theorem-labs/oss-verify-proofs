(*            (E24b, LEN's fast path): InfBack.inflate_fast_bk on the model's input array equals the run on just the
   unread bytes ([ib_normc]: the array from next_in on, next_in = 0), with next_in shifted back.  After in() serves,
   the model's array is the old unread bytes followed by in()'s, so only its unread part lies in one buffer, while
   IfBkSpec wants the call's whole input array in memory: LEN's fast call runs on the normalized copy. *)
From Stdlib Require Import ZArith List Bool Lia FMapPositive.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6B Require Import IfBkNowin.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbFastShift () := KReplay.lz_vm "##SKI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx!s|xs00C9!s|U3J6B;IbFastShift6xshift!v3,4Init5Logic3and00!sA82eq00C!uLf6ZIface7arr_getC!vGr7x_inputC56Stdlib6ZArith6BinInt1Z3add!tCs5x_beg!uAvwhave!s~s6x_sane!t}wnex!x@wwsiz!t~wlmask!s~vdmask!~as5fstep!~cjdd_far!sqhshiftf!sqg;!sq$_!u^$C!#4368eq_ind_r!#4Q19Datatypes4bool00!~\=ltb!#4tm6wrap32!t==sub!#3ssf_ou!|tt6f_distC!vw<andb!sD=negb!u|=eqbK!#<s>1K!|:y2!~:tfset_op!s~g<!s~&State3BADK!v|;6option01!zxnQMSG_invalid!xh$ance_too_far_back!wZz!u;h7InfBack<copy_tail_bk!t#o>!t#$while3_bk!#6rjwin!tto;!tt$do3!utj!wu/9!{Q$from!xws7fromptr02K!#E@:1!w7gB!y3/_shift!s}gD!y11!t#m<!y7%!swa9IfBkNowin>!uu0x!swe=!z+-!svg@!vg2x!vcgA!ts/!wal!#@$$!#;i%!svf:!sv&ou!suh?!}b+!uim=!#;1%!sx%".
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
  ltac2:(KReplay.run1z (kr_t_IbFastShift ()) [] "##y#p%1p%2p'2g0000S10g000NS11Q11g001dS12g003:S13f3f2f1O3f0Q13f4f3f2O3g004ES14Q!sa$4`S15!s1%5:S16!s1%6MS17f5O1g007eS18f0f6O2O3Q!sH$Q17f4O1f0O3O3i201jpB1120Q14Q!st'8BS19f4O1Q19f3O1O3!sD/9XS1:!sD%:!sD5;0S1;!sD%;!sD5<GS1<!sD%<!sD5=_S1=!sD%=!sD5?7S1>!sD%>!sD'!sA&@OS1?!sA%?!sA%O2!s$,Q15g00AgS1@g00C?S1Af5g00DJS1Bf6f!sS$g00EUS1Cf6Q1Af4!s;%!wE%0!t6%!v^,7O1Q!vv$8!vv16!vv'!vq2Q19!sZ%9f6!uL0Q1:!s?%:!s?4;!s?%;!s?4<!s?%<!s?4=!s?%=!s?4>!s?%>!s?'!s<%?!s<%?!s<%!vN1!u--8!u-%7!u-4!s?$:!s?4;!s?%;!s?4<!s?%<!s?4=!s?%=!s?4>!s?%>!s?'!u-'!s<$!u5$!u-/!sF$@Q1Af9Q1Bf:f7!s<%Cf:Q1Af8!s6%!x@%!uS':!uS%9!uS4;!uS%:!uS4!s?$;!s?4<!s?%<!s?4=!s?%=!s?4>!s?%>!s?'!uS'!s<$?!s<%!wY8:f<!tk%;!tk4!s?$;!s?4<!s?%<!s?4=!s?%=!s?4>!s?%>!s?'!tk'!s<$!tr$!tk,!w>,=Q1Bf>f;!w>'>Q1Af<!s6%!w>/:f>!u8%=!u84?!u8%>!u84!s?$<!s?4=!s?%=!s?4>!s?%>!s?'!u8'!s<$?!s<%!v{6;f@!tP%?!tP4!s?$<!s?4=!s?%=!s?4>!s?%>!s?'!tP'!s<$!tW$!tP'!v`,AQ1BfBf?!v`'BQ1Af@!s6%!v`/;fB!tu%A!tu4C!tu%B!tu4!s?$=!s?4>!s?%>!s?'!tu'!s<$?!s<%!vE4<fD!t5%C!t54!s?$=!s?4>!s?%>!s?'!t5'!s<$!t<$!t5%!v&,EQ1BfFfC!v&'FQ1AfD!s6%!v&/<fF!tZ%E!tZ4G!tZ%F!tZ4!s?$>!s?'!tZ'!s<$?!s<%!ug2=fH!sr%G!sr4!s?$>!s?'!sr'!s<$!sy$O3!uL/IQ1BfJfG!uL'JQ1AfH!s6%!uL/=fJ!t?%I!t?4K!t?%J!t?1!s<$?!s<%!u10>fL!sW%K!sW1!s<$?!s<-!tn$MQ1BfNfK!tn'NQ1AfL!s6%!tn/>fN!s|%M!s|1O!s|%NO1O3g00FeS1D!sA$9!sA%!sg%@g00GCS1E!s1&cS1Fg00H@S1Gg00IRS1Hg00IoS1!vO$RfOO2S1JO1S1Kf0O2O1S1Lg00KES1MQ!s?%NO2Q!sx'L\S1OQ1FQ1:fQO1Q1GQ1HQ1NQ1L!sc%PO2g00M:S1Qg00MXS1RQ1;fQO1g00N5S1S!sN%T!sN$NSS1Ug00OkS1VQ1JQ1PO2S1Wg00QCS1Xg00RX!#?q$S:O2S1Y!ut$TgS1Zg00V?S1[fQg00WXS1\!s0$Y3S1]fQQ1W!|l%O1n010!s#$20000Q1ZQ!s[&Z>S1^!s0$[VS1_Q1Jg00]0S1`!uK$KQ1NO2O1!sn'S1a!sq-100Q1CfR!v9%!v1$!v&%I!wW%9fP!sa$1S1bQ1MfOO1O2S1c!sV'!vd'P!vd,!sK$Q1b!s\%dO2Q1QQ!v^%!sL$!vY&eO2S1fQ1UQ1VfOQ1dO2S1gQ1XQ1YO3!uV&PQ1\fPQ1]fPQ1g!u9%S1h!v+3S1i!sW,^fPQ1_fOQ!uw&!u@&!u2&!u6%jO2S1kO2S1lO1S1m!v01O2S1nO3i211zpB0121Q!ze&:!ze0!vS4K!vO0o!w@$S1p!vK/f0!z+-o!sO%qO2Q1TO2!v'%!yW$qO2S1r!v+'S1s!x_'Q1\fQQ!y2%r!xB,t!y53!xS4nO3!uB1;!uB8p!xH8!t]$u!x7%f0!x2&O2Q1sQ!tIT2Q1BfQQ1VfN!yI+!s9$f!vL$vO1S1w!zE+Q!s7%x!#3%%!{0&1S1y!#42$2!u5=uQ!y{%zQ1Uf0!yp2!vg-f0!|r;a!s73!y+$21f!uE$2!uE0_fN!z0'xQ1w!ts%{!tsAz!x`$BfR!{j&q!{F%|!tz=Q1|!~oAQ1^!uH+1!wO;2!xr'I!#7N$!{69f0!{50}Q!#6B+!~W8NQ1}!sQ%~O2!wB$!uU2~!uU$2!wQ>Q20!uUF!sz&!~B+f0!#5:0!up>!{d+M!up;bf0!u\>f0!#50&21!u[82!tS$S22!u[?2!u[V!#4w%!#:}$!u_K!z['!#5j%!z`+!xf&!u{$!sv%S23O2S24O2S25!zp4!#8>'f!ud,gO2S26!#4Q'27!u`76O2S28!uc7S29!sW'f0O2S2:O1S2;!zqA!uF'[fPQ24O!|k7cQ!t#$f0!{eC2Q1\fO!#9R%!#4@3!v?%G!vL/!#4/'S2<!s,%=O2S2>!x_%?O2S2@!vX?27Q!uV0!x`'!vl$!xe,j!xIC!u5+^fOQ!w}%A!tFB!w`-PQ28O2S2B!z>:BfRQ2:!tNH[fOQ2@!wJ8!tK1!wS2!xl$C!ur2k!ukJ!tC$AO2S2D!ukHPQ!ua?!|]%!z3I]fOQ2>O2S2EO2S2F!tMJ1\fP!#775!xl0l!yf%G!tWI\fOQ!tR%HO2S2I!tWI!ua4000Q!tAK!w<$!t<$J!}&9C!sqAFQ2<!#3v'S2K!s`$E!sl/f0!st'!#Hh5M!#9^-I!s3%9fQ!#>N,2L!#A{%S2M!#4R%SQ1VfPQ2LO2S2NO!#78'S2O!w@&S!#4^3N!}3%S2P!s|%Q!wx8S!}f/_fP!#6U+!th$M!#;{&!ss'R!y{7CfS!up2!u0%2N!tw,SQ1ZQ2PO1S2T!tX52R!s|3!#ND&f!v~9!v5$TQ1VfQ!vx,!w,-I!s3%9fR!vx,O2S2UO!#:m0!sk$[fRQ1\fRQ1]fRQ2U!uc'V!{O7CfT!tU/2U!sv/2V!sW3!u>%g00^JS2W!u:$CfSQ2SO2S2XO!z='2OQ2XO3eQ!sJ/!xr$Y!sJ,QQ2YO3ei231bn0112301!vL$1pB2123!{11!|@+!}N$h!uB9RQ1iO2!tG0RQ1mO2S2Z!tG,GQ2ZO3e!tB9!|_$IO2g00^dS2[fQ!|p%3O6!~?&F!sC$`;!s@%E!s@$2?g00aTfQfPfOQ2>fMO5O6!#5=%A!sW$beS2\fO!s7%3!sC+@O2Q!s>'@!sr%4g00d6!s9%3!tG'PQ2?!sn$eF!s@%?!sk-5O2Q!ty$PQ24!s>%^!#<+&2!#jF&fY!sG%!sy&wg00go!#IT$O6Q1xg00i?!s6,_Q1vQ1{O2S2]g00jNfQfNQ1{!sd%V!sD$y!t#$kb!sA%y!sA%;fPO1f=O6!#C#%fAO6!#F/%fEO6!#C_3G!#Hj&!#FR+2^Q1w!#FR?wQ2^!sQ%_!#Cu-!te$2_O2S2`!#Qi=2`O!#Co>!#Qc%2]!#;A8CfQ!~w'K!tq3OO1Q2=O!#Sb,OO1!#NV,UQ2>!|q0J!tR72D!#3G6e!vY'AfPQ1vO2!tY&AfO!w{$2!|\$43AdmpB0124i253Al!s3%5f1f0O2n20!s~'12!s/&i262H0!sL$6i273Aws!s3$7!sY=!sS'83Awn!s3$8!sSE95Asane!s5$9!sUE:3Awh!s3$:!sSE;4Abeg!s4$;!sT+1!sT;<2_H!s2$<!sR?2!sR$=1!sQ%=!#;y$i2>2x!ui%>i2?1x!s1$?i2@1d!s1$@o").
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
