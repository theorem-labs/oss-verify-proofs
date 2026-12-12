(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table                          md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel DeflFastModel DeflSlowModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p DeflSlow6_7p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_Mp () := KReplay.lz_vm "##rgI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u3g:!u3&Blk8loop_out!u+/!tH3bool00C56Stdlib6ZArith6BinInt1Z3ltbC!vrs<ds_lookahead!t+t=MIN_LOOKAHEAD!t,g9!t,&Lz;fill_windowC!vr<andb!vp=eq!vph6ZIface:Z_NO_FLUSHK!yuA1K!yu{3K!w'qblock!}#&1K!}#?!uJ}2!wjg=DeflSlowModel7slow_p1I!#3'62eq!}]>6option!#3g3!sH,3sndC;!u%U4D17b3D6P<!tz'6_Mp3FXG7st_fill!tA=fst!tAq8st_srestK!v#C1!sHD2K!w,;1!u'q:!xE&_eqC!zLqA!#9r'low_body!zSuD!t24_eq!z`83and!#8x=2le!}a@2!sD=8positiv!~L@!sK,3!#9%s>ds_prev_length!tSG2!v#<6modulo!#8O<add!sC=su!#<^t;ds_strstart!#<]t!vZ'match!xq@3!um=pow!tht?set!xE/!uquset!#@W}@set_dyn_dtree_fc!t0}l!t0{<set_sym_next!xPzending_buf!#B6m7arr_set!#3rx!u%q!t-4lit_bufsize!#3Sx!x?n!w6&5wrap8!swn6wrap16!sxs3!#8G=shiftr!{Luds!}[t!{L/g!{Lv=!#6q$_code_a!v1|!#5p{6d!u1$!s~t:!|L&end!x5n3ar!z5h4Prog3blk!#Y=s5cstrm00K!z#t!#Z>01!}T<9mod_small!#J774True0!#NZ8!sB%0!#Sf<list01I4!tI&9micromega:ZM!s1';!t^%!uj$!#Z/>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!t[I5!spE7!#Hm=N02!xX<8B!vZ&!sH6!{I-CZ!sT$Checker_sound!uu=bool01!sxA=!sx0!sR6!{]&4fin!#Mk<2ltC9!#3~T2E19BitsModel:wrap8_mod'K!#R|;!x;F3!x;I1!#gp76!#gp$!~{@3!sD@1!#hp;transC5!y6+!y-&6IntDef!#c>%!sE>add!t&87f_equal!#Ykp9tdist_D!#Cgh!#F_0set_!#?>%!#:Ms7!t#$id01C!t%y!u&~!#dBh5Trees=tr_tally_dis!#EUW!y275p7!y,$st".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
(*         (E16 raw deflate,           ;             's               (a)): strip_ok's fill conjunct asks rb_wrap (wrap 0
   or 1), not wrap 1, so the D6U slow walk covers raw streams; the D6S walk's own read_buf has the raw path too
   (FillWin6Bp.rb_tail0). *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Definition st_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
    let s := fill_window s in
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).

Definition st_hash (s : deflate_state) : deflate_state * Z :=
  if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL).

Definition st_bflush (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

(* [comment removed for export] *)
Definition tail_st (s : deflate_state) : deflate_state :=
  set_insert s (if Z.ltb (ds_strstart s) (MIN_MATCH - 1) then ds_strstart s else MIN_MATCH - 1).

Lemma MIN_LOOKAHEAD_eq : MIN_LOOKAHEAD = 262.
Proof. reflexivity. Qed.

Lemma st_fill_hi : forall s flush, 262 <= ds_lookahead s -> st_fill s flush = (s, None).
Proof using .
  intros s flush H. unfold st_fill. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [lia | reflexivity].
Qed.

Definition fill_out (s1 : deflate_state) (flush : Z) : option loop_out :=
  if Z.ltb (ds_lookahead s1) 262 && Z.eqb flush 0 then Some (LRet need_more)
  else if Z.eqb (ds_lookahead s1) 0 then Some LBreak else None.

Lemma st_fill_lo : forall s flush, ds_lookahead s < 262 ->
  st_fill s flush = (fill_window s, fill_out (fill_window s) flush).
Proof using .
  intros s flush H. unfold st_fill, fill_out, Z_NO_FLUSH. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [| lia].
  destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity.
Qed.

(* [comment removed for export] *)
Definition hash_hh (s1 : deflate_state) : Z :=
  arr_get (ds_head s1) (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2))).

Lemma st_hash_hi : forall s1, 3 <= ds_lookahead s1 -> st_hash s1 = (ins_str s1 (ds_strstart s1), hash_hh s1).
Proof using .
  intros s1 H. unfold st_hash, MIN_MATCH, hash_hh. destruct (Z.leb_spec 3 (ds_lookahead s1)); [| lia].
  rewrite ins_str_eq. reflexivity.
Qed.

Lemma st_hash_lo : forall s1, ds_lookahead s1 < 3 -> st_hash s1 = (s1, NIL).
Proof using . intros s1 H. unfold st_hash, MIN_MATCH. destruct (Z.leb_spec 3 (ds_lookahead s1)); [lia | reflexivity]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sl_lm_cond (s : deflate_state) (hh : Z) : bool :=
  negb (hh =? 0) && (ds_prev_length s <? ds_max_lazy_match s) && (wrap32 (ds_strstart s - hh) <=? ds_w_size s - 262).

Definition sl_filter (s : deflate_state) : bool :=
  (ds_match_length s <=? 5) && ((ds_strategy s =? 1) || ((ds_match_length s =? 3) && (4096 <? wrap32 (ds_strstart s - ds_match_start s)))).

Definition st_lm (s : deflate_state) (hh : Z) : deflate_state :=
  if sl_lm_cond s hh then
    let s1 := set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) in
    if sl_filter s1 then set_match_length s1 2 else s1
  else s.

Definition dist_cond (s : deflate_state) : bool := (3 <=? ds_prev_length s) && (ds_match_length s <=? ds_prev_length s).

(* [comment removed for export] *)
Definition st_sdist (s : deflate_state) : deflate_state * bool :=
  let mi := wrap32 (ds_strstart s + ds_lookahead s - 3) in
  let '(s1, b) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - 3) in
  let s2 := set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))) in
  let s3 := set_prev_length s2 (ds_prev_length s2 - 2) in
  let s4 := deflate_slow_insert (Z.to_nat (ds_prev_length s3)) s3 mi in
  let s5 := set_match_available s4 0 in
  let s6 := set_match_length s5 2 in
  (set_strstart s6 (ds_strstart s6 + 1), b).

(* [comment removed for export] *)
Definition st_slit (s : deflate_state) : deflate_state * loop_out :=
  let '(s1, b) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
  let s2 := if b then flush_block_only s1 0 else s1 in
  let s3 := set_lookahead (set_strstart s2 (ds_strstart s2 + 1)) (ds_lookahead s2 - 1) in
  (s3, if cs_avail_out (ds_strm s3) =? 0 then LRet need_more else LCont).

(* [comment removed for export] *)
Definition st_avail (s : deflate_state) : deflate_state * loop_out :=
  (set_lookahead (set_strstart (set_match_available s 1) (ds_strstart s + 1)) (ds_lookahead s - 1), LCont).

Definition st_decide (s4 : deflate_state) : deflate_state * loop_out :=
  if dist_cond s4 then st_bflush (fst (st_sdist s4)) (snd (st_sdist s4))
  else if negb (ds_match_available s4 =? 0) then st_slit s4
  else st_avail s4.

Definition st_srest (s1 : deflate_state) : deflate_state * loop_out :=
  st_decide (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))).

Lemma prev_st_eq : forall s,
  set_match_length (set_prev_match (set_prev_length s (ds_match_length s)) (ds_match_start (set_prev_length s (ds_match_length s)))) (MIN_MATCH - 1)
  = prev_st s.
Proof using . intros s. unfold prev_st, MIN_MATCH. dsred. reflexivity. Qed.

Lemma st_decide_eq : forall s4 : deflate_state, sdispatch s4 = st_decide s4.
Proof using .
  intros s4. unfold sdispatch, st_decide, dist_cond, st_sdist, st_slit, st_avail, st_bflush, MIN_MATCH.
  destruct (_ && _).
  - destruct (tr_tally_dist _ _ _) as [s5 b]. cbn [fst snd]. replace (3 - 1) with 2 by reflexivity.
    destruct b; [| reflexivity]. destruct (flush_block _ 0) as [s11 [bs|]]; reflexivity.
  - destruct (negb _); [| dsred; reflexivity].
    destruct (tr_tally_lit _ _) as [s5 b]. dsred. destruct (cs_avail_out _ =? 0); reflexivity.
Qed.

Lemma slow_p1_eq : forall s1, slow_p1 s1 = st_srest s1.
Proof using .
  intros s1. unfold slow_p1, st_srest, st_hash. destruct (if MIN_MATCH <=? ds_lookahead s1 then _ else _) as [s2 hh]. cbn [fst snd].
  unfold slow_p2. cbv zeta. rewrite prev_st_eq. generalize (prev_st s2); intros s3.
  rewrite st_decide_eq. unfold st_lm, sl_lm_cond, sl_filter, NIL, Z_FILTERED, TOO_FAR, MIN_MATCH. rewrite MIN_LOOKAHEAD_eq.
  destruct (negb (hh =? 0) && _ && _); [| reflexivity].
  destruct (longest_match s3 hh) as [s4 ml]. cbn [fst snd]. reflexivity.
Qed.

Lemma deflate_slow_body_eq : forall s flush,
  deflate_slow_body s flush = match snd (st_fill s flush) with
                              | Some o => (fst (st_fill s flush), o)
                              | None => st_srest (fst (st_fill s flush))
                              end.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_Mp ()) [] "##Erp%1p'2g0000S10g001Qg001og002MS11Q!s;$2mS12O2S13g004GS14Q!s1%gS15g005DS16f1O1g006bS17O2S18g008AS19f1O1Q10Q!s\'9[S1:Q15Q16f0O1Q17O2g00:9S1;f1g00:VS1<O2S1=!s?$;lS1>!sg$2f0g00<LS1?g00=fS1@O1O4!t$%Q1;!sx&g00?BS1AO2Q!s_0?`S1BO4g00A:S1Cf0O1n010!s#$20000!s41i202s1pB2120Q1Cf1!sU3S1D!uH%BTS1EQ13!t4$BnS1FQ12!sA%CPS1G!tR$FQ12!tj$CmS1Hf2f1O2S1IO3!ts+g00ECS1J!sU-Q1Hf3f2O2O3f0!u1$E`S1KQ!sK2IO3S1LO1i211xi221on10112100021012200O3i231ppB0123Q18!vT$4Q!u/$!v`%f!wj&Q!we'Q19f3O1O1S1M!wm$Q1;f2Q1<O!x|$N!u0+!sO&Q1?Q!wY4MQ1AO2S1O!sT5BO4Q1C!t4+!wS?Q1Cf3!sI3Q!w/'Q!w&0!tK$1!s7-O2S1P!uT&PQ!u-,!sU'!tN$g00G7S1Q!sx$!u>&2S1RO4S1S!sa'O!sa8Q!s\&BO2S1TO4!t-<YS1U!t`%4!ucA!sf/f3Q!s\+S1V!sQ-100S1W!yX-!y-34Q1Pf!s-&!xD04!xD%X!xD+3!xD&!u154O1Q!u|%Y!so';Q1X!xD&Z!sW:TO4S1[!sC:!uD,\!|`3]!v$@4Q!v^7100!|,%Q!|$5WO3O1!{s/112201O!{S$!v/-2O1O!#49$Q1=O2!|'9!z~-4!{T7Z!sI5!{I,!w9&^!xgA!{7=!{#$YQ!v@3S1_!xoF!wM35!xC&!x@-6!s>&O1Q!#69-!sZ2!xF$`!sC:!xF,a!u\?!ws<_!ws=g00H;S1b!v:$!vC:S!v#>Y!tC<S!tC3!#6,%2!~L$!xuB5!xR15!#4u4!xAD`Q!vL3S1c!xAV6!we&!s@:!#3~8!v4<c!v4:!uw$!wL@[!u2>`!t><[!wL;g00HUS1d!|Q+!wT'^!tP<\!tP>a!tP<\!uh;ei241bn011240102010!#>T$4!s:7Q1df2!tt,C!s3%!tx:!#53/2!|O/e!u:>V!u:<e!u:<!ty9!tr%D!tn<Hf1f0O2S1f!t]0L!tM:f!tM<g00In!ss%g00KO!s1%O6i255flushpB0125i261s!s1$6o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma hash_hi_eq : forall s1, 3 <= ds_lookahead s1 ->
  prev_st (fst (st_hash s1)) = hash_st s1 /\ snd (st_hash s1) = hash_hh s1.
Proof using .
  intros s1 H. rewrite (st_hash_hi s1 H). cbn [fst snd]. split; [| reflexivity].
  unfold prev_st, hash_st, ins_str. dsred. reflexivity.
Qed.

Lemma hash_lo_eq : forall s1, ds_lookahead s1 < 3 -> prev_st (fst (st_hash s1)) = prev_st s1 /\ snd (st_hash s1) = 0.
Proof using . intros s1 H. rewrite (st_hash_lo s1 H). split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma st_lm_false : forall s hh, sl_lm_cond s hh = false -> st_lm s hh = s.
Proof using . intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.

Lemma st_lm_true : forall s hh, sl_lm_cond s hh = true ->
  st_lm s hh = (let s1 := set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) in
                if sl_filter s1 then set_match_length s1 2 else s1).
Proof using . intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.

(* [comment removed for export] *)

Lemma sl_filter_eq : forall X ms ml,
  sl_filter (set_match_length (set_match_start X ms) ml)
  = ((ml <=? 5) && ((ds_strategy X =? 1) || ((ml =? 3) && (4096 <? wrap32 (ds_strstart X - ms)))))%bool.
Proof using . intros. unfold sl_filter. dsred. reflexivity. Qed.

Lemma sl_lm_cond_0 : forall s, sl_lm_cond s 0 = false.
Proof using . reflexivity. Qed.

(* [comment removed for export] *)
Lemma wrap16_wrap32 : forall x, wrap16 (wrap32 x) = x mod 65536.
Proof using .
  intros x. rewrite wrap16_mod', wrap32_mod. change 65536 with (2 ^ 16). apply mod_pow2_le. lia.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac leaf_eq :=
  first [ lazymatch goal with |- ?a = ?b => constr_eq a b; reflexivity end
        | lazymatch goal with |- ?a = ?b => lazymatch type of a with Z => lia end end
        | progress f_equal; leaf_eq ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Lemma tdist_D16 : forall a b, wrap16 (wrap16 (wrap32 (a - 1 - b)) - 1) = (a - b + -2) mod 2 ^ 16.
Proof using .
  intros a b. rewrite wrap16_wrap32, wrap16_mod'. change 65536 with (2 ^ 16).
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma sdist_tally_eq : forall X, 3 <= ds_prev_length X <= 258 ->
  set_prev_length
    (set_lookahead (fst (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)))
                   (ds_lookahead X + 1 - ds_prev_length X))
    (ds_prev_length X - 2)
  = dist_st X
  /\ snd (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof using .
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_Mp ()) [] "#$nyp%1p%2p%3p%4p%5p'2p'3g0000S10g00M6S11g00MQS12g00MmS13g00NKS14g00O0S15O1O1S16g00OUS17f0O1O2Q12Q!s2%Q!sX$Q5S18Q14Q18!s%4!sh$O1S19O1S1:!s2%;!s;'<O2O2S1=g001oS1>g001QS1?g00QZS1@g00R:S1Ag00RWS1Bg00S4S1Cf1O1g00TQS1Df1O1O2g00V0!t@,S1E!s:%NS1FQ13!s@/G!s6$:O1O2S1HO2S1IQ1?Q!v'$BTS1JQ!v>$VkS1Kg00XLS1Lg00YkS1Mg00[MS1Ng00\oS1Og00^MS1PQ1OQ!s+'f2g00_nS1QQ!u@$aAS1Rf2O1Q!u?$baS1Sf2!u7$dAS1Tf2!tY%Ug00e^S1Vg00foS1Wg00hAS1XQ1B!s%$C!sk%3!u@%2Q1D!sa%!uM%YO1O4S1ZO2S1[Q1AQ1TQ1[!sW/O2S1\Q!te$Q1RQ1\!ta$Q1S!s1&T!s-$O2Q!tQ$iSS1]Q1Y!sf$!x+$^O2O1S1_O4O2S1`!t2'`!t23a!t2-a!t2,a!t2&a!t2&!s%$BQ17!uM%6!t+%bO1S1c!t1%d!t1'd!t13eQ!v|'j3S1fQ1eO1S1g!sV$Ag00kTS1h!sG%lgS1iQ1bO3S1j!xy'8Q1;O1S1k!vZ%lO2!t-,S1mQ1W!sq$h!u=$gQ1mO3!tO-1!tm%n!tS+nFS1oQ1nO1S1pg00ogS1q!|/%!so/pQ!s<%!ss7r!v&$Ag005DS1s!xY37!y<'tO2!vT/GO2S1uO2Q1MQ1KQ1LQ1NQ!zN1Q1Of2!vh%!s|1O2Q!yE%v!sD/G!s?%!x0+v!x0&U!t]/!xr&w!s_/6O2S1x!sb0w!sb,GO2Q!xF%!sF'f!{z&Q!w]&4Q!wU'yO2S1z!vZ1!sT&z!vZ5Q!v2%u!t$,o!sR%qQ1@!sh$!|J,!|@&Q1EO2Q1H!z1%{!t81!sd&{!t85O3Q1Jg004GS1|g00:9S1}!z_$rO1g011?S1~!s3$O2Q1}Q1xQ1~!}Z&3O2i201zpB0120Q10Q1=Q11Q1J!s2$!x%%M!x+$O!x/2f1!vq+f1!vQ&S!s0%T!#5T$S20!|\$WQ!#34-1!yY1!#6$%O1S21O1S2!uK$S23O2S24!|x&24!y71S25!x=,25!tK'!s1&T!s-$O!~'%]Q22Q!#3&%26!y6$27!s}'7!s}38!s}-8!s},8!s}&8O!#3&21!yy'29O1S2:O1S2;!t4%<!t4'<!t43=!z&+Q2=O1S2>!sQ$!xY+iQ2:O3S2?Q!~a22@!y&02>Q2@!}l62A!z1+Q2AO1S2B!z5$IO1S2C!si1BQ2C!si7D!~W%Q1s!ww37!xK'!zk$!u|,GO2S2FO!~RC!vs%T!s|1O2Q!x`%G!sD/!~R22G!wX%20!t]-!xB'H!s_/!wW$I!sb0H!sb,GO2Q!wk%!~R,!{#&2?Q!~E$2J!~E31O1Q2J!~E6!u}$!un%!~E'!sR$C!}u3!s<%!w27K!}x$Q1|!}T$TQ2DO1Q1~!s-$!}i%2IQ1~!w>'L!}l%13HplpB1121f1Q1?g012[S2M!t=$!s%@!sJ%2MQ!sSG!s%;!se%!s%/!sA2!s2+!sn@g013jS2Ng00BnS2OQ2NO1Q!s-:g0157!s^$1Q12Q16Q17g016PS2Pfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsO1S2QO2Q12Q2QQ!#Dz$Q1>!u+$@Q1BfV!z^&RQ1FQ1GQ1^O2S2SO2!sI$JQ1?f0Q1BfW!sN&TO3!#7D$g0181Q2RQ2Sg018TS2Ug0190S2V!vg%9LS2Wg019lS2X!vL$:XS2YQ!s3&;8S2ZQ1?f!y\$[g01;VS2\Q1?!sE$<4g01<XS2]!s8'=CS2^g01=bS2_Q2_g01>BS2`g01>bS2aQ!sQ&Q2^Q!sG$Q!sB$?FS2b!sB;jS2c!t|%@US2d!uj$!u]$eg01A8S2fg01A_S2g!sA$5O2S2hO4g01BBS2iO7Q!t&9Q!s}$Q2hQ2fQ!s~&<O2O4Q2iO7O7g00GYQ2_O1Q!u/9!s~Bd!#B1$?BS2jO2Q!tu$Bb!tA'eO3S2k!t;&!spBkg01CEg01Cl!t$+!#6<%lg01DOQ19O1O3!u1+O8g01Dm!sz,`O2S2mg01EOf0f2g00H;S2nQ1|g01FAS2oO2!#3W$g01Faf0f2O2Q2oO3dg01G!~\%jf!t2$S2pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zS$5!}D/f0!{^$f0!{]+!s?$2jQ1Bf!#7=&qO2g01GlQ2qQ2SO2O2pB1000pB1125f0fXf2O2i267__arith!tD$6i27;liafast_de!th%7O3Q1VQ2RO1S2rg01HH!s3$O6!|V%Q2rQ2RO3!}5&2T!t{'JQ10Q2Pfu!#7Z&!s+,ftQ1AfCfBO2S2s!#@M1f[!#7c+f]!#LQ%2t!#@@$u!s_$Q1AfB!#=I-vO!#?o't!#?o'wO4S2x!sW'Q2v!sX/yO2S2zQ1Vf0O1O4fs!#51T!#=S$fY!t}-XO2S2{Q1BfX!z+&|!#5S-!ut&Q!#?p1f0O3S2}!#?o3~!#:|-fQQ2~!#:w2fP!sy&O!#Fq-f[f]O!#Fg030!sr0OQ30!sr3S31!#7=:!v]$y!ti-32!#7N@Os!xh5!x&$Q2s!#?>-wO4S33!s>'GO2S34!wZa2{Q!w:=2}!#?`$35!vx235!vx6!v-@fB!|y%36!v$C!#?^-32fA!#?S$36fAO2O3S37O2!#J7&!|PB2xQ2zf0!v8w!#G>-!z|%6!tl%8!zT339!vZ39!vZQ!yRQ33Q34!ujy38!x|&:!uH3:!uHR!xrG!xV,g01IT!xL,t!#5v5s!yx$fAO2S3;!#5v2Z!#3w,\!#5v%3<!}y%=!zY&AfA!wz/>!#5v'3<!#5v&3?O4!sT'Q3>!sU/@O2Q2TO4!#CuV!#5l%X!ts-WO2S3A!#BM%!~C$B!#D?-!uj&P!zF32TO3S3C!z?4D!wu0PQ3D!wu4O!sz&N!#5m/Zf\!#5m2E!sr0NQ3E!#5m4F!#F&:!vW$@!ti/G!#F;@!{A%!x_1!wy$Q3;!#5m,!w`&!s;$G!wQ_3AQ!w1=3C!{e&H!vn3H!vn6!u|@fA!#5c%I!uvC!#5c/Gf@!#5c%If@O2O3Q2UQ2VQ1?Q2WQ2XO1Q!#H#%Q2[Q!#Gk%!#D#?g01IoS3!#?~$h!#C}&yO2O3g01JRS3KQ!sD%!sJ3l!tN%!s3%!x?,L!#DQ'Q2mQ2!#AI$2!#C9$!#C0$!#C$,!sy$1Af0!tA$!{5%f0!z~2O3!#Bc&!#6p/Y!v`&MO3S3NO1!#Bo$!#B`$!t$&3H!{Q$g01K9S3O!s9$:!tG'0Q2Pfv!#3Q5uQ1AfDfCO2S3P!#3Q2\!}\-^!#3Q&Q!{]%R!s_$!#Au%!v0,SO2S3T!#3T&Q!#3T'U!#3T$D!yq$S!sX/VO2S3WQ3MO4ft!#7mT!#3W%!#5L-YO2S3X!vU&GO2S3!#Pt/!up&Rf!#A'0Rf!#A&3!{x/!#3/,\f^!#3/2Z!|33Z!#3/4[!#R7:!v2$V!v2/\!#RH@!#3/$!x=1!wW$Q3P!sm/]Q!w>&!s>$!v$$^!w/]3XQ!vg9!t/$N!#35%_!vs1Q3_!vt6!v&@fC!{S&`!u|C!#TD&!~w,!~z5g01KU!s>$ZQ1?f2O2f1g01L3Q1?!w^%a!#3BG!~w4!#R{$8!w3+bO3S3cQ2lO3Q!#3N'2h!s^03bQ3LO3S3d!s-$!#3DIi284__x!#>^$8!u]&!#3U&Q1Af0f!tP$e!#jj%Af0!s?&!#`m,S3f!wM-!#3n'!s+$8f0fDfEO2!#3]64Q2zO3Q!#3X%^Q!#3X-w!#3X5vQ1AfEfDO2S3g!#3X2]!}]-_!#3X&h!wN%i!s_$!#3+%!u,,jO2S3k!#3X&h!#3X'lO4!#ZC$Z!yE&mO4fu!{@U!#3G%!#Pe-ZO2S3n!t&&!|E$o!#]?-!u_&SQ!#?u-3mO3!{i&p!{i0SQ3p!~k5q!#EC-!#3b,]f_!#3b2r!#EV2r!su5s!#^u:!xw%Q3j!sX,!v{/t!#_;@!#3o$!xT1!wn$Q3g!sm/uQ3l!#3o%g!zC%!wT\3nQ!w42!vJ$!uX@fD!xq&v!uEC!#38FQ!~pRc!~&$!~R1d!~9J!~193e!wt/Af0Q3f!}i6EfF!}i9]Q3T!}i,u!}i0x!}i6wQ1AfFfEO2S3w!}i3^!|#-`!}i'x!z5%yf0!}O'x!}O+z!xx&w!|J&{!#ZT%!wh$|O4fv!y/U!}[&!#?w-[O2S3}!t&&!t7$~!#gv-!uQ&T!}[1|!}['4!#>;0TQ4!#X@441!#;&-!}[-^f`!}[242!#;=142!su53!#iT:!}[&!#5U$!}]644!s3/5!#j%@!}j%!xU13y!wX'!t++!wm$3{Q!wX\3}Q!w82!vN$!u\@fE!xu%46!u:C!}_5!#IjY!#=H,eO3S47Q!#I[1!}k,!}|$LO3S48!s-&9!#ITW!uX$:!xC,0!xC9!#O:,S4<!#Io+fF!#IV8vQ3t!~4+46!~40y!~46xQ1AfGfFO2S4=!~43_!|X-a!~4&4>O1!}r%4=!u%/!~?$4>!~?&!sH,GO2!#JD%!uh$?O4S4@fw!ydU!~<&!#>[-\O2S4!#H<$!~<%4B!#s6-!uY&U!~<04?!~<+!#xH/fUQ4!#xC3S4D!#=`-!~<-_fa!~<3!#U^0SQ4!#U^44F!#tl;0!#tl@!}g%yQ!vZZ4AQ!v:2!uP$!t^=Q1AfF!wz$!tfCS4G!}>w!#GH%48!|lXGO2Q4;!|=-G!|=8!#3s$!sS$4O3Q2nQ10Q4GO2i291H!sQ$9Q45f0O!s^%9Q3k!s3/W!s3/9!s3-2nQ1?!#WA$J!s0$f@!#WAeQ49!v2$7!v2R4<Q4:!v'-D!#3B82Q36!#YS%?Q3\Q3`!s4'fCfCO3g01LQS4H!#t^$LoS4Ig01MNS4JQ!s%$!#:88!#4p-KfDO2Q4I!sS&!~q$LfDO2S4MQ4Mg01MmS4N!u1$|i2:1y!u'$:Q1|!s:%!s5%f0fEO1i2;1f!ub$;!sy$KO1S4O!s1$LO1S4PQ4H!s\/Q4O!s%$PQ!t0&!sA,i2<1x!s1$<S4Q!s[1Qf0Q!uX+F!uXAO1!t^-IQ2nQ4QQ4IO2O6!tC5!u'%Q4Lf1O6O6!sI,|Q4PfDfD!y]&DO2O6O6i2=2H0!t-$=!s+$9f0!x7&!s0-O4Q1VQ2TO1S4Rf0O6Q!s,%i2>2E8!sJ$>!$8GIQ2P!#jPV!$'5tOsS4!#BC%Q1RQ4S!$7X'!s1%T!s-$S4TO2S4UQ!$:%3!sE&!#Y4,Q1D!s;&W!#:v&X!#7H$YO2S4Z!t,$TQ4Z!$7y14[!tU-[!tU,[!tU&[!#;S-X!#Fl&4\O4O2S4]!s}']!s}3^!s}-^!s},^!s}&^!s}+!$:-%!u3&_!#pr$1S4`O1S4a!t5%b!t5'b!t53c!t5'fQ4cO1S4d!#?g&!#;e'`O3S4e!#jO24f!#:{-Q4dQ4f!#:|2O2S4g!t/'oQ4gO1S4h!$A>/4VQ4W!#;~2i!t%1hQ4i!t%7j!#>?$Q1s!xd&!x:+4_O2S4kO2!t1$_!#>I%!u7$!$:@>Q4SQ1AQ4T!vB/Q!xo%m!s@'!$:914m!wc%4!$Ee-!xM'n!s['6O2S4o!s^0n!s^,GO2Q!wq%!wT-!x=$p!sI$e!#@,%q!v61pQ4q!v65Q!un$!uc%!w@+!ss$rQ!vx3r!vx8O!$:204j!$:2$4j!z2%}Q4o!s6$S!sY$3O2epB0121i2?7ds_slid!s7$?i2@!s7$trm!s7$@i2ABds_pending_buf_blk!sB$Ai2B;ds_head!s;+Bi2C;ds_prev!s;+Ci2D=ds_window!s=+Di2E;ds_sel!s|,Ei2F=ds_high_water!s=$Fi2G;ds_bi_va!t}'Gi2H9!s;%bu!#9<$Hi2I9ds_insert!s9$Ii2J:ds_matches!s:$Ji2K=!u_$atic_len!s=$Ki2L:ds_opt!s:+Li2M:ds_sym_en!tG%Mi2N;!s:&nex!t6%Ni2O>ds_lit_bufsiz!w+%Oi2P8ds_depth!s8$Pi2Q!vX&p_max!s;$Qi2R!s;+!tK'Ri2S7!s;&!s7$Si2T!u~$l_coun!tH%Ti2U>!s;%max_cod!tH%Ui2V=ds_d!s=1Vi2W=ds_!sT2Wi2X=!sl%tree_dl!s=$Xi2Y!s=/fc!s=$Yi2Z?ds_dyn_d!sV/Zi2[!s?1!sX&[i2\!s?'l!sX/\i2]!s?1!sX&]i2^=ds_nice!x,%!s=$^i2_=ds_good!s=-_i2`!w[$trategy!s;$`i2a8ds_leve!t<%ai2bA!x}$x_lazy!sh-bi2cC!sA&chain_leng!w{&ci2d>!{@'!s>-di2e<ds_lookahea!y8%ei2f>!z3'_sta!zK&fi2g!ts&!s;,gi2hB!sS+availabl!w\%hi2i=!tE'!ty,ii2j?!sY+!t]-ji2k!xz%ock!tG-ki2l!|f$ash_shif!s=%li2m<!s='mas!};%mi2n!s<+bit!|C%ni2o!s<+!{E+oi2p8!}$%_!tQ%pi2q!zs&!v'%qi2r7!u:&!s7$ri2s>!~o,!sr+si2t9!s>+!s9$ti2u!s9$!tl,ui2v!s9%!ti+vi2w!s9%!sr+wi2x!{L$ast_flus!tk%xi2y9ds_metho!tm%yi2z:ds_gzinde!}D%zi2{9!s:$!u<+{i2|7ds_wr!}B&|i2}:!#5s+!s:$}i2~>!#6/,ou!w-%~i30C!#6G1!ty'30i31>!sC1!s>$1i329!#4T%u!u_$32!$Ga~!$GaNi331dn011330101s113213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?!$_['BQ2!#J5/S4sg01NJ!$Xg'!$X]&6!#H[1g00ECS4t!s7$|g00;l!s1'1ObS4uQ4uQ2=g01Q?S4!#x,%g01RZS4wQ2=Q4vO2S4xQ!$VB1!s8$!#><33S4yg01T3S4z!#?#%4wQ4yQ4zO2S4{Q1qQ4sO1S4|!st1{Q4|!st7}!#?,&}!#?,%}!sD$4S4~O3!$SJ,!$Rj+g00CPS5!$]&$|Q!sN%LO3O2S51eQ51e!#Ku2!v;,1UNf1Q21Q29O3S52!t1/g01Vf!w'$!#@o&!t2+!sO%L!#@[-341X!|3$4o").
Qed.

(* [comment removed for export] *)
Lemma deflate_slow_insert_step : forall n s mi,
  deflate_slow_insert (S n) s mi = (let s' := insl_st s mi in if negb (ds_prev_length s' =? 0) then deflate_slow_insert n s' mi else s').
Proof.
  intros n s mi. rewrite DeflSlowModel.deflate_slow_insert_step. unfold sistep, insl_st. dsred.
  destruct (ds_strstart s + 1 <=? mi); [rewrite ins_str_eq; cbn [fst]; unfold ins_str; dsred|]; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sdist_eq : forall X,
  3 <= ds_prev_length X <= 258 -> ds_prev_length X - 1 <= ds_lookahead X -> ds_lookahead X < 2 ^ 31 -> 3 <= ds_strstart X + ds_lookahead X -> ds_strstart X + ds_lookahead X < 2 ^ 32 ->
  fst (st_sdist X) = exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist_st X) (ds_strstart X + ds_lookahead X - 3))
  /\ snd (st_sdist X) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof using .
  intros X Hpl3 Hpl Hlk Hsl Hsl2. unfold st_sdist.
  destruct (sdist_tally_eq X Hpl3) as [E1 E2].
  destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET. cbn [fst snd] in E1, E2 |- *. subst b. split; [| reflexivity].
  assert (V : ds_lookahead s1 = ds_lookahead X /\ ds_prev_length s1 = ds_prev_length X /\ ds_strstart s1 = ds_strstart X).
  { pose proof (stally_core_keeps X ltac:(lia)) as K. unfold stally_core, MIN_MATCH in K. rewrite ET in K. cbn [fst] in K.
    destruct K as (_ & _ & K1 & K2 & K3 & _). repeat split; assumption. }
  destruct V as (Vl & Vp & Vs).
  replace (wrap32 (ds_strstart X + ds_lookahead X - 3)) with (ds_strstart X + ds_lookahead X - 3)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  assert (ED : set_prev_length (set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1)))) (ds_prev_length (set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1)))) - 2) = dist_st X).
  { rewrite <- E1. dsred. rewrite Vl, Vp. rewrite wrap32_mod, Z.mod_small by lia. f_equal. f_equal. lia. }
  rewrite ED. replace (ds_prev_length (dist_st X)) with (ds_prev_length X - 2) by (unfold dist_st; dsred; lia).
  generalize (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist_st X) (ds_strstart X + ds_lookahead X - 3)); intros U.
  unfold exit_st. dsred. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma slit_tally_eq : forall X,
  fst (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = slit1 X
  /\ snd (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof using .
  intros X. unfold tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  split; [| dsred; f_equal; lia].
  unfold slit1. cbv zeta. dsred.
  replace (ds_sym_next X + 1 + 1) with (ds_sym_next X + 2) by lia.
  replace (ds_sym_next X + 2 + 1) with (ds_sym_next X + 3) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 1)) with (ds_lit_bufsize X + ds_sym_next X + 1) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 2)) with (ds_lit_bufsize X + ds_sym_next X + 2) by lia.
  reflexivity.
Qed.

Lemma st_slit_eq : forall X,
  st_slit X = (let s2 := if Z.eqb (ds_sym_next X + 3) (ds_sym_end X) then flush_block_only (slit1 X) 0 else slit1 X in
               (ltail_st s2, if cs_avail_out (ds_strm (ltail_st s2)) =? 0 then LRet need_more else LCont)).
Proof using .
  intros X. unfold st_slit. destruct (slit_tally_eq X) as [E1 E2].
  destruct (tr_tally_lit X _) as [s1 b]. cbn [fst snd] in E1, E2. subst s1 b. cbv zeta. unfold ltail_st.
  reflexivity.
Qed.

(* [comment removed for export] *)
Lemma st_avail_eq : forall X, st_avail X = (avail0_st X, LCont).
Proof using . intros X. unfold st_avail, avail0_st. dsred. reflexivity. Qed.

(* [comment removed for export] *)
Lemma break2_tail : forall X, break2_st X = tail_st X.
Proof using .
  intros X. unfold break2_st, tail_st, MIN_MATCH. replace (3 - 1) with 2 by reflexivity. reflexivity.
Qed.

Lemma deflate_slow_eq : forall s flush,
  deflate_slow s flush
  = match snd (deflate_slow_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_slow_loop (lz_fuel s) s flush), bs)
    | None =>
        let s1 := fst (deflate_slow_loop (lz_fuel s) s flush) in
        let s2 := if negb (ds_match_available s1 =? 0) then break1_st s1 else s1 in
        deflate_tail (tail_st s2) flush
    end.
Proof using .
  intros s flush. unfold deflate_slow, tail_st. destruct (deflate_slow_loop _ _ _) as [s1 [bs|]]; [reflexivity|]. cbn [fst snd].
  destruct (negb _); [| reflexivity].
  destruct (slit_tally_eq s1) as [E1 _]. destruct (tr_tally_lit s1 _) as [s' b]. cbn [fst] in E1. subst s'.
  unfold break1_st. reflexivity.
Qed.

Lemma sloop_step : forall f s flush,
  deflate_slow_loop (S f) s flush
  = match snd (deflate_slow_body s flush) with
    | LCont => deflate_slow_loop f (fst (deflate_slow_body s flush)) flush
    | LBreak => (fst (deflate_slow_body s flush), None)
    | LRet bs => (fst (deflate_slow_body s flush), Some bs)
    end.
Proof using . intros f s flush. cbn [deflate_slow_loop]. destruct (deflate_slow_body s flush) as [s' o]. reflexivity. Qed.

Definition st_sbody (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (st_fill s flush) with Some o => (fst (st_fill s flush), o) | None => st_srest (fst (st_fill s flush)) end.

Lemma st_sbody_eq : forall s flush, deflate_slow_body s flush = st_sbody s flush.
Proof using . intros. rewrite deflate_slow_body_eq. reflexivity. Qed.

Lemma sloop_step' : forall f s flush,
  deflate_slow_loop (S f) s flush
  = match snd (st_sbody s flush) with
    | LCont => deflate_slow_loop f (fst (st_sbody s flush)) flush
    | LBreak => (fst (st_sbody s flush), None)
    | LRet bs => (fst (st_sbody s flush), Some bs)
    end.
Proof using . intros. rewrite sloop_step, st_sbody_eq. reflexivity. Qed.

Lemma st_srest_hi : forall s1, 3 <= ds_lookahead s1 -> st_srest s1 = st_decide (st_lm (hash_st s1) (hash_hh s1)).
Proof using . intros s1 H. unfold st_srest. destruct (hash_hi_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

Lemma st_srest_lo : forall s1, ds_lookahead s1 < 3 -> st_srest s1 = st_decide (st_lm (prev_st s1) 0).
Proof using . intros s1 H. unfold st_srest. destruct (hash_lo_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.

Lemma flush_block_fst : forall s last, fst (flush_block s last) = flush_block_only s last.
Proof using . intros s last. unfold flush_block. destruct (_ =? 0); reflexivity. Qed.

Lemma flush_block_snd : forall s last,
  snd (flush_block s last)
  = (if cs_avail_out (ds_strm (fst (flush_block s last))) =? 0
     then Some (if negb (last =? 0) then finish_started else need_more) else None).
Proof using .
  intros s last. unfold flush_block. cbv zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only s last)) =? 0) eqn:E; cbn [fst snd]; rewrite E; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma flush_block_only_eq : forall X last,
  flush_block_only X last
  = (let s1 := tr_flush_bits (set_block_start (tr_flush_block X
        (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None)
        (wrap64 (ds_strstart X - ds_block_start X)) last)
        (ds_strstart (tr_flush_block X (if 0 <=? ds_block_start X then Some (wrap32 (ds_block_start X)) else None)
        (wrap64 (ds_strstart X - ds_block_start X)) last))) in
     if fp_len s1 =? 0 then s1 else fp_tail s1 (fp_len s1)).
Proof.
  intros X last. unfold flush_block_only. cbv zeta. rewrite DeflM.flush_pending_eq. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition flush_ok6p (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (s : deflate_state) (last : Z) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  let buf := if Z.leb 0 (ds_block_start s) then Some (wrap32 (ds_block_start s)) else None in
  let len := wrap64 (ds_strstart s - ds_block_start s) in
  FBSAFE s buf len last /\ BINV PBL s /\ 0 <= ds_strstart s - ds_block_start s < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start s /\ 0 <= ds_strstart s <= 2 * ds_w_size s /\ ds_strstart s < 2 ^ 31
  /\ (forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256)
  /\ let s8 := tr_flush_block s buf len last in
     0 <= ds_strstart s8 <= 2 * ds_w_size s
     /\ let s9 := set_block_start s8 (ds_strstart s8) in
        BINV PBL s9 /\ ds_pending (tr_flush_bits s9) <= PBL
        /\ let s10 := tr_flush_bits s9 in
           0 <= ds_pending s10 < 2 ^ 31 /\ 0 <= ds_pending_out s10 /\ ds_pending_out s10 + fp_len s10 <= PBL
           /\ 0 <= cs_total_out (ds_strm s10) < 2 ^ 64.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record strip_inv (s : deflate_state) : Prop := {
  si_str : 0 <= ds_strstart s;
  si_sl : ds_strstart s + ds_lookahead s <= 2 * ds_w_size s;
  si_look : 0 <= ds_lookahead s;
  si_ih : 0 <= ds_ins_h s < 2 ^ 31;
  si_hm : ds_hash_mask s = ds_hash_size s - 1;
  si_wm : ds_w_mask s = ds_w_size s - 1;
  si_hs : 0 <= ds_hash_shift s < 32;
  si_ml : 0 <= ds_match_length s <= 258;
  si_ms : 0 <= ds_match_start s < 2 ^ 32;
  si_pl : 0 <= ds_prev_length s <= 258;
  si_pm : 0 <= ds_prev_match s < 2 ^ 32;
  si_ma : 0 <= ds_match_available s <= 1;
  si_strat : 0 <= ds_strategy s <= 4;
  si_lazy : 0 <= ds_max_lazy_match s < 2 ^ 31;
  si_sn : 0 <= ds_sym_next s /\ ds_sym_next s + 3 <= 3 * ds_lit_bufsize s;
  si_se : 0 <= ds_sym_end s < 2 ^ 18;
  si_wb : forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256;
  si_hb : forall j, 0 <= j < ds_hash_size s -> 0 <= arr_get (ds_head s) j < 65536;
  si_pb : forall j, 0 <= j < ds_w_size s -> 0 <= arr_get (ds_prev s) j < 65536;
  si_lh : arr_len (ds_head s) = ds_hash_size s;
  si_lfc : forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536;
  si_dfc : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536 }.

(* [comment removed for export] *)
Definition lm_ok6p (s : deflate_state) (cur : Z) : Prop :=
  (forall i, 0 <= i < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ 0 <= ds_strstart s /\ ds_strstart s + 258 < 2 * ds_w_size s /\ ds_w_mask s = ds_w_size s - 1
  /\ 0 <= ds_prev_length s <= 258 /\ 0 <= ds_nice_match s <= 258 /\ 0 <= ds_lookahead s < 2 ^ 31
  /\ 0 <= ds_good_match s < 2 ^ 31 /\ 0 <= ds_max_chain_length s < 2 ^ 31
  /\ 0 <= (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)
  /\ 1 <= cur < 2 ^ 31 /\ Forall (fun c => 0 <= c < ds_strstart s) (lm_visited s cur)
  /\ 0 <= snd (longest_match s cur) <= 258.

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6p FBSAFE).

  (* [comment removed for export] *)
  Definition sdist_ok (s4 : deflate_state) : Prop :=
    ds_prev_length s4 - 1 <= ds_lookahead s4 /\ 3 <= ds_strstart s4 + ds_lookahead s4 /\ sdist_D s4 < 32768
    /\ (snd (st_sdist s4) = true -> flush_ok (fst (st_sdist s4)) 0).

  (* [comment removed for export] *)
  Definition slit_ok6p (s4 : deflate_state) : Prop :=
    1 <= ds_strstart s4
    /\ (Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) = true -> flush_ok (slit1 s4) 0)
    /\ let s2 := if Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) then flush_block_only (slit1 s4) 0 else slit1 s4 in
       0 <= ds_strstart s2 /\ 1 <= ds_lookahead s2 /\ ds_strstart s2 + ds_lookahead s2 <= 2 * ws.

  (* [comment removed for export] *)
  Definition sdec_ok (s4 : deflate_state) : Prop :=
    strip_inv s4 /\ 1 <= ds_lookahead s4 <= 2 * ws
    /\ if dist_cond s4 then sdist_ok s4
       else if negb (ds_match_available s4 =? 0) then slit_ok6p s4 else True.

  (* [comment removed for export] *)
  Definition shash_ok (s1 : deflate_state) : Prop :=
    strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
    /\ (sl_lm_cond (prev_st (fst (st_hash s1))) (snd (st_hash s1)) = true -> lm_ok6p (prev_st (fst (st_hash s1))) (snd (st_hash s1)))
    /\ sdec_ok (st_lm (prev_st (fst (st_hash s1))) (snd (st_hash s1))).

  Definition strip_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s < MIN_LOOKAHEAD -> fw_wf ws hs s /\ rb_wrap (ds_wrap s))
    /\ 0 <= ds_lookahead (fst (st_fill s flush)) <= 2 * ws
    /\ (snd (st_fill s flush) = None -> shash_ok (fst (st_fill s flush))).

  Fixpoint sloop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
    match fuel with
    | O => False
    | S f => strip_ok s flush
             /\ match snd (st_sbody s flush) with
                | LCont => sloop_ok f (fst (st_sbody s flush)) flush
                | _ => True
                end
    end.

  Lemma sloop_ok_S : forall f s flush,
    sloop_ok (S f) s flush
    = (strip_ok s flush /\ match snd (st_sbody s flush) with LCont => sloop_ok f (fst (st_sbody s flush)) flush | _ => True end).
  Proof using . reflexivity. Qed.

  (* [comment removed for export] *)
  Definition stail_ok (s : deflate_state) (flush : Z) : Prop :=
    strip_inv s /\ 0 <= ds_strstart s <= 2 * ws
    /\ (ds_match_available s <> 0 -> 1 <= ds_strstart s)
    /\ let s2 := if negb (ds_match_available s =? 0) then break1_st s else s in
       0 <= ds_strstart s2 < 2 ^ 31 /\ - 2 ^ 63 <= ds_block_start s2 < 2 ^ 63 /\ 0 <= ds_sym_next s2 < 2 ^ 31
       /\ (flush = Z_FINISH -> flush_ok (tail_st s2) 1)
       /\ (flush <> Z_FINISH -> ds_sym_next s2 <> 0 -> flush_ok (tail_st s2) 0).
End P.

(* [comment removed for export] *)
Definition slow_safe6p (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  sloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_slow_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => stail_ok FBSAFE (ds_w_size ds) (fst (deflate_slow_loop (lz_fuel ds) ds flush)) flush
     end.

(* [comment removed for export] *)
Lemma shash_ok_hi : forall FBSAFE ws s1, shash_ok FBSAFE ws s1 -> 3 <= ds_lookahead s1 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (hash_st s1) (hash_hh s1) = true -> lm_ok6p (hash_st s1) (hash_hh s1))
  /\ sdec_ok FBSAFE ws (st_lm (hash_st s1) (hash_hh s1)).
Proof using .
  intros FBSAFE ws s1 (A & B & C & D) Hl. destruct (hash_hi_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.

Lemma shash_ok_lo : forall FBSAFE ws s1, shash_ok FBSAFE ws s1 -> ds_lookahead s1 < 3 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (prev_st s1) 0 = true -> lm_ok6p (prev_st s1) 0)
  /\ sdec_ok FBSAFE ws (st_lm (prev_st s1) 0).
Proof using .
  intros FBSAFE ws s1 (A & B & C & D) Hl. destruct (hash_lo_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.
End FXG.
