(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel DeflFastModel DeflSlowModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_M_free () := KReplay.lz_vm "##v#I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u8l:!u8&Blk8loop_out!u1/!tM3bool00C56Stdlib6ZArith6BinInt1Z3ltbC!v|x<ds_lookahead!t1y=MIN_LOOKAHEAD!t2l9!t2&Lz;fill_windowC!w%<andb!w#=eq!w#m6ZIface:Z_NO_FLUSHK!z6A1K!z6~t03K!w:vblock!}J&1K!}J?!uT~out02!w~l=DeflSlowModel7slow_p1I!#3X62eq!~,>6option!#4<3!sH,3sn!||]3D6S@!tz'6_M_free3FXG7st_fill!tE=fst!tEu8st_srestK!v/C1!sHD2K!w5;1!u/u:!xQ&_eqC!zbvA!#:X'low_body!zizD!t74_eq!zv83and!#9^=2le!~%@2!sD=8positiv!~l@!sK,3!#9bx>ds_prev_length!tXG2!v+<6modulo!#9'<add!sC=su!#=Iy;ds_strstart!#=Hy!vd'match!y$@3!uw=pow!tmy?set!xT/!u{zset!#AQ~tate@set_dyn_dtree_fc!t5~dyn_l!t5~te<set_sym_next!xi~pending_buf!#C:r7arr_set!#4L}!u3v!t34lit_bufsize!#42}!xXs!wJ&5wrap8!s|s6wrap16!s}x3!#9:=shiftr!{tzds!~5y!{t/g!{t{=!#7d$_code_a!v@~!#6^~!t4$6d!u;$!t'y:!|y&end!xNs3ar!zXm4Prog3blk!#[Mx5cstrm00K!zJy!#\S01!~-<9mod_small!sI<>pow_pos_nonneg!#H;=t!#Hr74True!#Hs=:pow!t&&!#VV<list01I4!sj&9micromega:ZM!s1';!t#%!vc$!#]3>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!t[I5!spE7!#J|=N02!xX<8B!vZ&!sH6!{I-CZ!sT$Checker_sound!uu=bool01!sxA=!sx0!sR6!{]&4findC9!#4[Y2E19BitsModel:wrap8_mod'K!#U';!w|F3!w|I1!#jb76!#jb$!~d@3!sD@1!#kb;transC5!xw+!xo&6IntDef!#et%!sE>add!t&87f_equal!#;&[!#\$;9tdist_D!#E#m!#H-0set_!#@B%!#;8x7!t+$id!#_>]!t-F!u4~!u4%!#f|l5Trees=tr_tally_dist!}v\!yO25!yO$7!yJ$st".
(*         (E16 raw deflate,           ;             's               (a)): strip_ok's fill conjunct asks rb_wrap (wrap 0
   or 1), not wrap 1, so the D6U slow walk covers raw streams; the D6S walk's own read_buf has the raw path too
   (FillWin6B.rb_tail0). *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(*         efl cut: a copy of the image-free definitions of                   that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Definition tail_st (s : deflate_state) : deflate_state :=
  set_insert s (if Z.ltb (ds_strstart s) (MIN_MATCH - 1) then ds_strstart s else MIN_MATCH - 1).
Lemma MIN_LOOKAHEAD_eq : MIN_LOOKAHEAD = 262.
Proof. reflexivity. Qed.
Lemma st_fill_hi : forall s flush, 262 <= ds_lookahead s -> st_fill s flush = (s, None).
Proof.
  intros s flush H. unfold st_fill. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [lia | reflexivity].
Qed.
Definition fill_out (s1 : deflate_state) (flush : Z) : option loop_out :=
  if Z.ltb (ds_lookahead s1) 262 && Z.eqb flush 0 then Some (LRet need_more)
  else if Z.eqb (ds_lookahead s1) 0 then Some LBreak else None.
Lemma st_fill_lo : forall s flush, ds_lookahead s < 262 ->
  st_fill s flush = (fill_window s, fill_out (fill_window s) flush).
Proof.
  intros s flush H. unfold st_fill, fill_out, Z_NO_FLUSH. rewrite MIN_LOOKAHEAD_eq.
  destruct (Z.ltb_spec (ds_lookahead s) 262); [| lia].
  destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity.
Qed.
Definition hash_hh (s1 : deflate_state) : Z :=
  arr_get (ds_head s1) (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2))).
Lemma st_hash_hi : forall s1, 3 <= ds_lookahead s1 -> st_hash s1 = (ins_str s1 (ds_strstart s1), hash_hh s1).
Proof.
  intros s1 H. unfold st_hash, MIN_MATCH, hash_hh. destruct (Z.leb_spec 3 (ds_lookahead s1)); [| lia].
  rewrite ins_str_eq. reflexivity.
Qed.
Lemma st_hash_lo : forall s1, ds_lookahead s1 < 3 -> st_hash s1 = (s1, NIL).
Proof. intros s1 H. unfold st_hash, MIN_MATCH. destruct (Z.leb_spec 3 (ds_lookahead s1)); [lia | reflexivity]. Qed.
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
Definition st_sdist (s : deflate_state) : deflate_state * bool :=
  let mi := wrap32 (ds_strstart s + ds_lookahead s - 3) in
  let '(s1, b) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - 3) in
  let s2 := set_lookahead s1 (wrap32 (ds_lookahead s1 - (ds_prev_length s1 - 1))) in
  let s3 := set_prev_length s2 (ds_prev_length s2 - 2) in
  let s4 := deflate_slow_insert (Z.to_nat (ds_prev_length s3)) s3 mi in
  let s5 := set_match_available s4 0 in
  let s6 := set_match_length s5 2 in
  (set_strstart s6 (ds_strstart s6 + 1), b).
Definition st_slit (s : deflate_state) : deflate_state * loop_out :=
  let '(s1, b) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
  let s2 := if b then flush_block_only s1 0 else s1 in
  let s3 := set_lookahead (set_strstart s2 (ds_strstart s2 + 1)) (ds_lookahead s2 - 1) in
  (s3, if cs_avail_out (ds_strm s3) =? 0 then LRet need_more else LCont).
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
Proof. intros s. unfold prev_st, MIN_MATCH. dsred. reflexivity. Qed.
Lemma st_decide_eq : forall s4 : deflate_state, sdispatch s4 = st_decide s4.
Proof.
  intros s4. unfold sdispatch, st_decide, dist_cond, st_sdist, st_slit, st_avail, st_bflush, MIN_MATCH.
  destruct (_ && _).
  - destruct (tr_tally_dist _ _ _) as [s5 b]. cbn [fst snd]. replace (3 - 1) with 2 by reflexivity.
    destruct b; [| reflexivity]. destruct (flush_block _ 0) as [s11 [bs|]]; reflexivity.
  - destruct (negb _); [| dsred; reflexivity].
    destruct (tr_tally_lit _ _) as [s5 b]. dsred. destruct (cs_avail_out _ =? 0); reflexivity.
Qed.
Lemma slow_p1_eq : forall s1, slow_p1 s1 = st_srest s1.
Proof.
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_M_free ()) [] "##Erp%1p'2g0000S10g001Vg0024g002RS11Q!s;$32S12O2S13g004QS14Q!s1$51S15g005NS16f1O1g0071S17O2S18g008US19f1O1Q10Q!s\':4S1:Q15Q16f0O1Q17O2g00:RS1;f1g00:oS1<O2S1=!s?$<JS1>!sg$2f0g00<jS1?g00>IS1@O1O4!t$%Q1;!sx&g00?jS1AO2Q!s_0@HS1BO4g00AgS1Cf0O1n010!s#$20000!s41i202s1pB2120Q1Cf1!sU3S1D!uH%CFS1EQ13!t4$C`S1FQ12!sA%DBS1G!tR$FQ12!tj$D_S1Hf2f1O2S1IO3!ts+g00F9S1J!sU-Q1Hf3f2O2O3f0!u1$FVS1KQ!sK2IO3S1LO1i211xi221on10112100021012200O3i231ppB0123Q18!vT$4Q!u/$!v`%f!wj&Q!we'Q19f3O1O1S1M!wm$Q1;f2Q1<O!x|$N!u0+!sO&Q1?Q!wY4MQ1AO2S1O!sT5BO4Q1C!t4+!wS?Q1Cf3!sI3Q!w/'Q!w&0!tK$1!s7-O2S1P!uT&PQ!u-,!sU'!tN$g00H1S1Q!sx$!u>&2S1RO4S1S!sa'O!sa8Q!s\&BO2S1TO4!t-<SS1U!t`%4!ucA!sf/f3Q!s\+S1V!sQ-100S1W!yX-!y-34Q1Pf!s-&!xD04!xD%X!xD+3!xD&!u154O1Q!u|%Y!so';Q1X!xD&Z!sW:TO4S1[!sC:!uD,\!|`3]!v$@4Q!v^7100!|,%Q!|$5WO3O1!{s/112201O!{S$!v/-2O1O!#49$Q1=O2!|'9!z~-4!{T7Z!sI5!{I,!w9&^!xgA!{7=!{#$YQ!v@3S1_!xoF!wM35!xC&!x@-6!s>&O1Q!#69-!sZ2!xF$`!sC:!xF,a!u\?!ws<_!ws=g00I5S1b!v:$!vC:S!v#>Y!tC<S!tC3!#6,%2!~L$!xuB5!xR15!#4u4!xAD`Q!vL3S1c!xAV6!we&!s@:!#3~8!v4<c!v4:!uw$!wL@[!u2>`!t><[!wL;g00IOS1d!|Q+!wT'^!tP<\!tP>a!tP<\!uh;ei241bn011240102010!#>T$4!s:7Q1df2!tt,C!s3%!tx:!#53/2!|O/e!u:>V!u:<e!u:<!ty9!tr%D!tn<Hf1f0O2S1f!t]0L!tM:f!tM<g00Jl!ss%g00LR!s1%O6i255flushpB0125i261s!s1$6o").
Qed.
Lemma hash_hi_eq : forall s1, 3 <= ds_lookahead s1 ->
  prev_st (fst (st_hash s1)) = hash_st s1 /\ snd (st_hash s1) = hash_hh s1.
Proof.
  intros s1 H. rewrite (st_hash_hi s1 H). cbn [fst snd]. split; [| reflexivity].
  unfold prev_st, hash_st, ins_str. dsred. reflexivity.
Qed.
Lemma hash_lo_eq : forall s1, ds_lookahead s1 < 3 -> prev_st (fst (st_hash s1)) = prev_st s1 /\ snd (st_hash s1) = 0.
Proof. intros s1 H. rewrite (st_hash_lo s1 H). split; reflexivity. Qed.
Lemma st_lm_false : forall s hh, sl_lm_cond s hh = false -> st_lm s hh = s.
Proof. intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.
Lemma st_lm_true : forall s hh, sl_lm_cond s hh = true ->
  st_lm s hh = (let s1 := set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) in
                if sl_filter s1 then set_match_length s1 2 else s1).
Proof. intros s hh H. unfold st_lm. rewrite H. reflexivity. Qed.
Lemma sl_filter_eq : forall X ms ml,
  sl_filter (set_match_length (set_match_start X ms) ml)
  = ((ml <=? 5) && ((ds_strategy X =? 1) || ((ml =? 3) && (4096 <? wrap32 (ds_strstart X - ms)))))%bool.
Proof. intros. unfold sl_filter. dsred. reflexivity. Qed.
Lemma wrap16_wrap32 : forall x, wrap16 (wrap32 x) = x mod 65536.
Proof.
  intros x. rewrite wrap16_mod', wrap32_mod. change 65536 with (2 ^ 16). apply mod_pow2_le. lia.
Qed.
End FXG.
Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma tdist_D16 : forall a b, wrap16 (wrap16 (wrap32 (a - 1 - b)) - 1) = (a - b + -2) mod 2 ^ 16.
Proof.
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
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_M_free ()) [] "#$obp%1p%2p%3p%4p%5p'2p'3g0000S10g00N>S11g00NYS12g00O5S13g00OSS14g00P8S15O1O1S16g00P]S17f0O1O2Q12Q!s2%Q!sX$RBS18Q14Q18!s%4!sh$O1S19O1S1:!s2%;!s;'<O2O2S1=g0024S1>g001VS1?g00RgS1@g00SGS1Ag00SdS1Bg00TAS1Cf1O1g00UcS1Df1O1O2g00WG!t@,S1E!s:%eS1FQ13!s@/G!s6$:O1O2S1HO2S1IQ1?Q!v'$CFS1JQ!v>$XBS1Kg00YhS1Lg00[LS1Mg00]3S1Ng00^ZS1Og00`=S1PQ1OQ!s+'f2g00acS1QQ!u@$c;S1Rf2O1Q!u?$d`S1Sf2!u7$fES1Tf2!tY%Ug00ggS1Vg00i=S1Wg00jTS1XQ1B!s%$C!sk%3!u@%2Q1D!sa%!uM%YO1O4S1ZO2S1[Q1AQ1TQ1[!sW/O2S1\Q!te$Q1RQ1\!ta$Q1S!s1&T!s-$O2Q!tQ$kkS1]Q1Y!sf$!x+$^O2O1S1_O4O2S1`!t2'`!t23a!t2-a!t2,a!t2&a!t2&!s%$BQ17!uM%6!t+%bO1S1c!t1%d!t1'd!t13eQ!v|'lKS1fQ1eO1S1g!sV$Ag00n1S1h!sG%oIS1iQ1bO3S1j!xy'8Q1;O1S1k!vZ%lO2!t-,S1mQ1W!sq$h!u=$gQ1mO3!tO-1!tm%n!tS'10mS1oQ1nO1S1pg012SS1q!|/%!so/pQ!s<%!ss7r!v&$Ag005NS1s!xY37!y<'tO2!vT/GO2S1uO2Q1MQ1KQ1LQ1NQ!zN1Q1Of2!vh%!s|1O2Q!yE%v!sD/G!s?%!x0+v!x0&U!t]/!xr&w!s_/6O2S1x!sb0w!sb,GO2Q!xF%!sF'f!{z&Q!w]&4Q!wU'yO2S1z!vZ1!sT&z!vZ5Q!v2%u!t$,o!sR%qQ1@!sh$!|J,!|@&Q1EO2Q1H!z1%{!t81!sd&{!t85O3Q1Jg004QS1|g00:RS1}!z_$rO1g0140S1~!s3$O2Q1}Q1xQ1~!}Z&3O2i201zpB0120Q10Q1=Q11Q1J!s2$!x%%M!x+$O!x/2f1!vq+f1!vQ&S!s0%T!#5T$S20!|\$WQ!#34-1!yY1!#6$%O1S21O1S2!uK$S23O2S24!|x&24!y71S25!x=,25!tK'!s1&T!s-$O!~'%]Q22Q!#3&%26!y6$27!s}'7!s}38!s}-8!s},8!s}&8O!#3&21!yy'29O1S2:O1S2;!t4%<!t4'<!t43=!z&+Q2=O1S2>!sQ$!xY+iQ2:O3S2?Q!~a22@!y&02>Q2@!}l62A!z1+Q2AO1S2B!z5$IO1S2C!si1BQ2C!si7D!~W%Q1s!ww37!xK'!zk$!u|,GO2S2FO!~RC!vs%T!s|1O2Q!x`%G!sD/!~R22G!wX%20!t]-!xB'H!s_/!wW$I!sb0H!sb,GO2Q!wk%!~R,!{#&2?Q!~E$2J!~E31O1Q2J!~E6!u}$!un%!~E'!sR$C!}u3!s<%!w27K!}x$Q1|!}T$TQ2DO1Q1~!s-$!}i%2IQ1~!w>'L!}l%13HplpB1121f1!#8?$5QS2M!t=$!s%@!sJ%2MQ!sSG!s%;!se%!s%/!sA2!s2+!sn@g016eS2Ng00C`S2OQ2NO1Q!s-:g0187!s^$1Q12Q16Q17g019US2Pfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsO1S2QO2Q12Q2QQ!#Dz$Q1>!u+$@Q1BfV!z^&RQ1FQ1GQ1^O2S2SO2!sI$JQ1?f0Q1BfW!sN&TO3!#7D$g01;;Q2RQ2Sg01;^!sc'g01<FS2Ug00?jS2V!#:t%2Q2V!sF$Q2UQ2VQ2SO2pB1000!s+%!sH'!}n$Wg01<bS2Xg01=>!t$%f1!tH$000i222Ha!tT$2Q2WQ2X!sc&!sz0122!x?%=bS2Yg01>BS2Z!w|$>nS2[Q!s3&?NS2\Q1?f!{4$]g01?lS2^Q1?!sE$@Jg01@nS2_!s8'AYS2`g01B8S2aQ2ag01BXS2bg01C8S2cQ!sQ&Q2`Q!sG$Q!sB%\S2d!sB:D@S2e!t|%DkS2f!wB$!w5$gg01ENS2hg01F5S2i!sA$5O2S2jO4g01FXS2kO7Q!t&9Q!s}$Q2jQ2hQ!s~&<O2O4Q2kO7O7g00HSQ2aO1Q!u/9!s~B!sx$2VO2Q!tp$G8!t<'gO3S2l!t6&!skBlg01G[g01HB!s{,!xw%mg01HeQ19O1O3!u++O8g01IC!sz,bO2S2ng01Ief0f2g00I5S2oQ1|g01JWS2pO2!#5&$g01K7f0f2O2Q2pO3dg01Kc!u<%f!t2$S2qi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zP$6!~o/f0!{a$f0!}0+1!{N'Bf!#8h&r!{z&r!z~$!{$06f0fYf3O2i277__arith!tB$7i286__sat0!s6$8i29!s6%1!s6$9O3Q1VQ2RO1S2sg01LB!s3$O6!~2%Q2sQ2RO3!~i&2T!u+'JQ10Q2Pfu!#96&!s+,ftQ1AfCfBO2S2t!#B%1f[!#9?+f]!#N,%2u!#At$v!s_$Q1AfB!#>}-wO!#AK'u!#AK'xO4S2y!sW'Q2w!sX/zO2S2{Q1Vf0O1O4fs!#6eT!#?/$fY!t}-XO2S2|Q1BfX!z5&}!#7/-!ut&Q!#AL1f0O3S2~!#AK230!#<X-fQQ30!#<S2fP!sy&O!#HM-f[f]O!#HC03!#M1/fOQ3!#M+3S32!#8q:!v]$z!ti/3!#9&@Os!xh5!x&$Q2t!#@r-xO4S34!s>'GO2S35!wZa2|Q!w:=2~!#A<$36!vx36!vx6!v-@fB!}&%37!v$C!#A:-33fA!#A/$37fAO2O3S38O2!#Kk&!|PB2yQ2{f0!v8w!#Hr-!z|%6!tl%9!zT4:!vZ3:!vZQ!yRQ34Q35!ujy39!x|&;!uH3;!uHR!xrG!xV,g01MS!xL,t!#5v5s!yx$fAO2S3<!#5v2Z!#3w,\!#5v%3=!}y%>!zY&AfA!wz/?!#5v'3=!#5v&3@O4!sT'Q3?!sU/AO2Q2TO4!#EQV!#5l%X!ts-WO2S3B!#D%%!~C$C!#Es-!uj&P!zF32TO3S3D!z?4E!wu0PQ3E!wu4O!sz&N!#5m/Zf\!#5m2F!sr0NQ3F!#5m4G!#G^:!vW$!w-0H!#Go@!{A%!x_1!wy$Q3<!#5m,!w`&!s;$G!wQ_3BQ!w1=3D!{e&I!vn3I!vn6!u|@fA!#5c%J!uvC!#5c/Hf@!#5c%Jf@!#[5$?Q2YQ2ZO1Q!#G}%Q2]Q!#Gi%!#D&?g01MnS3KQ!#Dd%!#D$$yO2O3g01NQS3LQ!sD%!sJ3l!tH$!s3&!x9,M!#DT'Q2nQ2q!#CH$!#C<$!#C3$!#C',J!s+$Af0!tA$!{/%f0!zx2O3!#Bh&Q39O!#B<$7!sb&3I!{,$g01O8S3N!s9$;!t%'0Q2Pfv!#3,5uQ1AfDfCO2S3O!#3,2\!}8-^!#3,&P!{9%Q!s_$!#AQ%!uj,RO2S3S!#30&P!#30'T!#30$D!yM$R!sX/UO2S3VQ1BfY!xq&WO4ft!#7ST!#3=%!#52-YO2S3X!t&&GO2S3!#R6/!uz&Rf!#A]0Rf!#A\4!{^-!~m-\f^!~m3Z!{q3Z!~m5[!#SQ:!v<$!#f5,S3\!#Sb@!~m%!xG1!wa$Q3O!sm/]Q!wH&!s>$!v$$^Q!w/\3XQ!vg9Q!#6{-3WO3!~~&_!v~1Q3_!w#6!v5@fC!y3&`!v/C!#Ui&!tT$!~k4g01OT!s>$\Q1?f2O2f1g01P2!~s$O4S3a!#33G!~h4!#Rj$8!w8+bO3S3cQ2mO3Q!#3?'2j!s^03bQ3MO3S3d!s-$!#35Ii2:4__x!#>I$:!u]&!#3F&Q1Af0f!tP$e!#X;%Af0!s?&!#b4,S3f!wG-!#3_'!s+$:f0fCfDO2!#3f05Q2{O3Q!#3a%^Q!#3a-w!#3a5vQ1AfEfDO2S3g!#3a2]!}\-_!#3a&h!wH%i!s_$!#35%!u#,jO2S3k!#3a&h!#3a'lO4!#[\$Z!y9&mO4fu!{?U!#3F%!#PJ-ZO2S3n!t&&!|D$o!#^X-!u_&S!{]1m!{]+p!{]0SQ3p!~j5q!#E$-!#3a,]f_!#3a2r!#E;2r!su5s!#`6:!xq%Q3j!sX,!v{/t!#`T@!#3n$!xT1!wn$Q3g!sm/uQ3l!#3n%g!z=%!wT\3nQ!w42!vJ$!uX@fD!xq&v!uEC!#3+@Q!~dRc!}v$!~F1d!~,J!}}93e!wn/Af0Q3f!}]6DfE!}]3]Q3S!}],u!}]0x!}]6wQ1AfFfEO2S3w!}]3^!{s-`!}]'x!z%%yf0!}C'x!}C+z!xl&w!|>&{!#Z,%!w\$|O4fv!x{U!}O&!#?t-[O2S3}!t&&!t7$~!#i'-!uQ&T!}O1|!}O'4!#>-0TQ4!#>/3S41!#:u-!}O-^f`!}O242!#:}142!su53!#ja:!}O&!#5I$!}Q644!s3/5!#k6@!}^%!xU13y!wX'!t++!wm$3{Q!wX\3}Q!w82!vN$!u\@fE!xu%46!u:C!}S/!#ICY!#=0,gO3S47Q!#I41!}_,!}p$MO3S48!s-&9!#I,W!uR$:!x=,0!x=9;!s3/<!#IH+fE!#IG2vQ3t!~$+46!~$0y!~$6xQ1AfGfFO2S4=!~$3_!|L-a!~$&4>O1!}f%4=!t{/!~3$4>!~3&!sH,GO2!#J5%!ub$?O4S4@fw!yXU!~0&!#>C-\O2S4!#G{$!~0%4B!#t7-!uY&U!~004?!~0+!#yI/fUQ4!#yD3S4D!#=H-!~0-_fa!~03!#Uw0SQ4!#Uw3S4F!#um;0!#um@!}[%yQ!vZZ4AQ!v:2!uP$!t^=Q1AfF!wz$!tfCS4G!}2q!#F|%48!|`XGO2Q4;!|1-F!|12!#3[$!sM$4O3Q2oQ10Q4GO2i2;1H!sQ$;Q45f0O6!s3&3k!s3/V!s3/:!s3-2oQ1?!#VZ$J!s0$f@!#VZ_Q49!u~$7!u~R4<Q4:!uw-C!#3&23Q37!#X`%?Q3\Q3`!s4'fCfCO3g01PPS4H!#st$PnS4Ig01QMS4JQ!s%$!#9l8!#4R-KfDO2Q4I!sS&!~Y$LfDO2S4MQ4Mg01QlS4N!u'$|i2<1y!t}$<Q1|!s:%!s5%!#58$i2=1f!u\$=!sy$KO1S4O!s1$LO1S4PQ4H!s\/Q4O!s%$PQ!t0&!sA,i2>1x!s1$>S4Q!s[1Qf0Q!uX+F!uXAO1!t^-IQ2oQ4QQ4IO2O6!tC5!u'%Q4Lf1O6O6!sI,|Q4PfDfD!yQ&DO2O6O6i2?2H0!t-$?!s+$;f0!x1&!s0-O4Q1VQ2TO1S4Rf0O6Q!s,%i2@2E8!sJ$@!$90IQ2P!#i]V!$'vtOsS4!#Aw%Q1RQ4S!$8A'!s1%T!s-$S4TO2S4UQ!$:j3!sE&V!wx/D!s;&W!#:^&X!#70$YO2S4Z!t,$TQ4Z!$8b14[!tU-[!tU,[!tU&[!#;;-X!#FH&4\O4O2S4]!s}']!s}3^!s}-^!s},^!s}&^!s}+!$:o%!u3&_!#p#$1S4`O1S4a!t5%b!t5'b!t53c!t5'fQ4cO1S4d!#?I&!#;M'`O3S4e!#i\24f!#:c-Q4dQ4f!#:d2O2S4g!t/'oQ4gO1S4h!$B#/4VQ4W!#;f2i!t%1hQ4i!t%7j!#>#$Q1s!xd&!x:+4_O2S4kO2!t1$_!#>1%!u7$!$;%>Q4SQ1AQ4T!vB/Q!xo%m!s@'!$:z14m!wc%4!$FN-!xM'n!s['6O2S4o!s^0n!s^,GO2Q!wq%!wT-!x=$p!sI$e!#?m%q!v61pQ4q!v65Q!un$!uc%!w@+!ss$rQ!vx3r!vx8O!$:s04j!$:s$4j!z2%}Q4o!s6$S!sY$3O2epB0121i2A7ds_slid!s7$Ai2B!s7$trm!s7$Bi2CBds_pending_buf_blk!sB$Ci2D;ds_head!s;+Di2E;ds_prev!s;+Ei2F=ds_window!s=+Fi2G;ds_sel!s|,Gi2H=ds_high_water!s=$Hi2I;ds_bi_va!t}'Ii2J9!s;%bu!#9<$Ji2K9ds_insert!s9$Ki2L:ds_matches!s:$Li2M=!u_$atic_len!s=$Mi2N:ds_opt!s:+Ni2O:ds_sym_en!tG%Oi2P;!s:&nex!t6%Pi2Q>ds_lit_bufsiz!w+%Qi2R8ds_depth!s8$Ri2S!vX&p_max!s;$Si2T!s;+!tK'Ti2U7!s;&!s7$Ui2V!u~$l_coun!tH%Vi2W>!s;%max_cod!tH%Wi2X=ds_d!s=1Xi2Y=ds_!sT2Yi2Z=!sl%tree_dl!s=$Zi2[!s=/fc!s=$[i2\?ds_dyn_d!sV/\i2]!s?1!sX&]i2^!s?'l!sX/^i2_!s?1!sX&_i2`=ds_nice!x,%!s=$`i2a=ds_good!s=-ai2b!w[$trategy!s;$bi2c8ds_leve!t<%ci2dA!x}$x_lazy!sh-di2eC!sA&chain_leng!w{&ei2f>!{@'!s>-fi2g<ds_lookahea!y8%gi2h>!z3'_sta!zK&hi2i!ts&!s;,ii2jB!sS+availabl!w\%ji2k=!tE'!ty,ki2l?!sY+!t]-li2m!xz%ock!tG-mi2n!|f$ash_shif!s=%ni2o<!s='mas!};%oi2p!s<+bit!|C%pi2q!s<+!{E+qi2r8!}$%_!tQ%ri2s!zs&!v'%si2t7!u:&!s7$ti2u>!~o,!sr+ui2v9!s>+!s9$vi2w!s9$!tl,wi2x!s9%!ti+xi2y!s9%!sr+yi2z!{L$ast_flus!tk%zi2{9ds_metho!tm%{i2|:ds_gzinde!}D%|i2}9!s:$!u<+}i2~7ds_wr!}B&~i30:!#5s+pB0130i31>!#6/,ou!w-$31i32C!#6G1!ty'32i33>!sC1!s>$3i349!#4T%u!u_$34!$HJ~!$HJNi351dn011350101s113413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A!$`D'BQ2!#J5/S4sg01RI!$YP'!$YF&6!#H[1g00F9S4t!s7$|g00<J!s1'1SeS4uQ4uQ2=g01UGS4!#wT%g01VgS4wQ2=Q4vO2S4xQ!$W'1!s8$!#><33S4yg01XES4z!#?#%4wQ4yQ4zO2S4{Q1qQ4sO1S4|!st1{Q4|!st7}!#?,&}!#?,%}!sD$4S4~O3!$T3,!$SS+g00DBS5!$]k$|Q!sN%LO3O2S51eQ51e!#Ku2!v;,1Yef1Q21Q29O3S52!t1/g01[B!w'$!#@o&!t2+!sO%L!#@[-361X!|3$6o").
Qed.
Lemma deflate_slow_insert_step : forall n s mi,
  deflate_slow_insert (S n) s mi = (let s' := insl_st s mi in if negb (ds_prev_length s' =? 0) then deflate_slow_insert n s' mi else s').
Proof.
  intros n s mi. rewrite DeflSlowModel.deflate_slow_insert_step. unfold sistep, insl_st. dsred.
  destruct (ds_strstart s + 1 <=? mi); [rewrite ins_str_eq; cbn [fst]; unfold ins_str; dsred|]; reflexivity.
Qed.
Lemma sdist_eq : forall X,
  3 <= ds_prev_length X <= 258 -> ds_prev_length X - 1 <= ds_lookahead X -> ds_lookahead X < 2 ^ 31 -> 3 <= ds_strstart X + ds_lookahead X -> ds_strstart X + ds_lookahead X < 2 ^ 32 ->
  fst (st_sdist X) = exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist_st X) (ds_strstart X + ds_lookahead X - 3))
  /\ snd (st_sdist X) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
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
Lemma slit_tally_eq : forall X,
  fst (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = slit1 X
  /\ snd (tr_tally_lit X (arr_get (ds_window X) (ds_strstart X - 1))) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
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
Proof.
  intros X. unfold st_slit. destruct (slit_tally_eq X) as [E1 E2].
  destruct (tr_tally_lit X _) as [s1 b]. cbn [fst snd] in E1, E2. subst s1 b. cbv zeta. unfold ltail_st.
  reflexivity.
Qed.
Lemma st_avail_eq : forall X, st_avail X = (avail0_st X, LCont).
Proof. intros X. unfold st_avail, avail0_st. dsred. reflexivity. Qed.
Lemma break2_tail : forall X, break2_st X = tail_st X.
Proof.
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
Proof.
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
Proof. intros f s flush. cbn [deflate_slow_loop]. destruct (deflate_slow_body s flush) as [s' o]. reflexivity. Qed.
Definition st_sbody (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (st_fill s flush) with Some o => (fst (st_fill s flush), o) | None => st_srest (fst (st_fill s flush)) end.
Lemma st_sbody_eq : forall s flush, deflate_slow_body s flush = st_sbody s flush.
Proof. intros. rewrite deflate_slow_body_eq. reflexivity. Qed.
Lemma sloop_step' : forall f s flush,
  deflate_slow_loop (S f) s flush
  = match snd (st_sbody s flush) with
    | LCont => deflate_slow_loop f (fst (st_sbody s flush)) flush
    | LBreak => (fst (st_sbody s flush), None)
    | LRet bs => (fst (st_sbody s flush), Some bs)
    end.
Proof. intros. rewrite sloop_step, st_sbody_eq. reflexivity. Qed.
Lemma st_srest_hi : forall s1, 3 <= ds_lookahead s1 -> st_srest s1 = st_decide (st_lm (hash_st s1) (hash_hh s1)).
Proof. intros s1 H. unfold st_srest. destruct (hash_hi_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.
Lemma st_srest_lo : forall s1, ds_lookahead s1 < 3 -> st_srest s1 = st_decide (st_lm (prev_st s1) 0).
Proof. intros s1 H. unfold st_srest. destruct (hash_lo_eq s1 H) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.
Lemma flush_block_fst : forall s last, fst (flush_block s last) = flush_block_only s last.
Proof. intros s last. unfold flush_block. destruct (_ =? 0); reflexivity. Qed.
Lemma flush_block_snd : forall s last,
  snd (flush_block s last)
  = (if cs_avail_out (ds_strm (fst (flush_block s last))) =? 0
     then Some (if negb (last =? 0) then finish_started else need_more) else None).
Proof.
  intros s last. unfold flush_block. cbv zeta.
  destruct (cs_avail_out (ds_strm (flush_block_only s last)) =? 0) eqn:E; cbn [fst snd]; rewrite E; reflexivity.
Qed.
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
Definition flush_ok6 (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (s : deflate_state) (last : Z) : Prop :=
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
Definition lm_ok6 (s : deflate_state) (cur : Z) : Prop :=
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
Local Abbreviation flush_ok := (flush_ok6 FBSAFE).
Definition sdist_ok (s4 : deflate_state) : Prop :=
    ds_prev_length s4 - 1 <= ds_lookahead s4 /\ 3 <= ds_strstart s4 + ds_lookahead s4 /\ sdist_D s4 < 32768
    /\ (snd (st_sdist s4) = true -> flush_ok (fst (st_sdist s4)) 0).
Definition slit_ok6 (s4 : deflate_state) : Prop :=
    1 <= ds_strstart s4
    /\ (Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) = true -> flush_ok (slit1 s4) 0)
    /\ let s2 := if Z.eqb (ds_sym_next s4 + 3) (ds_sym_end s4) then flush_block_only (slit1 s4) 0 else slit1 s4 in
       0 <= ds_strstart s2 /\ 1 <= ds_lookahead s2 /\ ds_strstart s2 + ds_lookahead s2 <= 2 * ws.
Definition sdec_ok (s4 : deflate_state) : Prop :=
    strip_inv s4 /\ 1 <= ds_lookahead s4 <= 2 * ws
    /\ if dist_cond s4 then sdist_ok s4
       else if negb (ds_match_available s4 =? 0) then slit_ok6 s4 else True.
Definition shash_ok (s1 : deflate_state) : Prop :=
    strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
    /\ (sl_lm_cond (prev_st (fst (st_hash s1))) (snd (st_hash s1)) = true -> lm_ok6 (prev_st (fst (st_hash s1))) (snd (st_hash s1)))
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
  Proof. reflexivity. Qed.
Definition stail_ok (s : deflate_state) (flush : Z) : Prop :=
    strip_inv s /\ 0 <= ds_strstart s <= 2 * ws
    /\ (ds_match_available s <> 0 -> 1 <= ds_strstart s)
    /\ let s2 := if negb (ds_match_available s =? 0) then break1_st s else s in
       0 <= ds_strstart s2 < 2 ^ 31 /\ - 2 ^ 63 <= ds_block_start s2 < 2 ^ 63 /\ 0 <= ds_sym_next s2 < 2 ^ 31
       /\ (flush = Z_FINISH -> flush_ok (tail_st s2) 1)
       /\ (flush <> Z_FINISH -> ds_sym_next s2 <> 0 -> flush_ok (tail_st s2) 0).
End P.
Definition slow_safe6 (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  sloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_slow_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => stail_ok FBSAFE (ds_w_size ds) (fst (deflate_slow_loop (lz_fuel ds) ds flush)) flush
     end.
Lemma shash_ok_hi : forall FBSAFE ws s1, shash_ok FBSAFE ws s1 -> 3 <= ds_lookahead s1 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (hash_st s1) (hash_hh s1) = true -> lm_ok6 (hash_st s1) (hash_hh s1))
  /\ sdec_ok FBSAFE ws (st_lm (hash_st s1) (hash_hh s1)).
Proof.
  intros FBSAFE ws s1 (A & B & C & D) Hl. destruct (hash_hi_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.
Lemma shash_ok_lo : forall FBSAFE ws s1, shash_ok FBSAFE ws s1 -> ds_lookahead s1 < 3 ->
  strip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (sl_lm_cond (prev_st s1) 0 = true -> lm_ok6 (prev_st s1) 0)
  /\ sdec_ok FBSAFE ws (st_lm (prev_st s1) 0).
Proof.
  intros FBSAFE ws s1 (A & B & C & D) Hl. destruct (hash_lo_eq s1 Hl) as [E1 E2]. rewrite E1, E2 in C, D.
  exact (conj A (conj B (conj C D))).
Qed.
End FXG.
