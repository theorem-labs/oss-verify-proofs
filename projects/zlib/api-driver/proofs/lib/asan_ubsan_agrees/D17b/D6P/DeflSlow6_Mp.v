(*                   (zlib 1.4): the P twin of flush's 1.4                 (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table                          md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel DeflFastModel DeflSlowModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p DeflSlow6_7p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlow6_Mp () := KReplay.lz_vm "##uTI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u8l:!u8&Blk8loop_out!u1/!tM3bool00C56Stdlib6ZArith6BinInt1Z3ltbC!v|x<ds_lookahead!t1y=MIN_LOOKAHEAD!t2l9!t2&Lz;fill_windowC!w%<andb!w#=eq!w#m6ZIface:Z_NO_FLUSHK!z6A1K!z6~t03K!w:vblock!}J&1K!}J?!uT~out02!w~l=DeflSlowModel7slow_p1I!#3X62eq!~,>6option!#4<3!sH,3sndC;!u-Z4D17b3D6P<!u#'6_Mp3FXG7st_fill!tF=fst!tFv8st_srestK!v1C1!sHD2K!w7;1!u0v:!xT&_eqC!zevA!#:['low_body!zlzD!t74_eq!zy83and!#9a=2le!~+@2!sD=8positiv!~o@!sK,3!#9ex>ds_prev_length!tXG2!tXy?set!tY/!#<Myset!#=Yu5Trees=tr_tally_dist!#;hr6wrap32!#=+<su!#A,y;ds_strstart!w]z!zE'match!uY=ad!wz]!#5,65p7dist_st!vX~ym_nex!t0z:!t0&end!z/s3arr!szl4Prog3blk!#Lfx5cstrm00K!z]z!#8~&!#CH$!z_<6modulo!#8b?3!{E=pow!x3s7arr_se!#4<s5wrap8!#5:w16!v~=shiftr!vCxge!#53z!#:o$_code_a!t2y6d!t,$!vW<9mod_small!#D_74True0!#I48!sB%0!#NT<list01I4!tI&9micromega:ZM!s1';!t^%!uf$!#U1>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t[F4!t[I5!spE7!#7==N02!xX<8B!vZ&!sH6!{I-CZ!sT$Checker_sound!uu=bool01!sxA=!sx0!sR6!{]&4find!#Kj=tC9!#3zY2E19BitsModel:wrap8_mod'K!#MB;!x@F3!x@I1!#b|76!#b|$!#3$?3!sD@1!#c|;transC5!y;+!y3&6IntDef!#^6%!sE>add!t&87f_equal!#T@u9tdist_D16!#9Nx@set_dyn_dtree_fc!t5~dyn_l!t5~te<set!#H^~!#Q}'ending_buf!t4y>ds!t3~!t3-lit_bufsize!vNzds!xg~!xg'!t4'!{+~ate;set_!t0&!#KOx7!t+$id01C!t-~!u4~!u4%2".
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_Mp ()) [] "##Erp%1p'2g0000S10g001Vg0024g002RS11Q!s;$32S12O2S13g004QS14Q!s1$51S15g005NS16f1O1g0071S17O2S18g008US19f1O1Q10Q!s\':4S1:Q15Q16f0O1Q17O2g00:RS1;f1g00:oS1<O2S1=!s?$<JS1>!sg$2f0g00<jS1?g00>IS1@O1O4!t$%Q1;!sx&g00?jS1AO2Q!s_0@HS1BO4g00AgS1Cf0O1n010!s#$20000!s41i202s1pB2120Q1Cf1!sU3S1D!uH%CFS1EQ13!t4$C`S1FQ12!sA%DBS1G!tR$FQ12!tj$D_S1Hf2f1O2S1IO3!ts+g00F:S1J!sU-Q1Hf3f2O2O3f0!u1$FWS1KQ!sK2IO3S1LO1i211xi221on10112100021012200O3i231ppB0123Q18!vT$4Q!u/$!v`%f!wj&Q!we'Q19f3O1O1S1M!wm$Q1;f2Q1<O!x|$N!u0+!sO&Q1?Q!wY4MQ1AO2S1O!sT5BO4Q1C!t4+!wS?Q1Cf3!sI3Q!w/'Q!w&0!tK$1!s7-O2S1P!uT&PQ!u-,!sU'!tN$g00H3S1Q!sx$!u>&2S1RO4S1S!sa'O!sa8Q!s\&BO2S1TO4!t-<US1U!t`%4!ucA!sf/f3Q!s\+S1V!sQ-100S1W!yX-!y-34Q1Pf!s-&!xD04!xD%X!xD+3!xD&!u154O1Q!u|%Y!so';Q1X!xD&Z!sW:TO4S1[!sC:!uD,\!|`3]!v$@4Q!v^7100!|,%Q!|$5WO3O1!{s/112201O!{S$!v/-2O1O!#49$Q1=O2!|'9!z~-4!{T7Z!sI5!{I,!w9&^!xgA!{7=!{#$YQ!v@3S1_!xoF!wM35!xC&!x@-6!s>&O1Q!#69-!sZ2!xF$`!sC:!xF,a!u\?!ws<_!ws=g00I7S1b!v:$!vC:S!v#>Y!tC<S!tC3!#6,%2!~L$!xuB5!xR15!#4u4!xAD`Q!vL3S1c!xAV6!we&!s@:!#3~8!v4<c!v4:!uw$!wL@[!u2>`!t><[!wL;g00IQS1d!|Q+!wT'^!tP<\!tP>a!tP<\!uh;ei241bn011240102010!#>T$4!s:7Q1df2!tt,C!s3%!tx:!#53/2!|O/e!u:>V!u:<e!u:<!ty9!tr%D!tn<Hf1f0O2S1f!t]0L!tM:f!tM<g00Jo!ss%g00LU!s1%O6i255flushpB0125i261s!s1$6o").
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
  (*             speed (G01): destruct X first, while the goal is the small statement (3.0 s u after the unfold, at
     load 188: it generalized X over the unfolded goal); then the original unfold and cbn; the rewrite by tdist_D16
     after the cbv (2.5 s u before it on the destructed goal, k5), whose -[..] list keeps wrap16 / wrap32 / Z.sub *)
  ltac2:(KReplay.run1z (kr_t_DeflSlow6_Mp ()) [] "#$b9p%1p%2p%3p%4p'2p'3g0000S10g00NAS11g00N\S12g00O8S13g00OVS14g00P;S15O1O1S16g00P`S17f0O1O2Q12Q!s2%Q!sX$RES18Q14Q18!s%4!sh$O1S19O1S1:!s2%;!s;'<O2O2S1=Q10Q1=Q!t^$CFS1>Q!tq$RjS1?g00TPS1@g00F:S1A!sA%4QS1Bg00V4S1Cf1g00WQS1Dg00XhS1EQ1Eg00YES1Ff1!tv$!tY%2g00ZgS1Gf1O1O2O1Q1EQ17!sJ%6O2O3S1HO3!se%\KS1Ig005NS1J!sm1!sZ&O2O2!sh/3!uj,S1KO2!t>$\hS1L!sT$3Q1>Q!u,$DBS1M!ul$BQ1HO3g00:RS1NQ!t?$^?S1O!tb+g00_aS1P!t?&3O2i203HplpB1120!us$1VS1Qg00aBS1RQ1Q!s%CR!s+'!sSG!s%;R!s%4!sA2!s2+!sn?g00bVS1Sg00C`S1TQ1SO1Q!s-:g00ch!s^$1!zD$6Q17g00eFS1Ufrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsO1S1V!|4&VQ!{J%g0024S1W!uf%flS1XQ1IQ1EfYf[!sE$gL!yR/Y!s:%jS1ZQ1K!yo$:O1O2S1[O2!uv'>!yW$Uftg00hGS1\!s?$!s+,fsQ1IfBfAO2S1]g00i_S1^g00k5S1_Q1D!zy$EfZ!{>,f\O2!tP%`O1O4S1a!si$Q1IfA!sL,S1bO2Q!sq$lLS1cQ1`!sC$!~B$dO2O1S1eO4S1f!sd'Q1b!se/gO2S1hQ1^!s%$EfW!{O$S1iO1S1jO1S1kO4!x>W!uH$IfX!uH-WO2S1l!t4&KO2S1m!x`/!vI&P!ts$Ig00llS1n!wn%nDS1oQ1jO3S1p!~<'8Q1;O1S1q!vF%rO2!uP/sQ1_!sq$n!s|&sO3!sF,O1O4fO!tA&Ng00ohS1t!#6H$!s]-NQ!s;%!sa4!zV:!s`$g!tU/u!zgAOs!yN$!yC/Q!xY$Q1]!#5;-!x3$v!s>'!v[$wQ!wb]lQ!wB>!w#%4Q!vw'xO2S1y!vm3y!vm=Q1tQ!|e+Zf\O2Q1YO2Q1[!zP%z!w&3z!sr3S1{!w%>fA!zd&|!v{C!#87&Q1NQ1uf@O2!s0$|f@!#9X$}O2i211zpB0121Q!~u$!u1$EfV!t2&~Q!~X&dO2S20!~S&>Q1Qf0Q1iO3!sb%g011EQ1~Q20g011hS!s9$2DS22!{%$12`S23g013@S24O1g013lS25Q!s3&4LS26Q1Qf1O2S27g014jS28Q1Q!sE$5Hg015lS29!s8'6WS2:g0176S2;Q2;g017VS2<g0186S2=Q!sQ&Q2:Q!sG$Q!sB%ZS2>!sB:9>S2?!t|%9iS2@!u`$6O2S2Ag01:LS2Bg01;3S2C!sA$5O2S2DO4g01;VS2EO7Q!t&9Q!s}$Q2DQ2BQ!s~&<O2O4Q2EO7O7g00HUQ2;O1Q!u/9!s~B@!#3+$?jS2FO2Q!tu$<6!tA'AO3S2G!t;&!spBGg01<Yg01=@!t$+!|~%2Hg01=cQ19O1O3!u1+O8g01>A!sz,<O2S2Ig01>cf0f2g00I7S2JQ1Bg01?US2KO2!#?d&1@5f0f2O2Q2KO3dg01@a!tE$Ff!t2$S2Li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zS$5Q!#=6,f!zy$2f0!#;O%!s?&2FQ1Ef!#@n$S2MO2g01A@Q2MQ20O2O2pB1000pB1125f0fXf2O2i267__arith!tD$6i27;liafast_de!th%7O3Q1^Q1~O1S2Ng01A\!s3$O6!|L%Q2NQ1~O3!}''iQ!#<;1uQ!#<64tQ1IfCfBO2S2O!t,$!#<+,[!#9b,]!#<+%2PO1O4S2Q!s_$!#;K%!#7D'2RO2!sl$cQ2PQ!#;w%2SO4S2T!sW'Q2R!sX/UO2S2VQ1^f0O1O4fs!#7#T!#;a%Y!t}-XO2S2WQ1EfX!z+&!#AE/!ut&Q!#;a$!#66$Q1of0O3S2YQ!#;A12Z!#6^/QQ2Z!#7R3P!sy&O!#7R/[f]!#7R12[!sr0OQ2[!#7R32\!#C/:!v]$U!ti/]!#C@@!#;U$!xh1!x&$Q2O!#;U,!wi%^!s>'!vO$_!wZa2WQ!w:=2YQ1xO2S2`!vx3`!vx6!v-@fB!|y&a!v$C!#:Z-2]fA!#:Z$2afAO2O3S2bO2!#:U0!|P<2TQ2Vf0!v8w!zL-!z|&!#Nz$2c!zT4d!vZ3d!vZQ!yRQ2^Q2_!ujy2c!x|&e!uH3e!uHR!xrG!xV,g01Bm!#K3,!|4'fQ1hQ1i!#D:w!xM/iO3S2f!xF4g!#DH12g!#DH6!#CV=!#GIPvQ1w!udz2f!xG&h!uI3h!uIR!#EoG}Q21Q22!zl$3Q24O1Q!#D>%Q27Q!#D&%!#@>?g01CHS2!~W$2D!#@<&xO2O3g01CkS2jQ!sD&!sJ2rO2O3!s3'!x:,k!#@h'Q2IQ2L!#?\$!#?P$!#?G$!#??,>!s+$If0!tA$!yE%f0!y62O3!#>z&!#3//Y!#5\%lO3S2mO1!#?-$!#>w$!#>^&h!ya$g01DRS2!sb$2e!tG'!{h$v!#>`5uQ1IfDfCO2S2o!#>`2\!#<a,^!#>`&p!#:c$q!s_$!#>4%!v0,rO2S2s!#>c&p!#>c'tO4!sW'Q2r!sX/uO2S2vQ2lO4ft!#4+T!#>\%!#Ua-YO2S2w!vU&KO2S2x!#X}-!up&Rf0!zu0Rf0!zt4!{U-!#>5,\f^!#>52!#OU22!#OU3S2z!#Z@:!v2$u!v2/{!#ZQ@!~A%!x=1!wW$Q2o!sm/|Q!w>&!s>$!v$$}!w/]2wQ!vg9!t/$m!~j&~!vs1Q2~!vt6!v&@fC!{S%30!u|C!#P[&!~w,!~z5g01D!{s%6Q1Qf2O2f1g01ELQ1Q!w^$31!#3BG!~w4!#O:$!#^8%2S32O3S33Q2HO3Q!#3N+D!s^032Q2kO3S34!s-$!#3DIi284__x!#:u$8!u]&!#3U&Q1If0f!tP$5!xR$!#3\%!s?$!#fw,S36!wM-!#3n'!s+$8f0fDfEO2!#3]6_Q2VO3Q!#3X%}Q!#3X-w!#3X5vQ1IfEfDO2S37!#3X2!#ZC,f_!#3X%38!wN%9!s_$!#3+%!u,,:O2S3;!#3X%38!#3X&3<O4f0!#a<%!yE$=O4fu!{@U!#3G%!#L|-ZO2S3>!t&&KO2S3?!#eH-!u_&S!#>,/3=O3!{i%3@!{i0SQ3@!~k43A!#AZ-!#3b,]f_!#3b13B!#Am13B!su5C!#f~:!xw%Q3:!sX,!v{/!#gDA!#3o$!xT1!wn$Q37!sm/EQ3<!#3o$37!zC%!wT\3>Q!w42!vJ$!uX@fD!xq&F!uEC!#38FQ!~pQ33!~&$!~R034!~9J!~1935!wt/If0Q36!}i6EfF!}i9|Q2s!}i+3E!}i0x!}i6wQ1IfFfEO2S3G!}i3^!|#-`!}i'H!z5%If0!}O'H!}O+J!xx&G!|J&K!#Vk%!wh$LO4fv!y/U!}[&!#?w-[O2S3M!t&&!t7$N!#p#-!uQ&T!}[1L!}[+O!|d0TQ3O!|d5P!#;&-!}[-^f`!}[3Q!#;=13Q!su5!#q];!}[&!#5U$!}]7S!s3/T!#r2@!}j%!xU13I!wX'!t++!wm$3KQ!wX\3MQ!w82!vN$!u\@fE!xu&U!u:C!}_5!#IjY!#<w,AO3S3VQ!#I[2!sF+!}|$kO3S3W!s-&X!#ITW!uX$Y!xC,0!xC9!#F1,S3[!#Io+fF!#IV73FQ3D!~4,U!~40y!~46xQ1IfGfFO2S3\!~43_!|X-a!~4']O1!}r&!|w-!~?']!~?&!sH,KO2!#JD%!uh$^O4S3_fw!ydU!~<&!#>[-\O2S3`!t,&!~<$a!#{?-!uY&U!~<1^!~<+b!}E0UQ3b!}E5c!#=`-!~<-_fa!~<3d!#=h2!#Z&3S3e!#|u;0!#|u@!}g%yQ!vZZ3`Q!v:2!uP$!t^=Q1IfF!wz$!tfCS3f!}>w!#GH%3W!|lXKO2Q3Z!|=-G!|=8!#3s$!sS$SO3Q2JQ10Q3fO2i291H!sQ$9Q3Tf0O6!s3';!s3-2v!s3/d!s3/JQ1Q!#uq$>!s0$f@O3!v=e3X!v2$V!v2R3[Q3Y!v'-D!#Ur8]Q2aO3!s4'{Q30!s4'fCfCO3g01EjS3g!#pu$FHS3hg01FgS3iQ!s%$!#:88!#4p-jfDO2Q3h!sS&!~q$k!#I}$lQ3lg01GFS3m!u1$Bi2:1y!u'$:Q1B!s:%!s5%f0fEO1i2;1f!ub$;!sy$jO1S3n!s1$kO1S3oQ3g!s\/Q3n!s%$oQ!t0&!sA,i2<1x!s1$<S3p!s[1pf0Q!uX+F!uXAO1!t^-hQ2JQ3pQ3hO2O6!tC5!u'%Q3kf1O6O6!sI,BQ3ofDfD!y]&DO2O6O6i2=2H0!t-$=!s+$9f0!x7&!s0-O4Q1jf0O6!s,&i2>2E8!sB$>Q1_Q1E!#81/!#p?-[!#81$!uD/g01Gc!$1<$O6!#i~,?Q1@g01I@S3qg01JgS3rg01LNS3sg01N1S3tQ3sQ!s++1U!#gZV!$41tOsS3!#iE%g01OWS3vQ3uO1Q1Ig01Q<S3w!s6&O!s-$S3xO2S3y!#;a1Q1F!sE&z!xu/G!s;&{!#8`$|O1S3}!#8H$~O2S4!#Sy$OQ40!w,02S41!#Bc&vQ4!wJ$IQ3w!s1&O!s-$!#<S+}!#Gl&42O4O2S43!s}'3!s}34!s}-4!s},4!s}&4!s}+!#<M$7!u6%45!}Q%46O1S47O1S48!t8%9!t8'9!t83:!vs+RaS4;Q4:O1S4<!#@o&!#<m&47O3S4=!#ig24>!#<'-Q4<Q4>!#<+2O2S4?!t4+TGS4@Q4?O1S4AQ1t!{B&3}!s[01S4!#Rx/Q4AQ4B!t$7C!#?F$Q1J!xn&!xD+45O2S4DO2Q1EQ4!#Y6$S4EO2Q3q!{p%Q3rQ!{V23sQ3u!w5$x!vF/Q!xv%F!s@'K!#~t$!wj+F!wj&y!tN/!xT&G!s['!wa$H!s^0G!s^,KO2Q!wu%!sF&4;!xD&!wP$4=!#A4$4J!v61IQ4J!v65Q!un$!uc$!ss&@!ss&K!#AE-Q3zQ3{!#AG14L!t01KQ4L!w@7MO!$2o-OQ4CO1Q1P!s-$O2Q1NQ4HQ1P!tF$O2S4NO3O2e!#4;1Q1A!$D_$g00<J!s1'1UmS4OQ4OQ4:g01WOS4P!yX+XoS4QQ4:Q4PO2S4RQ!zC3R!zC73S4Sg01ZMS4!#DH%Q4QQ4SQ4TO2S4UQ!z/3U!z/73S4V!ue'V!ue&V!sD$4S4WO3!w>-!v>/!$G;&!sI%!v#$S4XeQ4X!v-<Q1CQ3uQ3|Q46O3S4Y!t'01L!vu%!t05Y!t0+epB0120i2?7ds_slid!s7$?i2@!s7$trm!s7$@i2ABds_pending_buf_blk!sB$Ai2B;ds_head!s;+Bi2C;ds_prev!s;+Ci2D=ds_window!s=+Di2E;ds_sel!s|,Ei2F=ds_high_water!s=$Fi2G;ds_bi_va!t}'Gi2H9!s;%bu!#>t$Hi2I9ds_insert!s9$Ii2J:ds_matches!s:$Ji2K=!u_$atic_len!s=$Ki2L:ds_opt!s:+Li2M:ds_sym_en!tG%Mi2N;!s:&nex!t6%Ni2O>ds_lit_bufsiz!w+%Oi2P8ds_depth!s8$Pi2Q!vX&p_max!s;$Qi2R!s;+!tK'Ri2S7!s;&!s7$Si2T!u~$l_coun!tH%Ti2U>!s;%max_cod!tH%Ui2V=ds_d!s=1Vi2W=ds_!sT2Wi2X=!sl%tree_dl!s=$Xi2Y!s=/fc!s=$Yi2Z?ds_dyn_d!sV/Zi2[!s?1!sX&[i2\!s?'l!sX/\i2]!s?1!sX&]i2^=ds_nice!x,%!s=$^i2_=ds_good!s=-_i2`!w[$trategy!s;$`i2a8ds_leve!t<%ai2bA!x}$x_lazy!sh-bi2cC!sA&chain_leng!w{&ci2d>!{@'!s>-di2e<ds_lookahea!y8%ei2f>!z3'_sta!zK&fi2g!ts&!s;,gi2hB!sS+availabl!w\%hi2i=!tE'!ty,ii2j?!sY+!t]-ji2k!xz%ock!tG-ki2l!|f$ash_shif!s=%li2m<!s='mas!};%mi2n!s<+bit!|C%ni2o!s<+!{E+oi2p8!}$%_!tQ%pi2q!zs&!v'%qi2r7!u:&!s7$ri2s>!~o,!sr+si2t9!s>+!s9$ti2u!s9$!tl,ui2v!s9%!ti+vi2w!s9%!sr+wi2x!{L$ast_flus!tk%xi2y9ds_metho!tm%yi2z:ds_gzinde!}D%zi2{9!s:$!u<+{i2|7ds_wr!}B&|i2}:!#5s+!s:$}i2~>!#6/,ou!w-%~i30C!#6G1!ty'30i31>!sC1!s>$1i329!#4T%u!u_$32!#H?~!#H?Jf0Osi331dn011330101s113213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?!#N6$0120i341X!w=$4o").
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
