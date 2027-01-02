(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflFastModel () := KReplay.lz_vm "#$/EC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic6eq_ind!sB88!sB%_!s`39Datatypes3fstK!sC+7Numbers7BinNums8positive02!sK=1Z02C56Stdlib6ZArith6BinInt1Z3pow!sC<6moduloI!u172eq00K!s@;1!sz<4ones!sD=landK!v';4list01I!sFA0K4!t+&9micromega6VarMap1!sd$!sD>0!sD6=RingM!s4'7Formula!t587Env!sT#5PExpr01K!stL!sQ75Tauto8G!sJ'4C!sJ<B!sJ&!sH6:Z!t<+=Z!sT$CheckerC!v#<4f!zo$!sq?C!sq0_sound!xD<2le!sB<9!x`#_!y'$!}Cm5wrap8I!{y?0!|dG3I!u{@;!uB%!tz$00!wd<5eKind!zt=uni!zt9!se%4kind!y7#!uD>!z$E3Op203K!tSA!|i>bool!~O4!sF31!x2n6!x2#16!{~F7!ys<7mod_modc!tef=DeflFastM!s4#<!yx$!t&#256!wCI1!#6F75False00!vXs32!{GG!#7N<:!}N$assoc!v\u?!xJ%!v]#65536!#:=<sub!|f+!sC&4ZdivBZminus!sh#_idemp_l!sk=div!#;&<shiftr!sF<?!sF%_div_pow2!v'u=!v'&!w|%!t-u;!u8%8!u9#!x9}pre!|y$!{-g<!t0#ateState8ds_ins_h!t$t9ds_wind!#A8=3ad!uHh9!tF&Lz;update_hash!t$q=insert_string!xXu9!wL#chain!wPuset!xSz7ds!zZ#v!yTy_mask!u&xhea!|Zv!w-#!v+x!t$$!u&#!#>`<prod!#?H=6option00K!tjs=d!s3%_s!s4#!#@3o7arr_get!syssetI!#%}~t!#?Xi4Prog3blk!t|t5cstrm!tti!t#0<!zh#strstart!t+t;ds!t'+I!{qA!uQu?ds_match_lengt!#6Kt@!vZ#!t0s:!t0&BlkC!za'fas!#8_#ert!#3W;3nat0!#Afu5istep!#>Q<eqb!#ZM;4negbI!u$@!xeu9MIN_MATCH!yhu!x_,!|>y>!zq+!t-%!vY<orb!wY=lt!sC?eb!y;uE!v72_twice!v=g!#CW+Blonges!t6'body!t/q;lm_cmp_loop!#`s9x!#`s;x!#W9-!#Ud72!{PvAX!{P%!~tA1!#'O~!vM$!yhuH!x\5_shape!{z<7nat!#h%#!w,s=ds_good!tY%!~Rxprev!#:DzC!#3Z#x!#Kr$!t3'!#UV;to_na!#5/t<ds!y?#ka!#I?w!wh#nice!whz!#LJ$size!#/N~!|[+!{N%!t9uD!#7K2self!~yq=!uD0!xVuMIN_LOOKAHEAD!t,t3NIL!#9Iqfill!#YL&!#8m;andb!#OMf!#Di,8!y_$out!#i[=!#Pq&1!sHD!#:Yg5T!s<#=tr_tally_dis!#3nt=!{J#!#3o|A!#6J%lazy!{Jm!v8%<!v8+li!v7h!x}-;flush_block!t%rA!#Kk/body!#4ht7p1_specI!|3{0!}5|!|Ih!#XZ%:Z_NO_FLUSHK!#4Up!y/$!#[W&I!t&}!w-}1!#/=~!#=,#".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Record lzw (s : deflate_state) : Prop := LZW {
  lz_lb   : ds_lit_bufsize s * 4 = arr_len (ds_pending_buf s);
  lz_se   : ds_sym_end s = (ds_lit_bufsize s - 1) * 3;
  lz_sn   : 0 <= ds_sym_next s <= ds_sym_end s;
  lz_wm   : ds_w_mask s = ds_w_size s - 1;
  lz_hm   : ds_hash_mask s = ds_hash_size s - 1;
  lz_hsh  : 0 <= ds_hash_shift s < 32;
  lz_ih   : 0 <= ds_ins_h s < 2 ^ 16;   (* [comment removed for export] *)
  lz_str  : 0 <= ds_strstart s;
  lz_look : 0 <= ds_lookahead s;
  lz_sl   : ds_strstart s + ds_lookahead s <= arr_len (ds_window s);
  lz_ml   : 0 <= ds_match_length s <= MAX_MATCH;
  lz_ms   : 0 <= ds_match_start s < 2 ^ 32;
  lz_mlz  : 0 <= ds_max_lazy_match s < 2 ^ 31;
  lz_wb   : forall i, 0 <= i < arr_len (ds_window s) -> 0 <= arr_get (ds_window s) i < 256;
  lz_hb   : forall i, 0 <= i < arr_len (ds_head s) -> 0 <= arr_get (ds_head s) i < 65536;
  lz_pb   : forall i, 0 <= i < arr_len (ds_prev s) -> 0 <= arr_get (ds_prev s) i < 65536 }.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lit_core (s : deflate_state) : deflate_state * bool :=
  let '(s1, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  (set_strstart (set_lookahead s1 (ds_lookahead s1 - 1)) (ds_strstart s1 + 1), bflush).

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wrap8_mod256 : forall z, wrap8 z = z mod 256.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##,Gh01zh17__arithh24__ffh38__varmaph45__witp;1p;2p;3p;4p;7p;6p10000p4p70R0!s3#1?!s3#10p8P0g001[R1!s7,!sG#29!s6'g002Vj10Tg003;j12!s/$Yj2<!s/#46j21!s/$Vj33!s/#50j24!s/$Jj1=!s/$hj2;!s/#6Fj1:!s/$fj17!s/#7Fj16!s/$dj18!s/#8Bj19!s/$mj25!s/#9Pj4G!s/#:;j7F!s/$_j2E!s/#;Aj2D!s/$mj3>!s/#<Lj4?!s/#=>j2@!s/$Zj3ATP1j6B!s5#>=j1C!s/#?NR1P1f0R!uw#?l#0R2#2%02!s/%R3'<'1f1R4!s9$!s$&2R2'19310X011102R2,41%=3,;!sk#@QR5#:%75%61%81%91R5g00A=!s'#\R6P6g00B<R6P1!s/#\R7,5!s0#C:1513CG!s1#aFF1E56P0f2R!sU#DA!sj$DaR8'41D06=358dA>174C?b2b3b41@73P0b19A03EB%C0=312eW0o"). Qed.
Lemma wrap16_mod65536 : forall z, wrap16 z = z mod 65536.
Proof.
ltac2:(KReplay.run1 (kr_t_DeflFastModel ()) [] "h01zh17__arithh24__ffh38__varmaph45__witp;1p;2p;3p;4p;7p;6g002Vj11Tg003;j12Tg003Yj27Tg0046j24Tg004Vj33Tg0050j25Tg005Jj1>Tg005hj2<Tg006Fj1;Tg006fj18Tg007Fj19Tg007dj1:Tg008Bj1HTg008mj26Tg009Pj4GTg00:;j7FTg00:_j2ETg00;Aj2BTg00;mj3?Tg00<Lj4@Tg00=>j2ATg00=Zj3=Tg001[j6CTg00EAj1DTf0R0#1#1p=0g00?NR1P1g00?l#1R2#2%12#0R2#2R3'7,40f1R4%02#0#0#0#0#0#2R2'49310X011402R2,51%>3,<0g00@QR5#;%85%91%:1%H1R5g00A=g00A\R6P6g00B<R6P1g00B\R7,61g00C:1613CGg00CaFF1E56P0f2R6g00DAR5g00DaR8'51B06=358dA?174C@b2b3b41A73P0b19=03EC%D0=312eW0o"). Qed.
(* [comment removed for export] *)

Lemma wrap8_idem : forall x, wrap8 (wrap8 x) = wrap8 x.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##+ih01zh17__arithh24__ffh38__varmaph45__with51xp;1p;2p;3p;4p;7p;6g00>=j12Tg002Vj10!s/#3;j1<!s/#46j24!s/$Vj31!s/#6Fj1B!s/$fj1=!s/#7Fj1;!s/$dj1:!s/#8Bj18!s/$mj23!s/#9Pj47!s/#:;j79!s/#FSj6E!s8$_j2D!s/#50j2C!s/#;Aj2A!s/$mj3@!s/#<Lj4>!s/#G7j3?!s/$Xj15!s/#1[j66!s/#?NR0P0f0R1#2R2!s7#l#0!s$2<R3'4f1R4#29101X00P01413R5A105!s6#g00@QR5#B%=5%;0%:0%80R5g00A=R!vK#A\R7P7g00B<R8P5P6P7P7P8P01303g00I!sB$\R7,30C!s2#CaF9EE1D58P1f2R8g00DA!sx$DaR6'C1A18=156dA@074C>b2b3b4A103!sd#I^[P1b19?13P2%51E6%22%52E6W5o"). Qed.
(* [comment removed for export] *)
Lemma wrap16_wrap32 : forall x, wrap16 (wrap32 x) = x mod 65536.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##&Nh01zh11xp;1p;3p;2p;6g00EAj15Tg00J;j19!s/#4Vj34!s/#KMj11!s/#3;j16!s/#5hj23!s/$0j2<!s/#L2j3;!s/#1?j67!se$6j2:!sA$Vj1=!s/#2Vj18Tf0R0#1#1p=>%1!s0$!s2#2%80#8p=0g00?NR1P1%50R2f1R3#9#5=410X01P1!sE#lR4#1#>#2!s$#R5!s-%#2#6R6%65R5'3,3013359!s\%1305,<!s,#6/35A;065E7%90!s}$2e%04#0!s$06,:0%=0E7W1o"). Qed.
Lemma wrap16_pred_mod : forall x, wrap16 (x mod 65536 - 1) = (x - 1) mod 65536.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##%[h01xh11zp;1p;2p;3p;6g003;j15Tg0046j21!s/#N8j22!s8$Vj3:!s/#50j29!sA$Uj38!s/#1[j64!s/#EAj16!s/#LVj17!s/#2Vj13Tf0R0#3#3p=0g00?NR1P1!s/#lR2#0!s$25R3,10%52R2'2R4/13R5f1/22/139:10X11R6P1120!s8#R7P61917P5A8023E4%64%74E4W0o"). Qed.
(* [comment removed for export] *)
Lemma shiftr8_div : forall x, Z.shiftr x 8 = x / 256.
Proof.
ltac2:(KReplay.run1 (kr_t_DeflFastModel ()) [] "h07__arithh14__ffh28__varmaph35__with41xh51zp;1p;2p;3p;4p;7p;6g002Vj10Tg003;j12Tg003Yj2;Tg00O=j21Tg004Vj35Tg0050j24Tg00OZj2<Tg006Fj1:Tg006fj19Tg007Fj17Tg007dj16Tg008Bj18Tg008mj23Tg009Pj4ETg00:;j7DTg00:_j2CTg00;Aj2=Tg00;mj3>Tg00<Lj4?Tg00=>j2@Tg00P:j3ATg001[j6BTg00?NR0P0f0R1g00?l#0R2#2%02#0R2#2R3';'1f1R4%02#0#0#0#0#2R2'19501X501112,401<13g00@QR2#:%92%70%60%80R2g00A=g00A\R5P5g00B<R5P0g00B\R6,30g00C:1303CEg00CaFD1C25P1f2R5g00DAR2g00DaR7'41=15=527dA>064C?b1b2b31@63P1b09A13EBW4o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wrap8_wrap16_wrap32 : forall x, wrap8 (wrap16 (wrap32 x)) = wrap8 (x mod 65536).
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##%:h01xh11zp;1p;2p;3p;6g003;j1:Tg0046j23!s/#>=j11!s8$Vj39!s/#50j28!s/#J;j17!s/#EAj14!s/#Pcj15!s/#1[j66!s/#2Vj12Tf0R0#2#2p=0g00?NR1P1!s/#l#0!s$2:R2,30R3%10f1/32#1591X11%13,81%70#4%50E6W0o"). Qed.
Lemma shiftr8_wrap16_wrap32 : forall x, Z.shiftr (wrap16 (wrap32 x)) 8 = (x mod 65536) / 256.
Proof.
ltac2:(KReplay.run1 (kr_t_DeflFastModel ()) [] "h01zh11xp;1p;2p;3p;6g002Vj11Tg003;j12Tg0046j23Tg00OZj27Tg00O=j26Tg004Vj35Tg0050j2<Tg00RCj1;Tg001[j64Tg00J;j18Tg00EAj19Tg00Pcj1:Tf0R0#1#1p=0g00?NR1P1g00?l#1#0R2#1#0#0R3#0#0#0#0#2R4,30R5%22R2,70f1/34%23R3'6R4551X01P11653R3A5104X011<131752%;5E4%80#9%:0E4W1o"). Qed.
Lemma wrap16_wrap16_wrap32_pred : forall x, wrap16 (wrap16 (wrap32 x) - 1) = (x - 1) mod 65536.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##%jh01zh11xp;1p;2p;3p;6g003;j16Tg0046j22!s/#N8j21!s/#EAj13!sA$Vj37!s/#50j2;!s/#Saj1:!s/#1[j65!s/#J;j19!s/#Pcj18!s/#2Vj14Tf0R0#4#4p=0g00?NR1P1!s/#lR2#0!s$26R3,20R4%62R2,10R5#3f1/12/23R6571X01P11253R5A7106X011;151142#3%:0E5%90#3%80E5W1o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ins_chain (s : deflate_state) (str h : Z) : deflate_state :=
  set_head (set_prev (set_ins_h s h) (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
           (arr_set (ds_head s) h (wrap16 str)).

Lemma insert_string_eq : forall s str h,
  h = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) ->
  fst (insert_string s str) = ins_chain s str h.
Proof.
  (*                          arity-free re-proof (the replayed term destructed the record field by field) *)
  intros s str h ->. unfold insert_string, ins_chain. reflexivity.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition istep (s : deflate_state) : deflate_state :=
  let s1 := set_strstart s (ds_strstart s + 1) in
  set_match_length (fst (insert_string s1 (ds_strstart s + 1))) (ds_match_length s - 1).

Lemma deflate_fast_insert_step : forall f s,
  deflate_fast_insert (S f) s =
    (let s' := istep s in if negb (Z.eqb (ds_match_length s') 0) then deflate_fast_insert f s' else s').
Proof.
(*                                                   the replayed term with one more binder in each of its 2 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I47Corelib4Init9Datatypes3nat00p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel9DeflateLz=insert_stringS !p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState<set_strstartS #f0p/C56Stdlib6ZArith6BinInt1Z3addS $p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState;ds_strstartS %f0O1p/K47Corelib7Numbers7BinNums1Z02S &p/K47Corelib7Numbers7BinNums8positive03S 'O1S (O2S )O2S *Q %Q *O1O2p/I47Corelib4Init9Datatypes4prod00S +Q  p/I47Corelib7Numbers7BinNums1Z00S ,O2p/K47Corelib4Init5Logic2eq01S -Q +Q  Q ,O2S .f0O2p/I47Corelib4Init5Logic2eq00S /Q .Q !Q #f1Q $Q %f1O1Q &Q 'O1O2O2S .Q %Q .O1O2f0O3Q +Q  Q ,Q /Q +Q  Q ,O2Q !Q #f3Q $Q %f3O1Q &Q 'O1O2O2S .Q %Q .O1O2f0O3Q /Q  Q +Q  Q ,Q  f1p/I47Corelib4Init9Datatypes4bool00S .Q  p/C47Corelib4Init9Datatypes4negbS 0p/C56Stdlib6ZArith6BinInt1Z3eqbS 1p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState?ds_match_lengthS 2p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState@set_match_lengthS 3f1p/C56Stdlib6ZArith6BinInt1Z3subS 4Q 2f1O1Q &Q 'O1S 5O2O2S 6O1p/K47Corelib7Numbers7BinNums1Z01S 7O2O1p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel:DeflateBlkCdeflate_fast_insertS 8f7Q 6O2Q 6n0100000020000i0v1xi0t1si0s1zn200110v00012010t10sQ .Q  Q 0Q 1Q 2Q 3p/C47Corelib4Init9Datatypes3fstS 6Q  Q ,Q !Q #f4Q $Q %f4O1Q &Q 'O1S 9O2S :O2Q :O2O3Q 4Q 2f4O1Q 9O2O2S 9O1Q 7O2O1Q 8f5Q 9O2Q 9n0100000020000O3h01E]0f1Q  Q ,Q /Q +Q  Q ,O2Q !Q #f6Q $Q %f6O1Q 5O2O2S 5Q %Q 5O1O2p/K47Corelib4Init9Datatypes4prod01S 5Q  Q ,f1f0O4O3Q  Q /Q +Q  Q ,O2S 9Q !Q #f0Q $Q %f0O1Q &Q 'O1S :O2O2S ;Q %Q ;O1O2Q 5Q  Q ,f3f2O4S ;O3Q /Q ,Q $Q %f1O1Q &Q 'O1S <O2S =Q %Q #f1Q =O2O1O3h01E]0f7Q ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q =Q ,Q =Q =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q =Q =Q =Q =Q =Q =Q ,Q ,Q ,Q =Q =Q ,Q ,Q =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blkS >p/I47Corelib4Init9Datatypes6option00S ?Q >O1Q ?Q >O1Q ?Q >O1Q ?Q >O1p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00S @Q /Q +Q  Q ,O2Q !Q #p/K:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01S Afqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsS BQ $Q %Q BO1Q &Q 'O1O2O2S BQ %Q BO1O2Q 5Q  Q ,p+028p+027O4O3Q -Q ,Q %Q #Q Afrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1fsOsS BQ $Q %Q BO1Q &Q 'O1O2O2O1O2h01EW0h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0u1di0f9ds_statusi0\>ds_pending_bufi0^Cds_pending_buf_sizei0_>ds_pending_outi0[:ds_pendingi0r7ds_wrapi0?9ds_gzheadi0@:ds_gzindexi0X9ds_methodi0N=ds_last_flushi0n9ds_w_sizei0l9ds_w_bitsi0m9ds_w_maski0o9ds_windowi0q>ds_window_sizei0`7ds_previ0E7ds_headi0K8ds_ins_hi0D<ds_hash_sizei0A<ds_hash_bitsi0B<ds_hash_maski0C=ds_hash_shifti07>ds_block_starti0S?ds_match_lengthi0c=ds_prev_matchi0RBds_match_availablei0i;ds_strstarti0T>ds_match_starti0Q<ds_lookaheadi0b>ds_prev_lengthi0VCds_max_chain_lengthi0WAds_max_lazy_matchi0O8ds_leveli0g;ds_strategyi0>=ds_good_matchi0Y=ds_nice_matchi0=?ds_dyn_ltree_fci0<?ds_dyn_ltree_dli0;?ds_dyn_dtree_fci0:?ds_dyn_dtree_dli06=ds_bl_tree_fci05=ds_bl_tree_dli0M=ds_l_max_codei08=ds_d_max_codei04>ds_bl_max_codei03;ds_bl_counti0G7ds_heapi0H;ds_heap_leni0I;ds_heap_maxi098ds_depthi0P>ds_lit_bufsizei0k;ds_sym_nexti0j:ds_sym_endi0Z:ds_opt_leni0e=ds_static_leni0U:ds_matchesi0L9ds_inserti019ds_bi_bufi02;ds_bi_validi0J=ds_high_wateri0d;ds_self_blki0p=ds_window_blki0a;ds_prev_blki0F;ds_head_blki0]Bds_pending_buf_blki0h7ds_strmn0110u0001s110f10\10^10_10[10r10?10@10X10N10n10l10m10o10q10`10E10K10D10A10B10C10710S10c10R10i10T10Q10b10V10W10O10g10>10Y10=10<10;10:10610510M10810410310G10H10I10910P10k10j10Z10e10U10L10110210J10d10p10a10F10]10h00hf0O1Q /Q ,Q $Q %f7O1Q &Q 'O1O2S BQ %Q #f7Q BO2O1O3p/C47Corelib4Init5Logic8eq_ind_rS BQ ,Q %Q #f8Q $Q %f8O1Q :O2S :O2S CO1Q ,Q /Q +Q  Q ,O2S DQ !Q #f9Q $Q %f9O1Q <O2S EO2S Ff0O2Q 5Q  Q ,f4f3O4S GO3h01zW0f1Q :f0O6Q /Q 9Q !Q CQ :O2Q ;O3Q BQ DQ GQ DQ /Q  Q .Q  Q 0Q 1Q 2Q 3f5Q 4Q 2f5O1S ;Q &Q 'O1S :O2O2S CO1Q 7O2O1Q 8f;Q CO2Q Cn0100000020000Q .Q  Q 0Q 1Q 2Q 3Q 6Q  Q ,f0O3S CQ 4Q 2f:O1S 9Q :O2S HO2S IO1Q 7O2O1Q 8f;Q IO2Q In0100000020000O3h01pW0Q BQ DQ GQ DQ /Q  f5Q CO3h01pW0Q -Q  Q 6Q  Q ,Q GO3S GO2Q !Q FQ EO2S Ef0O6Q /Q  f4Q 6Q  Q ,Q EO3O3Q BQ  Q 6Q  Q ,Q !Q #f:Q $Q %f:O1Q :O2S :O2Q :O2O3S :Q  Q /Q ,Q 2f;O1S BQ 2f0O1O3h02s2W0Q  Q /Q +Q  Q ,O2Q !Q #f0Q $Q %f0O1Q &Q 'O1S FO2S CO2Q CO2Q 5Q  Q ,f6f5O4O3Q /Q  f7Q 6Q  Q ,Q !Q #f1Q $Q %f1O1Q &Q 'O1O2S CO2Q CO2O3O3Q /Q ,Q 2f2O1Q 2Q 6Q  Q ,Q 5Q  Q ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState8set_headS Cp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState8set_prevS Dp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState9set_ins_hS IQ #f2Q $Q %f2O1Q &Q 'O1S JO2S KO2S Lp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel9DeflateLz;update_hashS MQ Lp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState8ds_ins_hS NQ LO1p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_getS OQ ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState9ds_windowS PQ LO1Q $Q KQ 4p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState9MIN_MATCHS LQ JO2O2O3O3S JO2S Qp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_setS RQ ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState7ds_prevS SQ QO1p/C56Stdlib6ZArith6BinInt1Z4landS TQ Kp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState9ds_w_maskS UQ QO1O2Q OQ ,p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState7ds_headS VQ QO1Q JO3S QO4O2S WQ RQ ,Q VQ WO1Q Jp/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface6wrap16S JQ KO1O4O2Q QO4O3O1O3h02E2]0h01E]0f:Q ,Q =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q =Q ,Q =Q =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q =Q =Q =Q =Q =Q =Q ,Q ,Q ,Q =Q =Q ,Q ,Q =Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q ,Q >Q ?Q >O1Q ?Q >O1Q ?Q >O1Q ?Q >O1Q @Q /Q +Q  Q ,O2Q !Q #Q Afqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsS +Q $Q %Q +O1Q &Q 'O1O2S +O2Q +O2Q 5Q  Q ,p+02;p+02:O4O3Q /Q  p+02<Q 6Q  Q ,Q !Q #Q Afrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1fsOsS +Q $Q %Q +O1Q &Q 'O1O2S +O2Q +O2O3O3Q -Q ,Q 2Q 6Q  Q ,Q 5Q  Q ,Q CQ DQ IQ #Q Afsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2ftOsS AQ $Q %Q AO1Q &Q 'O1S 'O2S &O2S AQ MQ AQ NQ AO1Q OQ ,Q PQ AO1Q $Q &Q 4Q LQ 'O2O2O3O3S 'O2S LQ RQ ,Q SQ LO1Q TQ &Q UQ LO1O2Q OQ ,Q VQ LO1Q 'O3S LO4O2S OQ RQ ,Q VQ OO1Q 'Q JQ &O1O4O2Q LO4O3O1O2h02E2W0h01EW0h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0u1di0f9ds_statusi0\>ds_pending_bufi0^Cds_pending_buf_sizei0_>ds_pending_outi0[:ds_pendingi0r7ds_wrapi0?9ds_gzheadi0@:ds_gzindexi0X9ds_methodi0N=ds_last_flushi0n9ds_w_sizei0l9ds_w_bitsi0m9ds_w_maski0o9ds_windowi0q>ds_window_sizei0`7ds_previ0E7ds_headi0K8ds_ins_hi0D<ds_hash_sizei0A<ds_hash_bitsi0B<ds_hash_maski0C=ds_hash_shifti07>ds_block_starti0S?ds_match_lengthi0c=ds_prev_matchi0RBds_match_availablei0i;ds_strstarti0T>ds_match_starti0Q<ds_lookaheadi0b>ds_prev_lengthi0VCds_max_chain_lengthi0WAds_max_lazy_matchi0O8ds_leveli0g;ds_strategyi0>=ds_good_matchi0Y=ds_nice_matchi0=?ds_dyn_ltree_fci0<?ds_dyn_ltree_dli0;?ds_dyn_dtree_fci0:?ds_dyn_dtree_dli06=ds_bl_tree_fci05=ds_bl_tree_dli0M=ds_l_max_codei08=ds_d_max_codei04>ds_bl_max_codei03;ds_bl_counti0G7ds_heapi0H;ds_heap_leni0I;ds_heap_maxi098ds_depthi0P>ds_lit_bufsizei0k;ds_sym_nexti0j:ds_sym_endi0Z:ds_opt_leni0e=ds_static_leni0U:ds_matchesi0L9ds_inserti019ds_bi_bufi02;ds_bi_validi0J=ds_high_wateri0d;ds_self_blki0p=ds_window_blki0a;ds_prev_blki0F;ds_head_blki0]Bds_pending_buf_blki0h7ds_strmn0110u0101s110f10\10^10_10[10r10?10@10X10N10n10l10m10o10q10`10E10K10D10A10B10C10710S10c10R10i10T10Q10b10V10W10O10g10>10Y10=10<10;10:10610510M10810410310G10H10I10910P10k10j10Z10e10U10L10110210J10d10p10a10F10]10h00hf1f0O2Q /Q ,Q 9Q 2Q :O1O3ef5f0O6h02E2b0Q /Q ,Q 2f9O1S :Q 2f4O1S LO3p/C47Corelib4Init5Logic6eq_indQ ,Q 9Q ,Q /Q  Q .Q  Q 0Q 1Q 2Q 3f6Q 4f0Q FO2O2S 9O1Q 7O2O1Q 8f<Q 9O2Q 9n0100000020000Q .Q  Q 0Q 1Q 2Q 3f6Q 4Q BQ FO2O2S FO1Q 7O2O1Q 8f<Q FO2Q Fn0100000020000O3h01zW0Q -Q  Q .Q  Q 0Q 1Q 2Q 3f5Q HO2S HO1Q 7O2O1Q 8f;Q HO2Q Hn0100000020000O2Q ;f0O6h01Hb0Q /Q  Q .Q  Q 0Q 1Q 2Q 3f4Q 4Q LQ <O2O2S LO1Q 7O2O1Q 8f:Q LO2Q Ln0100000020000Q .Q  Q 0Q 1Q 2Q 3Q GQ 4Q :Q <O2O2S <O1Q 7O2O1Q 8f:Q <O2Q <n0100000020000O3eQ Ef0O6h01Eb0h01Hb0h01EW0h02hhW0h02s2W0f1f0O2i001pi0u1di0s1zn200110000012110u10sf0O1h01Eb0h01pb0Q /Q  Q 8p/K47Corelib4Init9Datatypes3nat02f1O1f0O2S EQ .Q  Q 0Q 1Q 2Q 3Q 6Q  Q ,Q !Q *Q )O2O3Q 4Q 2f0O1Q (O2O2S (O1Q 7O2O1Q 8f1Q (O2Q (n0100000020000O3eQ /Q  Q Ep/c:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel=DeflFastModel5istepf0O1Q  Q .Q  Q 0Q 1Q 2f0O1Q 7O2O1Q 8f2f0O2f0n0100000020000h02s'b0O3eh01sW0h01fW0o")).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma set_match_start_twice : forall s a b, set_match_start (set_match_start s a) b = set_match_start s b.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  p/I47Corelib7Numbers7BinNums1Z00S !Q !Q  p/I47Corelib4Init5Logic2eq00Q  p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState?set_match_startS #Q #f0f2O2f1O2Q #f0f1O2O3f2Q !p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS $Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q $Q !Q $Q $Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q $Q $Q $Q $Q $Q $Q !Q !Q !Q $Q $Q !Q !Q $Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blkS !p/I47Corelib4Init9Datatypes6option00S $Q !O1Q $Q !O1Q $Q !O1Q $Q !O1p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00p/K47Corelib4Init5Logic2eq01Q  Q #p/K:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsp+026O2O2h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0001s010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gh01bW0h01aW0h01sW0o")).
Qed.
Lemma set_match_start_self : forall s, set_match_start s (ds_match_start s) = s.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  Q  p/I47Corelib4Init5Logic2eq00Q  p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState?set_match_startf0p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_match_startf0O1O2f0O3f0p/I47Corelib7Numbers7BinNums1Z00S !p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q !Q #Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q #Q #Q #Q #Q #Q !Q !Q !Q #Q #Q !Q !Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !p/C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blkS !p/I47Corelib4Init9Datatypes6option00S #Q !O1Q #Q !O1Q #Q !O1Q #Q !O1p/I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00p/K47Corelib4Init5Logic2eq01Q  p/K:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsO2h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0001s010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gh01sW0o")).
Qed.

Lemma longest_match_body_shape : forall s0 v cur cl bl nm lim se1 se,
  exists v', fst (fst (fst (fst (fst (fst (longest_match_body (set_match_start s0 v) cur cl bl nm lim se1 se)))))) = set_match_start s0 v'.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##UDp'0h02v'h11bi001bh21dh32blh42clh53curh63limh72nmh82s0h92seh:3se1h;1vi018best_leni023brki031pi042p0i052p1i061si078scan_endi089!s2'1i091xp;2p;1p;3p;6p;8p;4p;5g01;@j22Tg00V]j1>!s/#X8j24Tg018Kj2N!s/$hj1M!sA#3;j1X!s/#N8j2<!sA#>Aj2S!s/#01j1?!s/#1NR0j2F!s1#6Tj1L!sU#2Vj1\!sU$^j2:!s/#?;j2U!sA#^Bj1R!s/#_[j1Q!sA$Xj3Z!s8#1[j6W!s8#A@j8b!s8#gfj3O!s/#eCj4;!sA#Baj5a!s8#5hj2V!s/#J;j1`!tC$9j3J!s/#4Vj3Y!sS#D;j2_!sS$0j2^!s8$Uj4]!s8#?NR1f1R2f0R33Op=6g00jLR4P1P2P3C;p=Bf4R5P1f3R6P1f2R7P2C;!sA%7P2g00DAR8P3!s{#oR9!s=#8g01EOR:,43p=E%L3#L!s$#p=Df6R;f5R<P51467!t0#Da'<,<:p=CP2P!sm$0Da!sk#9P6P1P7AO12!t:$TP6P8P7!tf'P!t8$5!s7,p=31V239O17p=P1<23#`p==g00B\,N3#Mp=AAJ7829J619J519J<19J;19J41=Y!ty#11_13p=0%R7%Q3,V25O1p=@!s2%p=[!t`$!v8#!uy-KAY423p=G1^!si#I!sD%P3C]p=Hf8R9f7R:'2R=#>R>14;5R?'6/!t^#!wC#lR@#XRA,<?,6>/N2#M'S16>;%?=R=,6>'N!s8$4;A,6>14=A!s:+P8P81F41R>1F>1R=1F=1R?1F?1RB1FB1RCP0P?!sJ#C8RD!s-#?8REP2P=P>f;RFf:RG'2RH/B:P5P6D7RI,8?RJP8PE%?HRK#ERLg01Fj#L#D!s$1RM%>HRNPK%\!u5#@f9RO/4@PLFCRL,::!sj#1U;L!t:#12HORP/BLRQ!t6%,9?P?!s@#PQPN14KLRL/<ACT16NLC5n010!s#$20001PJ!s6-100!sD20P=P1PDP2P0P>!s0+4!s0&8PDP;PCPB!tU$B23P7P5D7RJfARL53?f@RNC5!sM#f=RK%R2RQ%Q2RR7PLRS'!u;#D1=NART#AA3?JSRS=3BTRT,9C18CT!tZ00!t6$SPN!u82!u$#1!s0$!u$$n20!s6#5!s2#211061!s:+4!s:'5108!s:&3!s:'4107!s:&9!s:'310212F3RNF1X01#0P3A@O:O,:!|6#8P>P=P?PBPC!v#$2!uE%OARS#ART!wH%f<RU/2FRV/B9P<!v;$W%RU1[GUCTRX=3BSRY,9CRZ18CYRY!ui6XPOC5RX!s@112U3R[!te+1=:AR\#AR]!tg8?!y=%KUR^POP;CKP<A@KFKR_D7R`1=GARa53BRb!tX#c18CbRb!t>3K3Rd!t>,GV[X01%IH7HGRe!t?-ZP!td'eP!s>/Y!s>,!ww$!t$+b11GHNX0112GORY#I7HO!s^-CPBA@FOFRZ93?IP9C5PN!so21!zx%b1!un1A@Y9YRf,:!z?$P]!{y&YP;P6CKP7PfD7Rf=3B\R\!z/%\!wD6fP:!z/312G3!tQ'12O9Rf#?R\#ER]PM%>fP\P@14:@P]FC,:<!wW2!#38#PD!}v#!yH$E%?VR]#ER\!sc#VRgP]!se#G@P\FCR\,U:!x&%VGRh/B\Ri!y\&j!~C#!uF#i14]\R\/<A,6g16g\D7R\,8?!~#118?W!~G1!~9KfBRW93?JPL!~$&>RgAPQWRR]!}x'LARi!}x%]R]=3BiRi!vo%i!vo6]PL!#1x~!}x5P!|5,%?YRL!wo'YPL!w0#9!wo%U!woA!wJ$^F%?^RE!sg'^RLPE!si#F@RY!sk#R]'BRiP;P<!#7&-iPL14E]R]!#7&%L]!#7&3!wQKCR0!wQ$W!wQ&?R]APQ0RR0!wQ'WARR!wQ%0R0=3BRRR!wQ%R!wQ60!so#!#'Q~!wQ4!#3H+P412FORW1G2d!s9$X2412UGR0/G[X01RR%IW7HO%0RePPAZFGORREW!~x23?jGPOC5!#3{,4PW!~f11::_!s-#%AaRW!wZ&2%?KRj#ERJ!x7#KRQPjP@PYPJFCRJ14jJRj!|_$QRYCK16QjRjP_D7RQ=3BaRa!vq%a!|_01!vq$QPG!vq0!s>#!uk'!uX#:<Z!#91<FARZ#A!#7T&gURQ%?gRa#ERL!tu#gREPa!z-#U!#>F%14a!#=q$,6E!tu#ELA@gUgRLD7RE=3BZ!tx$Ri!tz#R!t|7EPF!t|312g3RE!wm,T!t}8B!ts']K%?]Rk#ERl!tq#]RMPk!tq#K@PlFCRl'B14klRl!ts$M16MlD7A@]K]1=UAD7RU!vi%U!tS3]3!#9b,QE!#8m#KFRQ#I7HFR]!t_-iPE!xj+!s>/a!s>,!#8v/1b11GQd!#:\#07HG!yh1!#An'JPYCKP!xd$!xA#!x3+!ss4PPP!zV1!#9q#hGhRh,:;!vN$TA3?\hRh!#>+#S!uh%S!wU6h!{1#!s>2[!tF;A@G9G!#:{$!ye8PWPcPb!~T6`!za2!s>#!#=p,=9ARA#AR`!xgAgK/BGP:P;D7PLPZD7RZ!uO%Z!t%2E!x7-^!w=%V!x2#F!t&-c!v},P!s>/b!w=40!#>s&!#?C/X!vE:!#>R5HOHRH!#=,$DP`A3?IHRH=3BARA!u6%A!vQ6HP9!vQ4N!w_;!y74!tP,f!vO#P<P5P6P7P2Gb12O!#?1'X91X:1X61X71X31X41X51X;1X84o"). Qed.

Lemma longest_match_loop_shape : forall f s0 v cur cl bl nm lim se1 se,
  exists v', fst (longest_match_loop f (set_match_start s0 v) cur cl bl nm lim se1 se) = set_match_start s0 v'.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##I]p'0h02v'h11zi001zh22E1h31pi011ph41bi021bh52blh62clh73curh81fh93limh:2nmh;2s0h<2seh=3se1h>1vh?2s1h@2IHhA2a1hB2b1hC3bl1hD2c1hE4conti03!s-$hF2d1hG1ehH2v1i048best_leni05<chain!s3#gthi069cur_matchi071di082p0i092p1i0:2p2i0;2p3i0<1si0=8scan_endi0>9!s2'1i0?1xp;2p;9p;4p;8p;6p;1p;3g01;@j21Tg01GIl93Tg0050j2?!s8#DUj4>!s/#Hjl9D!s/#1NR0j26!s1#A@j8<!sU#1[j6G!s8#6Tj1F!s/#JUj4E!sA#29j30!s/#4Vj3=!sy$;R1j2C!s:#eCj4:!s/#jLR2g00?NR3f1R4502f0R53=p=81C35p=2A=245p=Af6R6f5R7f4R8f3R9f2R:g00DAR;;04703!s%+9023==25p=Bf7R<A09;:90839073906!sI'11455=2p=4P2P3P4P5C:p=;A023:!sB+5P:P;!sB'9P:!sO,@P8P3P9P3P:P4C:!s;%7g019FR=f:R>f9R?f8R@'1RAP<P6P7P8P!si#4M9311?5RB'8X03#2^<3^=3^93^:3^53^63^73^>3^;2RCX8=P31AABX03P<11@<,?2C>g01FjP!t#5/8B!sz$eX<3X=3X93X:3X53X63X73X>3X;2P@!s]1P5M9D1623RD16D3RE16E3RF16F3RG16G3RH!t83G<PBF!t8%P1P3PDPEPFPGPH11>?!t-1G<P>P5G4!u6#0PHP;PDf;R1/1>P!sP0G<P0PG!sr$4P0PF!s0+E!s0+D!s0+2!s0&;PDP>fIRIP4P6P@P5fBfARJP:P8!w+#;45RKn0110300020000n20!s6#;00012010<104!s:&:!s:';10>!s:&9!s:':10=!s:&8!s:'9106!s:&1!s:'8105!s:&?!s:'!tN#?515!vN%5!vL,f<RL/11P!v%0G<PL!vO#f=/1LP!sC0G<16H;!ve'!sl'P5f?RMP9G4!s@+:!vj\ORN!vj+HfGRO!vj&P!#&f~!vfPJ!vf%]!vh#!u\'!v$&A9H45fCRJP<!v'$!sC%9!uyPLfQRL!uy+JRPPI!#%y~!uyBfE;5!uf'^4;!ui$F!ui0@G:4=9H5POP1G!x\,8!x\HSRQ!ua$1P5fLRRfKRS!#%c~!uc-?5I!uN-^13!uQ$E!uQ/PGPF!#3u$D7!uX$SPMG!x1,7!uN<@fURMP4!|H$5fNfMR>!uLv?5>!u81!u;'D!u;3A@E8!u>/NPJG!w\,6!u426fWRJP4!~R$5fPPNP:P?!u2^?5L!tv4!ty'2!w64E!vx$8P9D7!u$-QPOG!w+,<!tv$8fYR0!yT$7P5fRROPL!u&#!txJ?5M!td7!tg%!ta41;6!tc4fVPPG4P211JSRP!ta$9f[!xg$!sR#@fTRKPQP<P6!#8Y$@!tc11105R?!#<q%X?2P;!si$4PM110>R0!sk%P!si/0!si2/8?!#7y$4fXR?PJPS!zm$6P!v%#7P8O9P311?RRR!#>-#?'AX03PS1?2PC>1;R<!sg'e!s~$2!s~'!xg#EGW2XE;XF3XD3XB3XA3XC3!tv#4P5O2!#32/1107100X3D!sC91!sC$E!sC?F!sC?G!sC?H!sC<2P4O1b3W2XH3!sK-0!s#$!sK$?000bG%F1!#@XYX@!#AV#5CEW8o"). Qed.

Lemma longest_match_shape : forall s cur, exists v, fst (longest_match s cur) = set_match_start s v.
Proof.
  (* hand proof (            ,           ): the dsl tree's longest_match calls lm_trips; the replay was for the base *)
  intros s cur. cbv beta delta [longest_match]. cbv zeta.
  match goal with |- context [lm_trips ?m s cur ?a ?b ?c ?d ?e ?f] =>
    destruct (lm_trips_loop m s cur a b c d e f) as [fuel ->];
    destruct (longest_match_loop_shape fuel s (ds_match_start s) cur a b c d e f) as [v X] end.
  replace (set_match_start s (ds_match_start s)) with s in X by (destruct s; reflexivity).
  match goal with |- context [longest_match_loop ?n s cur ?a ?b ?c ?d ?e ?f] =>
    destruct (longest_match_loop n s cur a b c d e f) as [s1 bl] end.
  cbn [fst] in X. exists v. destruct (_ <=? _); exact X.
Qed.

(* [comment removed for export] *)
Definition lm_pre (s : deflate_state) (cur : Z) : Prop :=
  1 <= cur < 2 ^ 32
  /\ 0 <= (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)
  /\ Forall (fun c => 0 <= c < ds_strstart s) (lm_visited s cur)
  /\ (0 <= ds_strstart s /\ ds_strstart s + 258 < arr_len (ds_window s) /\ arr_len (ds_window s) <= 2 ^ 31)
  /\ (0 <= ds_w_mask s < arr_len (ds_prev s) /\ arr_len (ds_prev s) <= 2 ^ 31)
  /\ 0 <= ds_prev_length s <= 258 /\ 0 <= ds_nice_match s <= 258 /\ 0 <= ds_lookahead s < 2 ^ 31
  /\ 0 <= ds_good_match s < 2 ^ 31 /\ 0 <= ds_max_chain_length s < 2 ^ 31 /\ 262 <= ds_w_size s < 2 ^ 31.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition after_tally (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

(* [comment removed for export] *)
Definition dispatch_spec (s : deflate_state) : deflate_state * loop_out :=
  let '(s, bflush) :=
    if Z.leb MIN_MATCH (ds_match_length s) then
      let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s))
                                          (ds_match_length s - MIN_MATCH) in
      let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
      let s :=
        if Z.leb (ds_match_length s) (ds_max_lazy_match s)
           && Z.leb MIN_MATCH (ds_lookahead s)
        then
          let s := set_match_length s (ds_match_length s - 1) in
          let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
          set_strstart s (ds_strstart s + 1)
        else
          let s := set_strstart s (ds_strstart s + ds_match_length s) in
          let s := set_match_length s 0 in
          let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
          set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1)))
      in (s, bflush)
    else
      let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
      let s := set_lookahead s (ds_lookahead s - 1) in
      let s := set_strstart s (ds_strstart s + 1) in
      (s, bflush) in
  after_tally s bflush.

(* [comment removed for export] *)
Definition p1_spec (s : deflate_state) : deflate_state * loop_out :=
  let '(s, hash_head) :=
    if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL) in
  let s :=
    if negb (Z.eqb hash_head NIL)
       && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
    then let '(s, ml) := longest_match s hash_head in set_match_length s ml
    else s in
  dispatch_spec s.

Lemma deflate_fast_body_eq : forall s flush,
  deflate_fast_body s flush =
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
      let s1 := fill_window s in
      if Z.ltb (ds_lookahead s1) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s1, LRet need_more)
      else if Z.eqb (ds_lookahead s1) 0 then (s1, LBreak)
      else p1_spec s1
    else p1_spec s.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflFastModel ()) [] "##B7p'0h01bi001bh15flushh21si011sh32s1i026b!s>$i032bsi045earlyi059hash_headi062mli071oi081ri091xp;1p;2p;3p;4g01P:j13Tg01>^j2@!s/#1NR0j2ATg00ecR1j1H!s<#\4j1=!s/#8Kj27!s/#]Nj2;!s/$lj1L!s/#_Fj2J!s/$hj1Q!s/#01j10!sp#Yoj24!se$hj1[!s8#N8j28!s/#J;j1M!sA#S7j1Z!s/#?;j2G!s/#Wdj2Y!s/#3Oj2F!tk$nj1>!s/#<aj1X!s/#`Jj3W!s/#abj2I!s/#cAj1V!t$#3;j1U!s8#OZj1T!s/#51j2R!sA#X8j2?!s/#nSj2E!s/#V]j1C!s/#gfj3D!s/#\gj2K!s/#UCj1P!s\$Uj3O!v7$Cj45!sw#ddj2S!s/#f;j2]!sA#4Vj3<!s/#50j2B!sA#gVj2\!s/#i7j1N!sA#jLR2f2R3f1R4f0R5C5p=1P2g01jQR6P4P!s8$9g019eR7/G5p=2!sE#0?NR8P5g01Z_R9!sJ#6P2P6!s8$kkR:!s8#:%34R;g01Y@R<'@R=g00DAR>P>1A26R?P0P2%H6R@P?!s9$@RAP5P>PAf3RB#=RC#3RD/@<g01mERE,73';RFg01n[#LRG,J6RH91@C!sY#g00B\RI,7DRJ1J6:R:!s@#%Q6RK!s/#n010!s#$2!s'#!s41A1@BK!s91P1P6P?P51935!tt#P8!tq&8RL%2;%04RM,44%64!s^2!sR#>!sR&>RNP>P21759#[18M5#M%Z4/8<'G';!s|&21Y451F45n200110900012!zl#106P!t+2RM#>R9#2!t4&N%0MRO%XM'8#M18975WM!s?$>P2%>4,8;,I4R9#>R7%V9'G%39#2';!x&#l#URP,87,F9RQ#>#T/RQRQ%0Q/?P'E%09/?7,E9/FIR9%C9%095D8'KR9%P!s6&/?P5D85O9'!vY11!yG#!uC01!uC$!u',CM=D8O,S!tz$18;P!tt#;%0;!tJ$!se4!v&%2!t3-100!w&$!w`$g0207RP#HP?1]4IP1PP!sA#%L5,93!zP$4g021SC5R6n!sq$8!sk#1010300!t868P6n!t@$!yC+!t\6R6!uY65!t-%4!t-'701RP!sN64!u4&!s+#F19CGRF!s2$J%:C!z',PL%2D%0C,4C%6!z~2P!tM9!wN0!w\2!s~/3B#2%0B,4B%6B!t$R1013<P5%=!}Y#3RC/@<174ERE';RD!z:$!t8#!~0$PAP5f4#=R1=1@H!s6#%31R;/7IRMA1@1:!s'#K!}P?P!v]>191G!s0$M%:1RM!vW1;%01,41%61!uUGR1!vY?5<!t<#B?FPJ!uV65#=RJ=1@!uC#JK!u5M%:J!wZ1J!wZ#J,4J%6J!x\U!ts'M1B?1!z~$00!{&%1b0!s63!u90DA1@B!wd$17CIRA!s5#:!#5i5!uQLD19B!w`%A%:B!w^1C!z5[!w\7e!v_13!v_#3,43%63!t+G,B?!v7-1!v7#1\4!}M%=%=4!#7p$%35R=/@</;E195!uN$17=I%:5%N5!v@?b3%N!#7f1!u&#X18X22o"). Qed.

(* [comment removed for export] *)
Lemma deflate_fast_loop_step : forall f s flush,
  deflate_fast_loop (S f) s flush =
    (let '(s', o) := deflate_fast_body s flush in
     match o with
     | LCont => deflate_fast_loop f s' flush
     | LBreak => (s', None)
     | LRet bs => (s', Some bs)
     end).
Proof.
ltac2:(KReplay.run1 (kr_t_DeflFastModel ()) [] "p'0h01fh15flushh21si002bsi011oi022s'i031xp;1p;2p;3p;4g00ecj17Tg011NR0j26Tg01gVj22Tg022mj31Tg01_hj15Tg00eCj40Tg01_Fj23Tg0050j24Tg019Fg00jLR1g00?Ng0207R2#7R3,61R4P0P1g01jQR0P4f1R5f0R6'2P0P4P6f4f2R4715P1P3P5%52C0P1P3P41326C0n011010003000010100n2001103000120102101'4W1W2W0o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
