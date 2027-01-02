(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate FillWinModel
  RefFlushPend1 RefDeflateEnd1 RefDeflateHdrKit RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr4 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6_M_free () := KReplay.lz_vm "##CII:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq00C!tHr;set_pending!t&s?!t&-_buf!t-f6ZIface7arr_set!vF,7Numbers7BinNums1Z!vJu>ds!uEr!t,0:!t,,!vHm5wrap8C56Stdlib6ZArith6BinInt1Z3div!u>s8cs_adler!t#s7ds_strm!uD=powK!y%?2!sD=8positive!sKI3!sKG1!tx=add!xSm3ar!w3g4Prog3blk!#4,19Datatypes6option00!#5Wr5cstrm00K!tH;4list01I4!vo&9micromega:ZM!s1';!w+%!t^$!#6C3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#<l:1!wO=bool!z}?!sF$1!tZA=!tZ0C!z?<4fi!ts/!#5>51C!u976eq_indK!#@K~e01!#48e>Ref!t1&Trl17ta_postC9!t$T3D6S!t|$6_6_free6trl_st".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(*         efl cut: a copy of the image-free definitions of               that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Definition dlive (ds : deflate_state) (f : Z) : Prop :=
  (f = 0 \/ f = 3 \/ f = 4)
  /\ dstat_live (ds_status ds)
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ (cs_avail_in (ds_strm ds) = 0 -> f = 4)
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm ds) = 0)
  /\ (ds_status ds = 42 -> ds_wrap ds = 1 /\ ds_pending ds = 0 /\ ds_strstart ds = 0)
  /\ ds_level ds = 6 /\ ds_strategy ds = 0 /\ ds_w_bits ds = 15
  /\ (ds_wrap ds = 1 \/ ds_wrap ds = -1)
  /\ 0 <= ds_pending ds < 2 ^ 31
  /\ cs_next_in (ds_strm ds) = 0
  /\ 0 <= cs_adler (ds_strm ds) < 2 ^ 32.
Definition bd_st (X : deflate_state) : deflate_state :=
  let s := tr_stored_block X None 0 0 in
  let s := clear_hash s in
  if ds_lookahead s =? 0 then set_insert (set_block_start (set_strstart s 0) 0) 0 else s.
Section Stages.
Variables (ds : deflate_state) (f : Z).
Definition X1 : deflate_state := set_last_flush ds f.
Definition X2 : deflate_state := flush_pending X1.
Definition X3 : deflate_state := if ds_pending ds =? 0 then X1 else X2.
Definition X4h : deflate_state := flush_pending (hdr_st X3).
Definition X4 : deflate_state := if ds_status ds =? 42 then X4h else X3.
Definition X5 : deflate_state := fst (deflate_slow X4 f).
Definition BS : block_state := snd (deflate_slow X4 f).
Definition X6 : deflate_state := bst_st X5 BS.
Definition X6d : deflate_state := bd_st X5.
Definition X6f : deflate_state := flush_pending X6d.
Definition X7 : deflate_state := if blocks_cond X4 f then X6 else X4.
Definition X8 : deflate_state := flush_pending (trl_st X7).
Definition live_tail (X : deflate_state) : deflate_state * Z :=
  if negb (f =? 4) then (X, Z_OK)
  else if ds_wrap X <=? 0 then (X, Z_STREAM_END)
  else let X8 := flush_pending (trl_st X) in (t2_st X8, if ds_pending X8 =? 0 then Z_STREAM_END else Z_OK).
Definition live_core : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm X2) =? 0) then (set_last_flush X2 (-1), Z_OK)
  else if (ds_status ds =? 42) && negb (ds_pending X4h =? 0) then (set_last_flush X4h (-1), Z_OK)
  else if blocks_cond X4 f then
    match BS with
    | finish_done => live_tail X6
    | block_done => (if cs_avail_out (ds_strm X6f) =? 0 then set_last_flush X6f (-1) else X6f, Z_OK)
    | _ => (if cs_avail_out (ds_strm X6) =? 0 then set_last_flush X6 (-1) else X6, Z_OK)
    end
  else if f =? 0 then (X4, Z_OK) else live_tail X4.
End Stages.
End FXG.
Global Strategy expand [X1 X2 X3 X4h X4 X5 BS X6 X6d X6f X7 X8 live_tail live_core bd_st].
Global Strategy expand [hdr_st pend_pc bst_st  bc64_cond    trl_st t2_st  Defl6_2_free.avail_pc].
Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Safe.
Variable SSAFE : deflate_state -> Z -> Prop.
Definition fp_pre6 (PBL : Z) (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + ds_pending X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 31 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.
Definition G3 (ds : deflate_state) (f : Z) : Prop :=
  ds_pending ds <> 0 -> cs_avail_out (ds_strm (X3 ds f)) <> 0.
Definition G4 (ds : deflate_state) (f : Z) : Prop :=
  G3 ds f /\ (ds_status ds = 42 -> ds_pending (X4h ds f) = 0).
Definition G7 (ds : deflate_state) (f : Z) : Prop :=
  G4 ds f /\ ((blocks_cond (X4 ds f) f = false /\ f <> 0) \/ (blocks_cond (X4 ds f) f = true /\ BS ds f = finish_done)).
Definition dsafe6 (ds : deflate_state) (f : Z) : Prop :=
  let PBL := ds_lit_bufsize ds * 4 in
  dlive ds f
  (* [comment removed for export] *)
  /\ (ds_pending ds <> 0 ->
        fp_pre6 PBL (X1 ds f)
        /\ 0 <= cs_avail_out (ds_strm (X2 ds f)) < 2 ^ 31 /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
        /\ ds_status (X2 ds f) = ds_status ds /\ cs_avail_in (ds_strm (X2 ds f)) = cs_avail_in (ds_strm ds))
  (* [comment removed for export] *)
  /\ (ds_status ds = 42 ->
        2 <= PBL /\ fp_pre6 PBL (hdr_st (X3 ds f))
        /\ 0 <= ds_pending (X4h ds f) < 2 ^ 63 /\ ds_status (X4h ds f) = 113)
  (* [comment removed for export] *)
  /\ 0 <= cs_avail_in (ds_strm (X4 ds f)) < 2 ^ 31 /\ 0 <= ds_lookahead (X4 ds f) < 2 ^ 31 /\ 0 <= ds_status (X4 ds f) < 2 ^ 31
  /\ ds_level (X4 ds f) = 6 /\ ds_strategy (X4 ds f) = 0
  /\ (ds_status ds = 666 -> cs_avail_in (ds_strm (X3 ds f)) = 0)
  /\ - 2 ^ 31 <= ds_wrap (X3 ds f) < 2 ^ 31 /\ ds_wrap (X3 ds f) <> 0
  (* [comment removed for export] *)
  /\ (G4 ds f -> blocks_cond (X4 ds f) f = true ->
        SSAFE (X4 ds f) f /\ 0 <= cs_avail_out (ds_strm (X5 ds f)) < 2 ^ 31
        /\ (BS ds f = block_done ->
              f = 3 /\ BINV PBL (X5 ds f) /\ ds_pending (tr_stored_block (X5 ds f) None 0 0) <= PBL
              /\ fp_pre6 PBL (X6d ds f) /\ 0 <= cs_avail_out (ds_strm (X6f ds f)) < 2 ^ 31
              /\ 0 <= ds_lookahead (X5 ds f) < 2 ^ 31 /\ ds_hash_size (X5 ds f) = 32768
              /\ ds_w_size (X5 ds f) = 32768 (* [comment removed for export] *)))
  (* [comment removed for export] *)
  /\ (G7 ds f ->
        (ds_wrap (X7 ds f) = 1 \/ ds_wrap (X7 ds f) = -1)
        /\ 0 <= ds_pending (X7 ds f) /\ ds_pending (X7 ds f) + 4 <= PBL /\ 0 <= cs_adler (ds_strm (X7 ds f)) < 2 ^ 32
        /\ (f = 4 -> 0 < ds_wrap (X7 ds f) ->
              fp_pre6 PBL (trl_st (X7 ds f))
              /\ (ds_wrap (X8 ds f) = 1 \/ ds_wrap (X8 ds f) = -1) /\ 0 <= ds_pending (X8 ds f) < 2 ^ 63
              /\ 0 <= cs_total_in (ds_strm (X7 ds f))))
  (* [comment removed for export] *)
  /\ 0 <= arr_len (cs_input (ds_strm ds)).
End Safe.
End FXG.
Global Strategy expand [fp_pre6 dsafe6 dlive G3 G4 G7].
Ltac peq := cbv beta iota zeta; apply (f_equal2 pair); [exact eq_refl | reflexivity].
Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Lemma zhdr0_small : forall X, ds_w_bits X = 15 -> ds_level X = 6 -> ds_strategy X = 0 -> ds_strstart X = 0 -> zhdr0 X = 30848.
Proof. intros X A B C D. unfold zhdr0. rewrite A, B, C, D. reflexivity. Qed.
Lemma zhdr_small : forall X, ds_w_bits X = 15 -> ds_level X = 6 -> ds_strategy X = 0 -> ds_strstart X = 0 -> zhdr X = 30876.
Proof. intros X A B C D. unfold zhdr. rewrite (zhdr0_small X A B C D). reflexivity. Qed.
Lemma hdr_st_eq : forall X,
  ds_pending X = 0 -> ds_strstart X = 0 -> ds_w_bits X = 15 -> ds_level X = 6 -> ds_strategy X = 0 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  zlib_s3_spec X = hdr_st X.
Proof.
  intros X Hp Hs Hw Hl Hst Ha.
  rewrite (zlib_s3_spec_eq X ltac:(lia) Ha), (zhdr_small X Hw Hl Hst Hs).
  unfold zl_s3, zl_s2, zl_s1, put_byte, hdr_st, adler32_init, BUSY_STATE. change (30876 / 2 ^ 8) with 120.
  destruct X; cbn -[arr_set wrap8 Z.add] in Hp, Hs |- *. subst. cbn [Z.eqb negb Z.add]. reflexivity.
Qed.
Lemma trl_st_eq : forall X, ta_post X = trl_st X.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_M_free ()) [] "##oJp%1p%2p'2p'3g0000S10Q10g001PS11!s1&jS12g003FS13Q12Q!s+1f0g004fS14g0068S15g006VS16f0O1g0085S17!s2&9PS18g00:`S19g00;=S1:g00<VS1;f0O1O1S1<g00=nS1=g00>KS1>g00>iS1?g00?NS1@!sM%AQ1>Q1?!s%%g00@3S1BQ!sD%!s$&2S1CO2O1O4S1DO2S1Eg00@XS1FQ17Q1EO1!sj$@O1O2O2S1GQ14Q15Q16Q1GO1!sK$!s-$8Q19Q1<Q1=Q!tF1!s%$!t_&HO1S1I!tG'JO2O1S1KO4O2S1LQ!tB&L!tB3M!tB-M!tB&M!tB9I!t$%N!t$%O!t$%P!t$'P!t$3Q!t$-Q!t$&Q!t$&<O1S1R!sh%S!sh'S!sh1Q!x]7Q12f0!sW%f0!sV/S1TO2Q1DO2!sD/AO2S1UO2!tY'DQ1TQ1KO4S1V!sP1>Q!x++S1WO2S1X!s],VQ1UQ1OO4S1Y!s]4!w>$Z!u$%!sU%YQ1XQ!uU%O3f0Q!zR$A5S1[!sE$!s%A[!s+'!sSG!s%;[!s%4!sA2!s2+!sn?g00BCS1\g00COS1]Q1\O1Q!s-:g00D1S1^!sa+EIS1_g00EiS1`!sF$FUS1aQ!s3&G5Q15f!x$$bg00GSS1cQ15!sB$H1S1dg00HUS1e!s;'I@S1fg00I_S1gQ1gg00J?S1hg00J_S1i!tD%KJS1j!s1&m!tZ$@O2S1kg00LPS1l!s9$ZO2O3g00M3S1mQ!sV$!s+7kQ!sV&!y{,nO3Q1nO3S1o!s-&p!s-$O4g00MZS1qO7g00N:Q!u/&Q1hO2S1rg00N\f0f2g00ONS1sg00OhS1tg00PHS1uO2Q11Q!s6%hf0f!yf$uO3dg00QT!uH%R3f1O3O4S1vi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!uK$1!s+$Ff0!v-$!{;$!s%&f0!ui,!us/w!s3/x!}b-3pB1123f0foO1i247__arith!tJ$4!t9,n!t95n!t97!s07!ww$RQS1y!ss&o!ss&!uA%0g00RmS1zft!}='!s+3fsfp!#5-&^Q15f3f0i251ci268cs_inputi27:cs_next_ini28;cs_avail!s5$9:cs_out_revi2:<!sC+outi2;;cs_tota!sS%<<!s5+!sE$=6cs_msgi2><cs_data_typei2?8cs_adlern011250001:012612712812912:12;12<12=12>12?S1{Q!#9V&Q1Ffp!wd/|!u_'{Q!#8Y$O4S1}!w:$|!sN/~!sN-!#8#$20!su$Q1~!sN-2!#7]${O1S22O4frfqf0fofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2OsQ!xY5}!u}&AO2S23Q!u@&fpQ1WO2S24Q!u2'!s<&ZO2!u:~!u:FO3i2@1z!}K$@!u9$_Q1`O1Q!#5}%Q1bQ!#5l%Q1d!#3Y+fQ1g!s%$hQ1i!#4_6WO2O3Q1mQ1pO4Q1qO7Q1rQ1v!#34$!#3$$!~w%!~o9WO2Q1x!~6-pO1!~'3o!sM&!~$'o!}vAS25O3Q!}t%24!}m+Q1zfu!}h<tfq!}h04f0!|/N26!|/0q!t[/7!s~&26!|/,28Q1FQ27!sN/9!sN-!|/&:O4f0Q18Q26O1S2;O4fsfr!t0&ZO2S2<fp!yo~!yoB!|%%!vr1!uP$fq!|%&=Q2:!v1+WO2Q!u:+!u0~!u0HS2>O3!{uuA!{u+o!{uXAO2Q1w!{u-q!{u223Q1~!{E,=!{E0v!{E<ufr!{E05!{EQ?!{E0r!}+/!zr%?!{B-@!zr%!s=&!{1&A!sa+WO2S2B!{<$?O1S2CO4ftfs!sD&!{<$Dfq!y4~!y4B!{<%!vi12@!tm&AO2Q!uB$2BQ!u0+!t~~!t~H!{/,sQ10Q2>O2Q29f0O6i2A1H!yV$AQ21f0O6!s3&1FQ2!#EE,!s@/!yc%!#M':zfr!uc~!ucDf3f2f1f0OsS2E!wi'6Q2EO1Q17!s-$S2F!{Q':Q1;!s:$O1S2G!{&+S2HO2S2I!#Mu$Q2IO!#P_02J!t$-J!t$&!s-$!{<%G!{S&S2!#RS$2!#RS&2!#RS22!#RS,2!#RS%2M!sp0!|-&N!sp%O!sp'O!sp3P!sp-P!sp&!s-$8Q2GO1S2Q!sh%R!sh'RO!#RCGQ2E!x|$F!#:&-SO2Q2H!#<b$2F!#7s%TO!#Q-&2HQ2SQ2KO4S2U!sL,!~8$V!sL,UQ2TQ2NO4S2W!sL,!#Qw-2WQ2VQ!u1%O3ei2B7ds_slid!{8$Bi2C!s7$trm!s7$Ci2DBds_pending_buf_blk!sB$Di2E;ds_head!s;+Ei2F;ds_prev!s;+Fi2G=ds_window!s=+Gi2H;ds_sel!s|,Hi2I=ds_high_water!s=$Ii2J;ds_bi_va!t}'Ji2K9!s;%buf!s9$Ki2L9ds_insert!s9$Li2M:ds_matches!s:$Mi2N=!u_$atic_len!s=$Ni2O:ds_opt!s:+Oi2P:ds_sym_en!tG%Pi2Q;!s:&nex!t6%Qi2R>ds_lit_bufsize!s>$Ri2S8ds_depth!s8$Si2T!vX&p_max!s;$Ti2U!s;+!tK'Ui2V7!s;&!s7$Vi2W!u~$l_coun!tH%Wi2X>!s;%max_cod!tH%Xi2Y=ds_d!s=1Yi2Z=ds_!sT2Zi2[=!sl%tree_dl!s=$[i2\!s=/fc!s=$\i2]?ds_dyn_d!sV/]i2^!s?1!sX&^i2_!s?'l!sX/_i2`!s?1!sX&`i2a=ds_nice!x,%!s=$ai2b=ds_good!s=-bi2c!w[$trategy!s;$ci2d8ds_leve!t<%di2eA!x}$x_lazy!sh-ei2fC!sA&chain_leng!w{&fi2g>!{@'!s>-gi2h<ds_lookahea!y8%hi2i>!z3'_sta!zK&ii2j!ts&!s;,ji2kB!sS+availabl!w\%ki2l=!tE'!ty,li2m?!sY+!t]-mi2n!xz%ock!tG-ni2o!|f$ash_shif!s=%oi2p<!s='mas!};%pi2q!s<+bit!|C%qi2r!s<+!{E+ri2s8!}$%_!tQ%si2t!zs&!v'%ti2u7!u:&!s7$ui2v>!~o,!sr+vi2w9!s>+!s9$wi2x!s9$!tl,xi2y!s9%!ti+yi2z!s9%!sr+zi2{!{L$ast_flus!tk%{i2|9ds_metho!tm%|i2}:ds_gzinde!}D%}i2~9!s:$!u<+~i307ds_wr!}B%30i31:!#5s+!s:$1i32>!#6/,ou!w-$32i33C!#6G1!ty'33i34>!sC1!s>$4i359!#4T%u!u_$35!#>M~!#>MNi361dn011360101s113513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B!#\c'TM!#ms%Ugf0O1O3ei371X!wN$7o").
Qed.
Lemma t2_st_td : forall X, td_post X = t2_st X.
Proof. reflexivity. Qed.
Lemma bst_body : forall s f,
  (snd (run_compress_func s f) = block_done -> f = 3) ->
  blocks_body s f =
    (let X5 := fst (run_compress_func s f) in let bs := snd (run_compress_func s f) in let X6 := bst_st X5 bs in
     match bs with
     | finish_done => (X6, None)
     | block_done => (let X6f := flush_pending (bd_st X5) in
                      if cs_avail_out (ds_strm X6f) =? 0 then (set_last_flush X6f (-1), Some Z_OK) else (X6f, None))
     | _ => (if cs_avail_out (ds_strm X6) =? 0 then set_last_flush X6 (-1) else X6, Some Z_OK)
     end).
Proof.
  intros s f Hbd. unfold blocks_body. destruct (run_compress_func s f) as [X5 bs]. cbn [fst snd] in *.
  unfold bst_st. destruct bs; cbn [block_state_eqb orb]; try reflexivity.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  rewrite (Hbd eq_refl). unfold Z_PARTIAL_FLUSH, Z_BLOCK, Z_FULL_FLUSH, bd_st.
  generalize (tr_stored_block X5 None 0 0). intro T.
  cbn [Z.eqb Pos.eqb negb]. reflexivity.
Qed.
Lemma run_compress_func_slow : forall s f, ds_level s = 6 -> ds_strategy s = 0 -> run_compress_func s f = deflate_slow s f.
Proof. intros s f A B. unfold run_compress_func. rewrite A, B. reflexivity. Qed.
Lemma X1_keeps : forall ds f,
  ds_status (X1 ds f) = ds_status ds /\ ds_wrap (X1 ds f) = ds_wrap ds /\ ds_pending (X1 ds f) = ds_pending ds
  /\ ds_strstart (X1 ds f) = ds_strstart ds /\ ds_w_bits (X1 ds f) = ds_w_bits ds /\ ds_level (X1 ds f) = ds_level ds
  /\ ds_strategy (X1 ds f) = ds_strategy ds /\ ds_strm (X1 ds f) = ds_strm ds.
Proof. intros ds f. unfold X1. destruct ds; repeat split; reflexivity. Qed.
Lemma core_tail_live : forall X f,
  (f = 4 -> 0 < ds_wrap X -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X) /\ (ds_wrap X = 1 \/ ds_wrap X = -1)) ->
  core_tail X f = live_tail f X.
Proof.
  intros X f H. unfold core_tail, live_tail, Z_FINISH.
  destruct (Z.eqb_spec f 4) as [Ef|Ef]; cbn [negb]; [| peq].
  destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [peq|].
  destruct (H Ef Hw) as (Ha & Ht & Hw1).
  rewrite (deflate_trailer_eq X Ha Ht). cbv zeta.
  replace (ds_wrap X =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite trl_st_eq, pending_td_post, t2_st_td.
  destruct (ds_pending (flush_pending (trl_st X)) =? 0); peq.
Qed.
Lemma blocks_live : forall X f,
  ds_level X = 6 -> ds_strategy X = 0 ->
  (blocks_cond X f = true -> snd (deflate_slow X f) = block_done -> f = 3) ->
  (let X7 := if blocks_cond X f then bst_st (fst (deflate_slow X f)) (snd (deflate_slow X f)) else X in
   ((blocks_cond X f = false /\ f <> 0) \/ (blocks_cond X f = true /\ snd (deflate_slow X f) = finish_done)) ->
   f = 4 -> 0 < ds_wrap X7 -> 0 <= cs_adler (ds_strm X7) < 2 ^ 32 /\ 0 <= cs_total_in (ds_strm X7) /\ (ds_wrap X7 = 1 \/ ds_wrap X7 = -1)) ->
  match blocks_or_idle X f with
  | FrontRet s' rc => (s', rc)
  | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
  | FrontIdle s' => core_tail s' f
  end
  = if blocks_cond X f then
      match snd (deflate_slow X f) with
      | finish_done => live_tail f (bst_st (fst (deflate_slow X f)) (snd (deflate_slow X f)))
      | block_done => (if cs_avail_out (ds_strm (flush_pending (bd_st (fst (deflate_slow X f))))) =? 0
                       then set_last_flush (flush_pending (bd_st (fst (deflate_slow X f)))) (-1)
                       else flush_pending (bd_st (fst (deflate_slow X f))), Z_OK)
      | _ => (if cs_avail_out (ds_strm (bst_st (fst (deflate_slow X f)) (snd (deflate_slow X f)))) =? 0
              then set_last_flush (bst_st (fst (deflate_slow X f)) (snd (deflate_slow X f))) (-1)
              else bst_st (fst (deflate_slow X f)) (snd (deflate_slow X f)), Z_OK)
      end
    else if f =? 0 then (X, Z_OK) else live_tail f X.
Proof.
  intros X f Hlv Hsg Hbd Htr. unfold blocks_or_idle, Z_NO_FLUSH. cbv zeta in Htr.
  destruct (blocks_cond X f) eqn:Ebc.
  - rewrite (bst_body X f) by (rewrite run_compress_func_slow by assumption; exact (Hbd eq_refl)).
    rewrite (run_compress_func_slow X f Hlv Hsg). cbv zeta.
    destruct (snd (deflate_slow X f)) eqn:Ebs; [peq | | peq |].
    + (* [comment removed for export] *)
      pose proof (Hbd eq_refl eq_refl) as Ef3.
      destruct (cs_avail_out (ds_strm (flush_pending (bd_st (fst (deflate_slow X f))))) =? 0) eqn:Eao; [peq|].
      unfold core_tail, Z_FINISH. rewrite Ef3. cbn [Z.eqb Pos.eqb negb]. peq.
    + cbv beta iota zeta. apply (core_tail_live _ f). intros Ef Hw. exact (Htr (or_intror (conj eq_refl eq_refl)) Ef Hw).
  - destruct (Z.eqb_spec f 0) as [Ef0|Ef0]; [peq|]. apply (core_tail_live _ f). intros Ef Hw. exact (Htr (or_introl (conj eq_refl Ef0)) Ef Hw).
Qed.
Section Live.
Variable SSAFE : deflate_state -> Z -> Prop.
Theorem core_live : forall ds f, dsafe6 SSAFE ds f -> deflate_core ds f = live_core ds f.
Proof.
  intros ds f HS.
  destruct HS as (HL & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct HL as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite deflate_core_front.
  (* [comment removed for export] *)
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec, deflateStateCheck, Z_BLOCK, Z_FINISH, FINISH_STATE, INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE.
    destruct Hstat as [E|[E|E]]; rewrite E; cbn [Z.eqb Pos.eqb orb negb andb];
      (replace (5 <? f) with false by (symmetry; apply Z.ltb_ge; lia));
      (replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia)); cbn [orb];
      (replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; lia)); try reflexivity.
    replace (f =? 4) with true by (symmetry; apply Z.eqb_eq; apply Haif; apply H666; exact E). reflexivity. }
  unfold front_spec. rewrite E1.
  (* [comment removed for export] *)
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds). fold (X2 ds f).
  change (cs_avail_in (ds_strm (X1 ds f))) with (cs_avail_in (ds_strm ds)).
  unfold live_core.
  assert (KX3 : forall s : deflate_state,
    ds_status s = ds_status ds -> cs_avail_in (ds_strm s) = cs_avail_in (ds_strm ds) ->
    (if (ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)
     then let '(s0, rc) := err_return s Z_BUF_ERROR in F2Ret s0 rc
     else if ds_status s =? FINISH_STATE then F2Fin s else F2Hdr s)
    = (if ds_status ds =? 666 then F2Fin s else F2Hdr s)).
  { intros s Es Ea. rewrite Es, Ea. unfold FINISH_STATE.
    destruct (Z.eqb_spec (ds_status ds) 666) as [E6|E6]; cbn [andb]; [| reflexivity].
    rewrite (proj2 (Z.eqb_eq _ _) (H666 E6)). reflexivity. }
  (* [comment removed for export] *)
  assert (TAIL : forall X3v : deflate_state, G3 ds f -> X3v = X3 ds f ->
    match match (if ds_status ds =? 666 then F2Fin X3v else F2Hdr X3v) with
          | F2Ret s' rc => FrontRet s' rc
          | F2Hdr s' => match f3_spec s' with (s'', Some rc) => FrontRet s'' rc | (s'', None) => blocks_or_idle s'' f end
          | F2Fin s' => blocks_or_idle s' f
          end with
    | FrontRet s' rc => (s', rc)
    | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
    | FrontIdle s' => core_tail s' f
    end
    = if (ds_status ds =? 42) && negb (ds_pending (X4h ds f) =? 0) then (set_last_flush (X4h ds f) (-1), Z_OK)
      else if blocks_cond (X4 ds f) f then
        match BS ds f with
        | finish_done => live_tail f (X6 ds f)
        | block_done => (if cs_avail_out (ds_strm (X6f ds f)) =? 0 then set_last_flush (X6f ds f) (-1) else X6f ds f, Z_OK)
        | _ => (if cs_avail_out (ds_strm (X6 ds f)) =? 0 then set_last_flush (X6 ds f) (-1) else X6 ds f, Z_OK)
        end
      else if f =? 0 then (X4 ds f, Z_OK) else live_tail f (X4 ds f)).
  { intros X3v HG3 EX3.
    assert (E4 : X4 ds f = (if ds_status ds =? 42 then X4h ds f else X3v)) by (unfold X4; rewrite <- EX3; reflexivity).
    assert (E4h : X4h ds f = flush_pending (hdr_st X3v)) by (unfold X4h; rewrite <- EX3; reflexivity).
    assert (BL : forall X, G4 ds f -> X = X4 ds f ->
      match blocks_or_idle X f with
      | FrontRet s' rc => (s', rc)
      | FrontBlocks s' => let '(s2, r) := blocks_body s' f in match r with Some rc => (s2, rc) | None => core_tail s2 f end
      | FrontIdle s' => core_tail s' f
      end
      = if blocks_cond (X4 ds f) f then
          match BS ds f with
          | finish_done => live_tail f (X6 ds f)
          | block_done => (if cs_avail_out (ds_strm (X6f ds f)) =? 0 then set_last_flush (X6f ds f) (-1) else X6f ds f, Z_OK)
          | _ => (if cs_avail_out (ds_strm (X6 ds f)) =? 0 then set_last_flush (X6 ds f) (-1) else X6 ds f, Z_OK)
          end
        else if f =? 0 then (X4 ds f, Z_OK) else live_tail f (X4 ds f)).
    { intros X HG4 ->. unfold X6, X6f, X6d, X5, BS. apply (blocks_live (X4 ds f) f Hlv4 Hsg4).
      - intros Hb Hd. exact (proj1 (proj2 (proj2 (Hblk HG4 Hb)) Hd)).
      - cbv zeta. fold (X5 ds f) (BS ds f). fold (X6 ds f). fold (X7 ds f). intros Hcase Ef Hw.
        destruct (Htl (conj HG4 Hcase)) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr).
        destruct (Htr Ef Hw) as (_ & _ & _ & Hti). exact (conj Ha7 (conj Hti Hw7)). }
    pose proof (X1_keeps ds f) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
    assert (SX3 : ds_status X3v = ds_status ds).
    { rewrite EX3. unfold X3. destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq|Hq]; [exact K1s | exact (proj1 (proj2 (proj2 (proj2 (Hf2 Hq)))))]. }
    destruct Hstat as [E42|[E113|E666]].
    + (* [comment removed for export] *)
      rewrite E42 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      destruct (H42 E42) as (Hw1 & Hp00 & Hss).
      assert (EX3' : X3v = X1 ds f) by (rewrite EX3; unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hp00); reflexivity).
      unfold f3_spec. rewrite SX3. unfold INIT_STATE. cbn [Z.eqb Pos.eqb andb].
      replace (ds_wrap X3v =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite EX3; exact Hw3'). cbn [andb Z.eqb Pos.eqb].
      rewrite SX3. cbn [Z.eqb Pos.eqb].
      rewrite deflate_zlib_header_spec.
      rewrite (hdr_st_eq X3v) by (rewrite EX3'; rewrite ?K1p, ?K1ss, ?K1wb, ?K1lv, ?K1sg, ?K1st; first [assumption | lia]).
      rewrite <- E4h. cbv zeta.
      destruct (Z.eqb_spec (ds_pending (X4h ds f)) 0) as [Hq|Hq]; cbn [negb].
      * destruct (Hh E42) as (_ & _ & _ & Hs113). rewrite Hs113. unfold GZIP_STATE. cbn [Z.eqb Pos.eqb].
        apply BL; [split; [exact HG3 | intros _; exact Hq]|]. rewrite E4, E42, Z.eqb_refl. cbv beta iota. reflexivity.
      * peq.
    + (* [comment removed for export] *)
      rewrite E113 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      unfold f3_spec. rewrite SX3. unfold INIT_STATE, GZIP_STATE. cbn [Z.eqb Pos.eqb andb].
      rewrite SX3. cbn [Z.eqb Pos.eqb andb]. rewrite SX3. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E]|]. rewrite E4, E113. cbn [Z.eqb Pos.eqb]. reflexivity.
    + (* [comment removed for export] *)
      rewrite E666 in SX3 |- *. cbn [Z.eqb Pos.eqb andb].
      apply BL; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E]|]. rewrite E4, E666. cbn [Z.eqb Pos.eqb]. reflexivity. }
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hp0|Hp0]; cbn [negb andb].
  - (* [comment removed for export] *)
    replace ((cs_avail_in (ds_strm ds) =? 0) && (RANK f <=? RANK (ds_last_flush ds)) && negb (f =? Z_FINISH)) with false.
    2:{ symmetry. unfold Z_FINISH. destruct (Z.eqb_spec (cs_avail_in (ds_strm ds)) 0) as [Ea|Ea]; [| reflexivity].
        rewrite (proj2 (Z.eqb_eq _ _) (Haif Ea)). cbn. destruct (_ <=? _); reflexivity. }
    rewrite (KX3 (X1 ds f) eq_refl eq_refl).
    apply TAIL; [intros P; exfalso; exact (P Hp0)|]. unfold X3. rewrite (proj2 (Z.eqb_eq _ _) Hp0). cbv beta iota. reflexivity.
  - (* [comment removed for export] *)
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds f))) 0) as [Ho|Ho]; cbn [negb andb]; [peq|].
    destruct (Hf2 Hp0) as (_ & _ & _ & Es2 & Ea2).
    rewrite (KX3 (X2 ds f) Es2 Ea2).
    apply TAIL; [intros _; unfold X3; rewrite (proj2 (Z.eqb_neq _ _) Hp0); exact Ho|].
    unfold X3. rewrite (proj2 (Z.eqb_neq _ _) Hp0). cbv beta iota. reflexivity.
Qed.
End Live.
End FXG.
