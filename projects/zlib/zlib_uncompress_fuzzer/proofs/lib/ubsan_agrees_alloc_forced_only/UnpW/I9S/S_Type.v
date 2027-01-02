(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx. (* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.I9S Require Import SBase.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S_Type () := KReplay.lz_vm "#$K+I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libNubsan_agrees_alloc_forced_only2IK5IDefs4ictx00!t0~3ist00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4bool00C!uw~sinv!tN25Logic3and!tI~fs3RNG!t,~3WIN!vW~4PRO!u5~s4MODE!w_82or!yI4!s@&eq!wx~fs6t_modeC:!t0s5zspec6zmodel<InflateState4TYPE!t?~!t?46TYPEDOC56Stdlib6ZArith6BinInt1Z2le!w$~5t_cin!{|~3c_nK!#4;>2!sD=8positive01!sKG3!sKG2!t[@1!wM>t!sB<3pow!sC=mul!sC=add!sC=sub!|k~6t_bits!{R~!{R5STORED!tA~!tA45TABL!~/~!~/53BA!uX~!uX54LEN_C!#<@7iffK!#>%@1!txu4UnpW3I9S6S_Type9typedo_st!#:\~measI!~^F0K!#Cc~ctx01I!xk~!xk37codeptr!uN~!#E%%1!x+zConj9elim_treeK!t3}5ctree02!t1~!t1&1!#9Z?3!{m~7N_CODES!#C474True!#C6~s6N_LENSK!tL=!#3v~!#3v%>shiftr_lt_pow2!#5W<l!{=$I4!#<m%9micromega:ZM!s1';!#=&$!tw$!#MN>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!yL>!v>$!uvG3!sj<6option02!wk<8B!sl&C!z\@CZ!sT$Checker_sound!}382eq01!srA=!sr0C!zj<4fin!#F2<6!}3%!#?u78eq_ind_r!sd=modulo!sF<7div_mod!#@|8no!#Hq=div!sC<=mod_pos_bou!uR>!sM$neg!sM25!v<$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3<eq_decidable!{DI5!ss<4land!#Cv~!#Cv%land1_mo!zI93and01K!#AZ~!#AZ:2!tD~!tD=3!#9xA2K!}N@!#9x/2!xrD5Psatz06!sOK!#5@<3nat!sEC1!t5K5!sOK7!v+N!tL7!#<@+3!sD@!#9EE5!sIE!#9AE4!}mI1!#NgA2!#Dd~t_flags!#Vk~t_cout!#]`~t_!t/~!t/%re!t/~s8t_length!t2~8t_offs!u>~!ye$extra!#UE~t_lc!t-~4t_d!t-~!u6$b!u6~4t_db!xQ~7t_ncode!#38~t_nlen!u;~7t_ndis!{q~s7t_shave!xY~4t_nx!u9~7t_w!u9~!t1'nex!#7c~5c_osz!u:~7c_cout!#ud~6t_hold!t0~6t_last!#C2J4!#A4=3Pol!#S,G6!#l|~!#l|3CHECK!}D~4c_W!xr~s6c_cin0!#R_75proj1!#n9~!#n93HE!#oR~!#oR47LENLENS!tB~odel6ZIface7arr_get!uX~!uX5order_a!tB~!tB48CODE!vu$!zw};ctable_li!#9A~s;codes!t4$P!t5~;!uC$!t6%!#|/~!#|/3LENEXT!~B~!~B5DIS!t?~!t?57DIST!u[~!u[75MATCH!#:$~!#:$4OPY_!x7~!x75COPY!#9/<!#V_~5reach!#hh8or02!td89False_!#nk4!u'&!sE$00!va~odel:!va&Inv6tab_ok!#a{~!#a{28codetype!#[F~s3rdc!#dI~!#dI;1!vj~!vj>!#|p~:meas_dec_W!t4~2Wm".
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* [comment removed for export] *)
Ltac mode_consts :=
  cbv [reach codes_liveP HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
       TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.
Ltac mode_solve Mf tac :=
  split_conj;
  first [ right; lia_std
        | intros X; exfalso; lia_std
        | intros Hf; exfalso; destruct (Mf Hf) as [Hx _]; lia_std
        | tac ].

(* [comment removed for export] *)
Definition L_TYPEDO_LAST : Z := 86944.  (* [comment removed for export] *)
Definition L_TYPEDO_BODY : Z := 87908.  (* [comment removed for export] *)
Definition L_TYPEDO_DROP : Z := 89492.  (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma pow2_le_40 : forall b, 0 <= b <= 40 -> 2 ^ b <= 2 ^ 40.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.

Lemma hold_u64 : forall h b, 0 <= b <= 40 -> 0 <= h < 2 ^ b -> 0 <= h < 18446744073709551616.
Proof. intros h b Hb Hh. pose proof (pow2_le_40 b Hb). change (2 ^ 40) with 1099511627776 in *. lia. Qed.

Lemma shiftr_lt_pow2 : forall h b k, 0 <= k <= b -> 0 <= h < 2 ^ b -> 0 <= Z.shiftr h k < 2 ^ (b - k).
Proof.
  intros h b k Hk Hh. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. rewrite <- Z.pow_add_r by lia. replace (k + (b - k)) with b by lia. lia.
Qed.

(* [comment removed for export] *)
Lemma pullbyte_bound : forall h b c, 0 <= b -> 0 <= h < 2 ^ b -> 0 <= c < 256 ->
  0 <= h + c * 2 ^ b < 2 ^ (b + 8).
Proof.
  intros h b c Hb Hh Hc. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  assert (0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

(* [comment removed for export] *)
Lemma bits2_of_shift : forall h, 0 <= h < 18446744073709551616 ->
  Z.shiftr (Z.shiftl h 61 mod 18446744073709551616) 62 = (h / 2) mod 4.
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 61) with 2305843009213693952. change (2 ^ 62) with 4611686018427387904. lia.
Qed.

Lemma smod64_nz : forall x, -9223372036854775808 <= x < 9223372036854775808 -> x <> 0 ->
  x mod 18446744073709551616 <> 0.
Proof. intros x Hx Hnz. lia. Qed.

Lemma land7_mod : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma landm8 : forall b, 0 <= b -> Z.land b (-8) = b - b mod 8.
Proof.
  intros b Hb. change (-8) with (Z.lnot 7). rewrite <- Z.ldiff_land.
  change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
Qed.
Lemma land1_mod : forall h, 0 <= h -> Z.land h 1 = h mod 2.
Proof. intros. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma lor8_small : forall b, 0 <= b < 8 -> Z.lor b 8 = b + 8.
Proof.
  intros b Hb.
  assert (C : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  decompose [or] C; subst; reflexivity.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition bytebits_st (st : ist) : ist :=
  IST CHECK (t_last st) (t_flags st) (t_cin st) (t_cout st)
      (Z.shiftr (t_hold st) (t_bits st mod 8)) (t_bits st - t_bits st mod 8) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

(* [comment removed for export] *)
Definition typedo_st (st : ist) (m cin1 hold1 bits1 : Z) (fx : bool) : ist :=
  IST m (Z.land hold1 1) (t_flags st) cin1 (t_cout st) (Z.shiftr hold1 3) (bits1 - 3) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st)
      (if fx then CLenfix else t_lc st) (if fx then CDistfix else t_dc st)
      (if fx then 9 else t_lb st) (if fx then 5 else t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_bytebits : forall cx st lf cf,
  sinv cx st lf cf -> (t_mode st = TYPE \/ t_mode st = TYPEDO) ->
  sinv cx (bytebits_st st) lf cf /\ meas cx (bytebits_st st) < meas cx st.
Proof.
  intros cx st lf cf (R & W & P & Mo) Hm.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode] in Hm.
  unfold RNG in R. icx_cbn. destr_conj R.
  assert (Hk : 0 <= bits mod 8 <= bits) by (Z.to_euclidean_division_equations; lia_std).
  pose proof (shiftr_lt_pow2 hold bits (bits mod 8) ltac:(lia_std) ltac:(lia_std)) as Hsh.
  assert (Hmono : 2 ^ (bits - bits mod 8) <= 2 ^ bits) by (apply Z.pow_le_mono_r; lia_std).
  split.
  - split; [| split; [exact W | split]].
    + unfold RNG, bytebits_st; icx_cbn. split_conj; try assumption; try lia_std.
    + unfold PROG, bytebits_st, Wm in *; icx_cbn. mode_consts. lia_std.
    + pose proof (proj1 (proj2 Mo)) as Mf. clear Mo W P. unfold MODE, bytebits_st; icx_cbn. mode_consts.
      mode_solve Mf fail.
  - apply meas_dec_rank; [unfold Wm, bytebits_st; icx_cbn; lia_std|].
    unfold bytebits_st; cbn [t_mode]. unfold rank. mode_consts.
    destruct Hm as [-> | ->]; cbn; lia_std.
Qed.

Lemma sinv_typedo : forall cx st lf cf m cin1 hold1 bits1 fx,
  sinv cx st lf cf -> (t_mode st = TYPE \/ t_mode st = TYPEDO) ->
  t_cin st <= cin1 <= c_n cx -> 3 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
  8 * (c_n cx - cin1) + bits1 = 8 * (c_n cx - t_cin st) + t_bits st ->
  (m = STORED \/ m = TABLE \/ m = BAD \/ m = LEN_) -> (fx = true <-> m = LEN_) ->
  sinv cx (typedo_st st m cin1 hold1 bits1 fx) lf cf /\ meas cx (typedo_st st m cin1 hold1 bits1 fx) < meas cx st.
Proof.
  ltac2:(KReplay.run1z (kr_t_S_Type ()) [] "#++sp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3p'4g0000S10g001RS11g0033S12Q12pB1000Q!s24!s%%g003QS13g0041S14f8f7f6f5O4g005QS15g005lS16f9!sB%O4Q!s;$7KS17f9f8O2!s7%8jS18!s7%g00:JS19!sZ,O2!s<$;jS1:g00<DS1;!tM%<^S1<f9O1g00>@S1=O3Q!sB$Q!s=+@1S1>O3!t7'AdS1?g00B@S1@f:O1f6O2Q1?f6g00CaS1Af;O1O2!sV$Q!sQ$E@S1Bg00E^S1Cg00FCS1DO1O1S1Ef5O2S1FQ1?f5Q!sL$FhS1GQ!s%&C!s+$!sS&HO1S1IO1!s4%J!t20GMS1Kf7O2S1Lg00GkS1Mf7g00HGS1NQ1B!so/Of6O2!se%?!sK%dS1P!sK'G!sQ/QO1S1RO1S1Sf9!sY%!vY&IAS1TQ1PQ1Sg00I^S1UQ1Af?O1f:O2O2!wb%!sH&Q!sC+Q1@f>!v?%g00J;S1V!s6&3Q1:!t+%f<g00K]S1W!s;3MPS1X!s;3OBS1Y!x#'!s8$Q2S1ZO3!u[%g00RcS1[!sF$3f9g00S<S1\!sX+=Q!sS%!vk$4fBg00S\S1]fAf>f=f<f;f:O6S1^f@f?O4Q1Mg00UHS1_fBQ1^O2Q1_fBfA!t=%!{M%!s+Mf0Q16f;f:!z|$4!tS$7f<f;!t_&8!s2'9!tX%f9!{7%!sO&=f<!sO+!s2&9!u'+4O2!vI+Q1<f=O1Q!{J1!s8$!{E'Q1?!we&f:!y3%:!w|&!z&,Q1Ef9!sC%9Q!zC/Q1Kf;O2S1`Q1Mf;Q1NQ1O!xy%!sU%;!xy%f=!y],!y63CO1f>!yS$<O!sC7Q1@fB!t\'V!s1&!x|-@Q!yI1@Q!yD1@Q!y?-@Q!y:,Q!y5+=Q!y0-A!y01FQ1]fEfBfAf@f?f>O6S1afDfC!y'$Q1_fFQ1aO!x~$FfE!x~]7!t+$!xE'@f?!xE%!tC$f=!xE%!sA$Af@!sA%!t`'4!x^0A!x^4A!x^6B!w<%Q1?f>!w/&!x^1=!sC%=!x^4?O2S1bQ1Mf?!x^&>!x^,?!x^&A!x^=GO1fB!x^$@O!sC7Q1@fF!x^,F!x^3D!x^2D!x^2D!x^/D!x^8A!x^/E!x^1JQ1]fIfFfEfDfCfBO6S1cfHfG!x^+JQ1c!x^%JfI!x^]8!t+$!x7$!t7$fA!x72D!x74D!x76EO1fA!wC%AQ1A!vY,!x7'!w+$?f@!x74BO2S1dQ1MfB!x7&A!x7,B!x7&D!x7=JO1!{V%fCO!sC7Q1@fI!x7,I!x73G!x72G!x72G!x7/G!x78D!x7/H!x7+0Q16f0fMfLfKO4Q17f1fNO2Q18f2fO!w:%3fPfOfN!#6{%!vi$QO1fM!uu%MQ1Af4!u3'!ut75O!sz$O2fLO!sC7Q1@fR!ut,R!ut'!y{$6Q1]fS!tP%fMfLO6S1efRfQ!y{+6Q1eO!y{$6fS!um%i202HWpB1120i212Hc!s2$1i222Mo!s2$2i231P!s1$3i241!sT%4i251R!s1$5fM!#Bk-!s%5g00Vh!#C?06g00WMS1f!#:O&!#C7$f4f3f2f1f0O<fdfcfb!w1$Q1f!#:R&!sP3O<f!uJ$8Q1f!#:M&!sL3O<ff!wg$Q1f!#<x+!sL1O<fgfffe!x&/hO1fd!x&%dQ1AQ1f!#66$!sf5O<!xE>Q1f!#6p&!s`3O<O1S1gfe!xc$c!xc3gQ1@fi!x_,i!x_'1Q16Q1f!#98+!t%1O<f0fjfi!v[+C!sP9O<f1!v[+D!sL9O<f2!v[+E!sL9O<f3fmfl!#3s14!#3s34!#3s55O1fl!w+%l!vL&G!#6%+!t9/!w+DH!s`9!w+%hfm!w+$k!w+3hQ1@f6!w+,6!|e/Q1ffI!t#9O<S1iQ1]f7fofnfmflfkO6S1jfqfp!}''Q1iQ1j!}+$Q1if7O!#8&&120!|y'62Hm!s2$6!}#%!|z%!|u%!|p&j!|pA!|v+XoS1kQ1k!sO@!yQ$!u%+fjfifh!{d%fdO<g00ZeS1l!wJ9!}f<Gp+01Xp+01W!z5+p!t49O<Q1l!xS;!~E:G!zf+q!s}9!s{%H!s}O!s{%!{?$r!s}9!s{%I!s}O!v#%[p+01Z!{v1Q1lfJ!ssOOGO1S1m!|R0m!|N3Q1lfK!s~OOGO1!tl%2Q1?!s0$!|M&tfs!v#7!},Du!s`9!},%n!v,$!{[$+01Y!}33n!u9&L!u;OOGS1o!}g+Q!s2&3g00\Fg00]kS1pg00_NS1q!#@#%JO2O1Q1pQ!s8$fJfs!s70Q1KfI!sI1Ifq!s71n!sH2Q1KfG!sI1G!#AG$!sJ1H!s8/MfH!#AO%G!~i$!sc1PQ1S!ty$!sj1UfqfIO2S1rfF!sZ1F!ts2Q1UfFQ1rO2!t{-!sB&g00a1S1s!#TK,!s%nR!#VN$O1S1t!s1'!s9,uO1S1v!s>3!sL3wO1S1xfL!u0%!vL$LQ1BQ!s?%yO2O1O2!uF'!#CY&KQ1K!#C6'KQ1s!#Vr$3!uu3Q1KfE!t$-E!#WN0!s%}!u3$z!urA!s$GS1{!ux-!uL-D!uL-D!uL$zO1S1|!sT9C!sT-CQ!sL6d!sE+B!sE7b!sE+?Q!t2;>!t2->!sL<=!sL-=!sL<<!sL-<!sL7`!sE+;!sk<:!sk-:!sL1!sI'9O!|h09g00aOS1}!s=/kp-0fA!#L]+0O2S1~Q1?f0Q!sP$2S20g00c2S21Q21i271xi281on011270003101280000!s}2@Q20Q!s\$!sR@!tF$8!tc/L!s1,!#8e$~Q1Mf!tU$N!ta%!#N_+p+01af1!us%M!s4+!yK$vO1S23O!#Q1'i291ipB1129!vZ&!t,/!uf+4!t'0`!t'0!s4$!w5%!#R-+!sv$!#A>$!s$]!#B|+v!#9v8O<S25Q1]Q1l!#Ns$!#9UJOGS26p+01]p+01\!#=d+!#:^$6S27p+01_p+01^!#Cm'25Q27O2!s1'!#dF%S28f6g00e0S29Q21!x,&KO2Q!s6'fMfv!s5-Q1KfN!sE/Pfx!s5/wfR!sT2!s6/fTQ1J!sF2W!s6,MfY!#9s%X!vb$!s]+Z!#9q%]!s=0Q1Up+01Gf^O2f[!sV/!v9$I!sQ1f_!sV&KfbO2O2fb!sF+!sL,xfh!y3$fiQ1y!sf,!#7r&j!#7r-j!#7r-!sp4Kfg!sp%hQ1{!sF8j!sF%k!z>$!sF6m!sF%n!sF;p!sF%q!sF;q!sF%r!sF;t!sF%u!sF;w!sF%x!sF;z!sF%{!sF;}!sF%~!sF:p+01A!}@+B!sL/!sF+C!s9-p+01E!~4$!s9'kp-0p+01O!#4H>!sS3P!sSG!tN'J!ta5!|&-2Q!#4h036!#3c$S2:!uL%!s7%Q!#4c-!#3f$!sb$4Q15Q!sQ2!#494g00eLp+032p+031Q1Ep-0!#Mc$g=S2;g00g]S2<O1g00hIS2=Q!s3'iS2>Q12f!ta$?g00iGS2@Q12!sE$ieS2Ag00jIS2B!s;'k4S2Cg00kSS2DQ2Dg00l3S2Eg00lSS2FQ!sQ&Q2CQ!sG$Q!sB$m7S2G!sB;[S2H!u#%nFS2IQ12Q1EO2S2Jg00niS2Kg00oPS2L!sA$DO2S2MO4g0103S2NO7S2Og010SS2P!t27f3O6S2QO7S2Rg0117S2SQ2DO1Q!t~9Q!ty9Q!tt$Q!to&KO2S2TQ2KQ2JO4Q2NO7Q2OO7O8g011Y!sg,!u@$Ug012;f0f2g012mS2VQ13Q1\O!#K[$3g013Gf0!#WP$\O3dg0143!t7%f1O3O4S2Wi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__p!s4%>!y9%!#d>+0O!xt&X!zn+!wJ$!sE&1!z32=!s+$>f0!},%32Q1JO2!zC'2aO3i2?7__arith!t\$?p+02_O5!t,+g014RS2Y!se&!vD$Z!~L$Q2Z!#83$!#75$!{9$!#;|&g0152S2[!yE$15PS2\p+033Q1OO2!#=v2OO2S2]O2i2@1z!un$@g0160!sX,g016QS2^!#P$&OQ1KO3S2_O1!s9%p+034!#OW&Og016jS2`!s<&O!#9c$\!s5/O3!vE%g017G!s?,Q1M!vq$!ta$a!w&,!sc%5!s?&b!uv&b!ss&!sq,n!sM,!sq$!tw$!ud%!s4$!sn%6!sn&c!x#%2c!sL$!sn-8U!sM,Q2_!um&!uG%7!t+&K!u9-9;!s@-!sV,!t;$8!s<$!s0$!sX'!sp&8!wT+!sP%9!wd0!un%!xf$:!xf&d!un&d!xf09!sD&e!#Ae'?!{t%2S2fQ1Mf1!vE&S2gf7!t#0<!yI&!s|$!s8$=!{5&!t--!sK'O!#7J0>O!#9i%3>!sU%!se$!tR15!sJ$f5!wn'+02k!sh,@!sh+A!sh,@!z}&9a!tM%2[p+02!u4$h!s8-3CO2S2iO!#zM,2hQ2iO3S2jQ2^Q2j!#98$keQ2k!sE$;Q2<O1Q!#7~%Q2?Q!#7j%Q2A!#4v8A!#5LUTg01:GS2l!#5W&!z$$m!#5Q'!#6P^!#6E$M!sr&S2n!sVBMQ2lQ!tJ+S2oO7S2pO8!tT,!s3$UQ2W!#6&$!#5v$!#5m$!#5e$!sn$aQ2g!zx'g!#55-f0f:f?O2!#4i$i2A2H8!s2$Ai2B2H7!sj$Bi2C2H6!s2$Cf1f0O2n20010!s#$12!s/&i2D2H5!sL$Di2E2H4!s2$E!sX?F1r!t=$Fi2G2q0!s2$Gi2H2H3!s2$Hi2I2H!tm%Ii2J2H1!s2$Ji2K2H!sV%Ki2L1H!s1$Lg01:nS2qp!#5P$B!#El$2S2rg01;L!s=$!#8a%!yeV!xa:nQ!#<b$s!w],n!w]C!#:<$S2t!#:?,~!~Q%uQ2f!#9y4S2vf0!||&4!||,!#B/$+034!#:-%!x8%O2O6!#43,r!#3$%r!}~&g01=8S2w!#NW$p+02Pp+02Op+02Np+02Mp+02Lp+02Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02EO<S2x!#N{$p+01gp+0!sw$1ep+01dp+01cp+01bp+01ap+01`p!#NR'p!#Nz:p!#hp'p+01Vp+0!#Kw$Tp+01Sp+01Rp+01QOGS2yp+036p+035!u~'33p+032O6S2zp+038p+037!#Oh+xQ2zO2!s1'y!#:|$wQ16!sA%!sY/S2{!vf$7!s\'S2|!s7$8!s7,}Q19!s`7~O2S30!t&&!#62&5!#6]&!u$'2MO2S31!#7A-1cO2S3!sN,!va$2KO2S33!s;+!wQ$!sP%!#U/+!#8@%3!#9H$35O2S3!xw'35Q1JO2S37!#:=24!sU&8O2S39!#<[%38!#9;%35O2O2S3:!sn-PQ!wM$!sA';!sx'U!yI'!tg%<p+01`O2S3=!uC,`!uC+>!s]/1`Q3<!#hJ$!sb$?!sC$!sF%xQ!~1%4!~1-3@O2S3A!ty$@Q1yO2S3BO2S3C!s\$:!#@f'1e!#@{$3D!s90!#Qh+S3E!t:-!u4$_O2S3F!#NP%_Q1{O2S3GO2S3H!sQ3^O2S3I!sQ&^Q1|O2S3!w-$K!sQ3]O2S3L!sQ&]!sQ&!xm$N!sQ3\O2S3O!sQ&\!sQ&PO2S3Q!sQ/Q13!#CC%2!v9$CQ1QO1S3RO1S3!|7$Yi2M2fxn0112M00020000S3TO2S3U!v[$T!t+&VO2S3W!t+?HO1S3!}N$X!sv3YO2S3Z!sv$Y!sv&[O2S3\!uO3WO2S3]!uO&W!sQ&!vb$_!sQ3!t_$`!sQ&V!sQ&aO2S3b!sQ3UO2S3c!sQ&U!sQ&dO2S3e!sQ3!up$f!sQ&!ur'gO2S3h!sN0SO2S3i!s9%!s6$Q1}O2S3j!s9$kp-0!v=$k!v=$g01=SS3kp+01[!v:1!#Sl>S3l!st:?IS3mp+01Z!stOn!u80RO2S3o!s90QO2S3p!s9$!#Tb3:!#aG-!s4%!#T_5S3qQ!#Tb'!sb+9!sb09!#Tp9S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3!~#$zO2S3!}'$!we$!w?$~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2!#<u&!#}:-1A?S4BQ2<g01A_S4Cg01BKS4D!sD%C4S4E!s1&]S4FQ!s%$g01D<S4GO1O1S4HO1S4IO2S4JQ!s^$Q!sY$Q4HO2S4K!s:1FQ!s]$2S4Lg01D!#Ob%E!sI$1SO!sN+GO2S4MO3!s$%g01EmS4NO!#@a'O3!#@c&g01FYS4O!s]$O!sv%G7S4PQ12O1f5!s;%Q!#Xk$!v`$Qf3Q!sE&O4O4f1!sI0!w:$Rf5!s5&!w?$SO4O4!#AqC!#Fe?!#X=$!vE$TQ2Kg01GUS4UQ!#W'+SO2S4V!sP'!v[$WO3!#Hb3!tKUg01H8S4X!v@$!t@$4Vg01H[S4Y!tj-!$Mo$!$LP$4ZO2S4[Q2!wI$!sH'C!sH/\O2S4]!wb$I>S4^Q!t/1Q!t&%4[Q!u<$3Q4T!uCM!#K>VJQ2KQ4]!t1+!#\+87O6!tN/nO8O8!#FFBi2N4__x2!s4$Ni2O4__x3!s4$Oi2P4__x!#I}$Pi2Q4__x!#J?$Q!#Z<0!s%/?f4!#iZ%!{q$_O!$$]5f3!#ZH$f4O!s>32!s>$5!$26'Ff7O!#Z|$Kf3!$BJ9!#H3&N!s+$O!s+$!$;N$Q!#[F14!#Ay$4`p!#FR%!#HF$Np!#Fp%36fvp+01Kp+02cO9!#H\$Q2wQ31Q4A!uf,!#KD2!}Z&Rf1!}5,S4a!#KYZ!xO94O6S4b!#Q&DK!{]-!#BK$4c!#Q:&4d!y:-4d!#LVGN!x\45f!xX$0!x5%Q1?f1f!#_`6N!wF1!w&&!#W/$Np!#Io%1LO4!w/-2Q4@p+01D!s4$3Q4!s`$B!s4$4Q4>p+01@!s4$6Q4=!#Ot\R!|9,!#UKD!#3T%MQ2JO3S4e!vm&!#P5H!tr'X!#Bu&Uf!#ab$S4f!#c59!z`$!z[%c!#O{&!uj$7Q4<!#R`sQ!yjH!#7q$!|N$g!uv'7!vcI4e!vc$g!vUW15f1!#~7%!$L2%?Q4f!#fG$!#fh8Q1E!v\$!#S`,!vc19Q4;Q2tQ!#TB%!#M]%5!wZ&h!#_d/!#Ms%4iO2S4jO2Q4hf2!st0:Q4:!~x>!~c[!~HGlQ!~8-k!~8/k!~8_M!~8,M!~8FQ1KQ4hO2Q4j!v<%!~,/;Q49!v9]!zUE!#='+cO3S4l!#<v3!zVFl!zVON!vI'?f0Q!#:~$!zO%PQ1S!#:^$!vL5f0!#5D&!#[01!vB$=Q48fs!s1$>Q47fq!s1$?Q46fo!s1$CQ45!s/$AQ3B!~]]s!#5II!~H%xO2!#cv/!#5CPu!y/$xf1!}];M!#Uk%5!#Uk,4m!#kI$4mf1!v@'!#5Dvo!y7K!#fA%!v/%yO2!#4o[2]!|\&!sm$!#4g;KQ4m!uv2O4!xh$EQ44fi!s1$HQ43!s/$FQ3G!$Rj%2wQ3KQ42!s/$IQ3Jfbfa!s>&NQ41!s/$LQ3Mf^f]!s>&QQ40!s/$OQ3PfZfY!s>&WQ3~!s/$UQ3!#xN$!$Yi&0Q1\O3S4n!#s|+7!$Yo%S4oQ!#Vt,f1Q!#Wg$!#SU1S4pO2i2R3Hfx!up$Rp!#WF$!t1&Q1\!t2&q!t2,6!t2$S4rO2S4s!#3N4!#BP$!x~,!#l3E!x@$3SO2S4t!#39'!xA9!uM&3SO2f!#i%$?!xN$R!u'+g01Ie!$\|$!tr%ufW!sI%i2S1b!ux$S!ux$100p+02]O1Q13Q4oQ1MQ4pQ1|!y&$!v++!u[c4t!zu-|O2S4v!u[DMQ3S!sS$!u[24ufV!s1%!u>&1!u>0!yJ&\Q3}!s/$ZQ3[!uR'!x}1X!#X^5S4w!upq!xM0XO2S4x!xMJX!up7S!up0!x0<w!x0uxQ2lQ!w}IX!w}:R!w}E_Q3|!s/$]Q3^fNfM!s>&bQ3{!s/$`Q3afJfI!s>&eQ3z!s/$cQ3dfFfE!s>&hQ3y!s/$fQ3g!$iE%2wQ3iQ3xf!#;'$jQ3wf=!s1$lQ3v!v\'!#^z+f1Q!#_h$]!#^rL!w939!ui%S4yQ4uf<!x+40!x+,2wQ3nQ3u!tW9mp+01\!tWZ!tK$:!tKCoQ3tf7!s1$pQ3sf!#=x$qQ3rf3f2O4!s$a!#`n'!$Tf$!#6E$3@g01JES4zQ2yO1S4{p+035g01KhS4|!s;&}Q38Q!s<$MJS4~!s<$g01NkS50!s3'PLS51!s3'R0S52!s3'STS53!s3$!#dA,Q3kg01U7S54!sA$!vw2!sO/mg01VWS55!sO;!#iH%3Sg01X7S56!sOCXg01YWS57!sO6g01[7S58!u4'\ZS59!s3'^<S5:!s3'__S5;!s3'aBS5<!s3'bbS5=!s3'dES5>!s3$OGS5?O1S5@!#s:&Q5@Q1AQ2xO1S5AO!$,>,4|Q!sR%B!sR,Bg01eh!sT&C!s>'g01gI!s;&DQ!sV-1KQ1V!sl&E!sl,E!$E?$!sJ'g01hl!sL&F!s>&MQ5F!#Lb%5E!$+o,5E!#Z8%5@!s<-1UQ5C!tG$S5GQ4~!ss&H!s],HQ!t},!sU$HQ5GO2!t{,!s?%xg01jN!se&IO2!tW$I!#BE$!sN%!$,0&4z!sL&J!$EM,Q5J!$EN/!t#,KQ50!sW&K!s}&KQ1{!s}+!sL+1!sL&L!sL&L!#ik%!sL12!sL&M!sL&M!sL83!sL&N!sL&N!sL86!sL&!$56%5O!sL87!sL&P!sL&P!sL88!sL&Q!sL&Q!sL89!sL&R!sL&R!sL8:!sL&S!sL&S!sL8;!sL&T!sL&T!sL/!sI%<!sI&U!s<+5U!$F&$1!#p7&54!sJ$!$EU?!sS,5!sSI!tL%=!sS$!t_0>!s9'3sO2!s$_eQ2{eQ2wQ2|Q3!$H=&wQ2}Q2~p-0p!#d:5!s%74BQ2<Q4C!#mR3IO1S5VO2S5W!sB'KQ!#m>$S5XQ4NO2S5Y!sf<5V!u\$5XO3!sR&Z!sR2g01l0S5!#nV%lY!t_$!|O&2S5\Q4KO3S5]Q4L!sj+^!sj&!s/?!t6'5Y!#o$+!s$1!#dU2!s+/!#o2%4!#nR%;O2O4f2!#nu/9O2f6!#o=7!sL/8O2!#o@'<!sl$3!sF0:O2f7!sl/O!#o]`!#mw/QO2S5_Q4WO3S5`!#eY+3RO2S5aO!#oPdQ4[Q2KQ4W!srh!#o662MQ4c!z,%b!#o},!y5&cO3S5dQ!#os:2M!sY-HO1O2!#pl-GQ4ZO1S5eO2O3S5f!u:Ig01m:S5g!uVU!tY+4Z!u4%hQ4^!#L~&B!#rL&!s%/G!#s'&!s%$4\O1S5i!$fM%5j!s/'k!s,%l!s6'mO2S5n!uD+!ta?!tQ3!$hM4CQ!t7%S5oO1S5pO1S5qO1S5rO1S5s!sA%tO2S5uO!#eU4!#sul!xN&!s+$5fQ5`O3!#uH&WQ4[O3S5vO3!#tA1!#o/O>O6Q!xEW5a!z>$!tZ$5_!tZ$!tO&S5w!ubX!sx%5`!sm+x!#^YGB!yD0!wq%yO1S5!$mT%S5{O2S5|Q2lQ5h!wt+!s$%!wz,!wcb!wi&b!v0'cQ2J!}+$5`O3S5}Q!wnL!wSX}Q2l!#z4D?O6O7!t/;!w|=!wOC!vz%4T!vz2!#{:$!#{>D!s+$!#it$O!s+$P!s+$Qi2T4__x!$Fk$Ti2U4__x!$G,$Ui2V4__x8!s4$Vi2W4__x!#Q#$Wi2X5__x10!s5$Xi2Y!s5$!$W+$Yi2Z!s5$!#|U$Z!s+$>i2[4__p!s:%[!#?$M1?!#{q$4O2!#{c%f6!$Nh$!#|V32f3O!#|V6!#<V$!#;n$!%;{,>Q5m!$fT'>Q5t!%$O-T!s%'!sk'4!%Hg$!%D8$Uf7f8O2S5~!s4%8f9O2S60O2!%J8$5f@!t6,;!sV%9!#}|'!s<&5~O3Q1MQ5{f?!#BW+!tO<5!%QL$!ss$!$Rg&60O2S61Q1Uf9!%Pe%!%M-&:Q1MQ61f;O2!%Ar$!t]'<!u#%:!t]1<Q60!t]+=!t],!$#i7!$#uNT!s+$U!s+$V!s+$!%<X$X!s+$Y!s+$Z!s+$>!s+$[!#|,&2Jp!#|,$!uB&!v,1!$$W+O!%'J%b!v:$p!$IA%1d!s>&2HO2!sw-!sV,hp!$Hx&ep+037p!$I&%!$Il$Ip!$IH%!st$!$H7$6!tC$ftp+01Ap!$%o%!$<I$OOC!#\~$!x,;p!$K-%!$Ds$Q35O2Q3<O2S6!u+&!$Fu$H!u+'G!x50!s9,?!tk'!so&!$D%-`!$Ei,!sp$!xN,p!$EI&3Q1Mg01m^S63!v~&!s$'e!u2;Q5A!#Rs&5EO2Q5GO2S64!s@$BQ5DO!$M{$oP!#TW$65!u204Q!s7%?g0210!sI$!#Si'!#RQ&5H!#So&D!u,0!#SS%!zV$63Q1!#N-$!u%/2}eg022R!#SB&{!#S++!tR'!#3-$<!$Ns%!xe$!$Nx~!$Nx0OGS66O1S67g022mS68!#U$'67Q1Y!#3z$!u2%|Q!sQ%9Q1KO!$1u'S6:!v-,1!#Y}$S6;g024^S6<!u^&?Q1B!$G5$6=Q58!sp&!%S'&?Q6>!#D9%3RO1O1S6?!sA+5;!sT&@Q!s<-!#Dg%t!sT%AQ59!sL&BO2S6C!s}'B!#>]21CQ1RO1S6DO!%+Q+6EO2S6F!t%-DO1Q5:!sy&!yf$H!sy'G!sy&!#Eh$S6IO2S6J!ut$!$g,+5;!x>&ip!xC~!xC5OGS6KO1S6LO2O2S6M!$6&%;g026RQ12g028@f1O3S6N!%$P$4\O1S6O!x>'i2\1jpB112\!{/,O!#6i'!xZ,!xR$:4S6P!xR%!w;%!vd%!vL%6J!vR'@Q1TQ6BQ6GO!#9:&2Q!tk,!%&'&5iO1S6Q!$F#0g02;iS6RQ66p+038!td:g02=PS6SQ6;O1g02?7S6T!$YG%Qp!$YLXO<S6U!tF+3!ux8@^S6V!{L+53!yJ&WQ6QO2S6X!yk31!sG&YO2S6Z!v<$Y!sD$uO1S6[!w2>BQS6\!w2&ZQ1MQ6YQ23O2S6]!sX:DBS6^!sX&X!s^'5Q6]Q1MQ52!tX&_!$Jx%!tG<F6S6`!tG,!sg'6_!#MR9!s%75e!|~,!s$5S6a!tN1:!tN/GhS6b!#4F+;g02IZS6cO3O2Q6]!sZ%!y,1S6dg02KKg02KfS6e!y+$!u1$:Q6d!#<P$!$Da$6:Q2w!#:F-37!uM-C!u2$k!tx/fO3S6gQ!#45/GQ!#Q='6h!sj$!#;S&!st,!#R6,5o!sS'!#R4&6j!u+%k!|+&!#;[&f!#8~+S6!$QV$!tx-8Q6f!v6'!s6%!t^+!t$,m!vE$3DO2S6n!#7Z&o!t4/!tr&C!tl'qO1S6pO1S6q!si%rO3S6s!ui&6=p!%E%&5!$>H%Y!#7@,p+01V!#7P-6Ap+01XO2S6t!sI,XQ!#6s$uQ!|-0p!$W<%6v!sQ,WQ!#6b$w!#6b0!sQ&O2S6x!w2&<Q6NO1Q6OO2S6y!#3K,!#4y1S6z!v#'{!v#6!u|$!uw%|!uw%}O3S6~!yV$!u:$!u,%!ts%6w!uo/!#7-$X!tk+!sB$2Q!tq,f1O1!~z%7!#E|-9Q6R!#rx%8!$0Z%6!v3'O2S7!v8$gp!#D8&e!$;,%6!$:o$7!#C+%!$;=&73p!#9O:!#r=+4!#x09!sG/!#vx7!#r,'4!$,,8!sG0!$#O6p!#:gG74p+039!x%275!x%&7!$dz$!}=-!wt&77p!}86!}\%zO1S78!sM%!t$$S7:Q!#8v'R!#8{YO<S7;Q!t~'3S7<!tr'=Q!|v;GQ5yO1S7>!}^&7?O3S7@!yb,^!y<&A!|05`O2S7B!sN&`Q!#9+&S7C!tF'D!{=;7>O1S7E!tA%FO3S7GQ15Q7B!$_k%`!#9I$7HO2S7I!su'J!u=8!sm'KO3S7L!sm$A!ss'5Q7H!$f1'!#9V+S7M!sz'N!tq8!wc'OO3S7P!st8!#8z&S7Q!sr'R!#7g8CQ5rO1S7S!sz%T!#6&-!u;+!sC&UO!un$VQ7H!s|'WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2g02MGQ6gQ6k!#V3/!#m215]Q4M!#l9&7_!sE&!s/~!s/~!s/~!#ns9!s$S!$Tz7!#oV3!#nJ$!xf$`!$_R-!s2;O4S7a!%$wwLQ12Q6DO2S7b!#hi,!#ro&!#d@&7c!#c6B!#asV4c!tA,6fO2S7d!#jdG!s^0mO2S7e!#j&,!#b`85O6S7fO7O8S7g!#jOB!#n+WM!#mt2!#kt%7hO2S7i!uP'!t&gGQ!#AX%7jO2S7k!t&e!v`+S7l!tZM77O2S7!%,q'7n!#eV$S7o!w$w!xe%!#pxI!sS&!#p3+S7p!#k:_!z,&h!$L>1!vKD!$?/'6j!$Ip+7!#hmW!$dY1;Q12f2!#Zw8f2!#Hq,f!|5$3S7qO2S7rf4!#Y:'7s!sX,1Q7hO3!s60j!s616!#g>+1Q77!%|;+!sI'3!#ga-3!#ga%S7!#HM%Q6hf3O2Q1?f3!v+%!#du8!#di6>f0Q3Dp!#Wu&ip+038f1p+02`p+01NO7!#bG$O3Q2wQ6oQ7^Q6lg02MaS7uQ6n!#jz/!#8E$!$%v+KQ5[Q12Q5\Q4MO3S7v!#;x'w!#8r&!s/>!#9YE!t:9LO3S7x!t:+y!s\'y!s\37xQ4K!sN+z!sN'z!#:VB!#:-2!$&G%!$&c7Rf2!#9u,!s2:O!$%fC!#8z-!#:HO!#9[x!#56%!#9P'7lO7S7{Q4b!$T0$!#4Vt!#<8%!#tD&Q7cO7S7|!#9k|!#5iI!sS&!#5i-}!tc+7f!#v2S>!#tc6!~|&!#4C+!#3i-3!%[7-3!#Va,7~O2Q7tf7!~o8!~u7!#o|'g02N@S80!#H0'1f!%1a$81p!#d1&jf1f2flp+01OO!%@&$?O2i2]1X!u:$]Q2wQ6{Q7]Q6sQ7uQ6z!#w12!}F2!}y+5WO3!$5B,8!sP'8!sY5WQ!~I,83!sN'!s/>2!s/F!sn~!sn~!sn~!sn~!snN!#Jmi!s$SS84!#8@M7`!#84/!#KC<85!$;'_!$0-$!#A<%r!#A<'!#8u{7{Q!#Ia%86!t3C!#7>x!uh%!#Ik`!sj&k!sjfe!#8nG!sS&m!#E{+!$8jE!#99,!#N896O6O8O8S87!s,%!#FvV!$/D8!#Em&rO3Q7~Q15Q7rf5!#F['89!#9p+4!#9p-4!$OY0!sJ,!#G#04!#G#14!#G#-4Q77O3S8:!#G&24!#G&-4!#G&&8;f9!#:z:S8<!#Fz@!#;1&Q80Q!#:t+39!#:y02a!#:~$:S8=!#;%&!#:|+76Q7\Q6~Q7uQ75!vi3!#3=,!~Jo}!~J5!xmv}O3Q!vaIQ!v88=Q7[Q7:!#>,?WQ5]!#=R'>!#86&!s/[!$LPB7!%1j[!#En?m!#QpY79!#Qp,!~oD!#YTC!#UtD!#TY,7n!$<zY!#S315Q1?Q77f0!#Q7$0!uK%2!#3>%!#Ex,!#S=,3!#S=$8?!%8[$!yx%!#Si-!#3602!#36'7q!s9,!#S,+8;Q8:!#F_K!#RV+!#FG-!~V$f1f2!~O-!#FO%!#G#'38!tD$!#i]&3p!#qV$\O3S8@!sL,:!#4p%A!uN'!s?'9!se&!sb'6!sb$!#4Z&BQ8A!sB,7!sB-p+02`f0!%`3/!s-%0Q8Bf0f1O!%__$KQ8@Q2[Q!$wO%3Q1[Q!$x\-;!vT&!#p/+Vp+02Up+02Tp+02Sp!#pCIO!$4M%3<!#u2%:!#u2,8Cp+0!#sx$;p+01iQ2dQ2ep!$/U:!$mw1a!#tm6!$ld'`!#tI6!$zn'_!sD;Xp+01^!#td4!$0aAOGp+03=!wP$12!$qi$M!vu$qQ8A!%\+%;Q12Q3SQ3S!{H'Q3XQ3XO3Q2V!sB%O2!s1'X!~Q$!$_R'!vd%;!vd&9!vd,p!zT':p+01h!#xm%!%nL$!#xj%8!s3$p!$3G:Q3kQ3m!tg$Xp!$3?DOGS8DO1!$`h+!xO'!x=T!tF2!w%D!$'O$!#9m&!#?6$!#xW-DO1Q56!t^&=!vI&;!vI1!tz%p+01j!vI&;!vI/:!vI+!$6t7!u%3!$6lAOGS8EO1S8FO2Q1?Q8FQ6QO!$eg0!u-'7Q!sQ%!$AD$Q8G!sQ/!#5z$?f0Q5<!sN&!$kp+8H!$eq+!%$V$2N]S8Ig02PNg02RES8Jp+03>g02SdS8KQ1KO1O2Q8Ff0O4!&_#+3Q!s\$UZQ!sW&Q8Kf0!sQ%GQ1UQ8Hf0!zV%\!#6T&!s$'Q80Q80i2^2o2!$f],112^!|p%!yE'!yS$!sS$!x<+Q56!s=%!|$-57!s9&XO3O2i2_3ofs!$g^0_0001!tC$`2o1!tC1`0100e!#4o+!#4jUp+02JO<Q8D!yJ$O3e!~5$Rp+036f0p+02aO7i2a3EfxpB212a!s+$Li2b3Hlv!sT$bQ2wQ7DQ7ZQ7@Q7uQ7C!#X$J4JO3S8L!#X'-M!#@Q&!s/=!#cn+J!#X=-N!sN'N!siE!s/?!snY!tL~!tL?!#U[iS8O!#Hlv7?!#T8K!#SM,87O8S8P!#I;r7?O3Q!#No-3!#B;13!#B;'8?!s9,!#B;+7tf8!#Mq6Q!#Mqap!#BF+9S8R!#J]5JQ7YQ7G!|k$I!#Mo3!x%yF!#Mo5!wZuFO3Q!v_IQ!v88NQ7XQ7L!v8$M!v8~!v8/K!v8~!v8,K!v8bRQ7WQ7P!v8$Q!v8~!v8/O!v8~!v8,O!v8^7V!v/$H!#:@8!#eYG!#f[|!s/k!t^~!t^~!t^~!t^~!t^0!#@$/!#}v'8S!sN'!s/~!s/N!tt+8L!$<f,8T!sN'!s/~!s/N!vj/!#^W,U!sN'!s/b!x`d!#q5~!#q5=!s$~!s$8!#8vM!#mT\!#95%T!#95,!s[LU!#ao6!#g%m!$3r,!$GK'f1Q!$G;$!#g;Z!%FE86!$o5$!$Z+%!$Wy6!$hQ'!#XC%Y!$Wg'!#_H&!$JV/6<O3Q!$U#&!sB3PO3Q!$P@&!t?$S!tL'!$Nb&!sX3VO3Q!$M^&!sB3\O3Q!$M'&!sB3^O3Q!$LK&!sB3`O3Q!$Ks&!ud07Q!$]o+!s6&!$]l$!$KK&!#TK0O!$om&6e!$mH'37Q4mQ4zQ66O1p+036Q69Q4hQ4iQ4~!s<$Q50!s-%6YQ6_Q6W!$U9+3Q3kQ54!sE$!$U]:3Q3mQ55!sJ;2!sJ&SQ56!sJCXQ57!sJ76>!$gD$Q6@Q5<!u'&=!s-&>!s-$OGS8VO1S8W!#\-,Q4zQ8VO1!$pdA38Q71!vB$K!vB%7Q4|!s3$Q72Q73!vG$K!vG&K!$e|%!s-$2!s-&3!s-%!$Y2/!vV$K!vV=4!vV'K!v2=4!vV'!sJA!vV%!sJ558!tn&9!s-&:!s-%6L!ve$K!ve&K!ve&K!ve%XO1S8Y!|w-Q8Y!$rJ38XO1!$rG/!w;,8WQ!$r7,!$r/$!s{%Z!#]d+ZQ!$qz0!sG%[!$aP0Q59!s?&\O2S8]!sc'\!$aT$8^!s7&!#_E':!sU&_O2S8`!sU'_!$aX$8a!xc$!$q<439!#a|%7!#a|+Q4z!$qY%jp!$q^~!$q^3OGS8b!zE%8!w/$bO1!#cJ%7!#cJ-!$`i$Q4~!sH%50!s-&1!s-&2!s-&3!s-%!z5+5!zY&8b!zY=5!zY&!sJ:2!sJ&!zY$!sJB!zY$!sJ658!tn&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-$OG!$|/$S8cQ!$fA>!zR7!$t7%!y]%!yR%!y:%8!&]S&8[Q1TQ8\Q8_O!$es+8cQ!$eb48Xp!$b\4!#9?-Q8WO1Q6TQ7;!sS+3!te7!$r|/!|e$6QO2S8d!{C31!{C&eO2S8f!t~$eQ!$rq:8WQ!$rl&8fQ1MQ8e!$`I$8g!sS9!$rg%!tE%8f!s+$g!$rg%!tF%h!$rg=8WQ!$rb&!sb/8hQ!$qq:8W!#:{,!s4$!#:y$8g!#:y=9Q6UQ1]!$vr%7p!&Ou5O!s7$9!|N$O4ei2c2M!&h+$c!#?L$g02WQ!&Ot$Q2zQ!#@t+!s%-!%fM3!$7;-Sf!$[a&6O2!%Kg-Qf3!s?&7O2!%K:c!%HO@4[O3O3Q4]O3S8i!#b?3!t#@!%=c$!t#$8iQ5`!%B8'!%<8Z!s+$T!s+$U!vo9!#<_%!%7w,!&#\%!&m4$!s>05!s>$6!%/q$!%5P2!&$1$O2Q1Uf3!%8W&1Uf4f5O2S8j!st&!sW06!sw$7O2Q8!$R,0!#F,6!%7d5!$sS$!%6''!%5o8p+01K!#~c+MQ64!%3O51@!%ae$!u+$V!s2&!%2\%4}!{N+Mg02Y7S8k!&Wg'!s1&y!sG$O4O4i2d3Hl!#~$$di2e3Hs!&nT$!#n~$5i2f3F4!%?{$!{f%fi2g3F4!%@E$g!s9$gi2h3F3!%@g$!se%hi2i3F3!%A0$i!s9$ii2j3F3!%AQ$j!s9$ji2k3F3!%Ar$k!s9$ki2l3F3!&>3$l!s9$li2m3F3!&>b$mi2n3F3!&>a$n!sF$!s+%mi2o3F3!ty%oi2p3F3!#JB$!&rb$!s+%oi2q3F!%lc%qi2r3F3!uA%!&b5$!s+%qi2s3F2!ty%si2t3F2!uA%!&sG$!s+%si2u3F2!ty%ui2v3F2!uA%v!sF$!s+%ui2w3F2!u4%wi2x3F2!u4%!#rf$!s+%wi2y3F2!u4%yi2z3F2!u4%z!sF$!s+%yi2{3F1!u4%{i2|3F2!u4%|!sF$!s+%{i2}3F1!u4%}i2~3F1!u4%~!sF$!s+%}i303F1!u4$30i313F1!u4$3!x|$!s+&0i323F1!u#$32!s9$2i333F!%Ep$33i343F1!uT$34!sF$!s+%3i353F!%FM$35!s9$5i363F!%Fo$36!s9$6i372F!uF$37!s8$7i382F!t}$3!{m$38i392F!uD$39!s8$9i3:2F!t{%:!s8$:i3;2F!uB%;!s8$;i3<2F!u-%<!s8$<i3=2F!tx%=!s8$=i3>2F!u?%>!s8$>i3?2F!u'%?!s8$?i3@2F!u&%@!s8$@i3A1F!s7$A!s7$AO4Q28eQ28!|C%!wX%!x9%!x~%!x8%!xq%!xj%5i3B5wnext!so$Bi3C5whav!sh$3Ci3D2nx!s2$Di3E5s!sA+Ei3F5ndis!s_%Fi3G4nlen!s4$Gi3H5ncod!sR%Hi3I2db!s2$Ii3J2l!s2%Ji3K2dc!s2$Ki3L2l!s2%Li3M5extra!s5$Mi3N6offse!t:%Ni3O6length!s6$Oi3P3r!sC&Pi3Q3ou!s3%Qi3R4bits!s4$Ri3S4hold!s4$Si3T4c!sP'Ti3U3ci!u5%Ui3V5flag!s^%Vi3W4la!u`&Wi3X4m!uQ'X!'Q9Ri3Y6t_modei3Z6t_lasti3[7t_!t?$i3\5t_cini3]6t_couti3^6t_holdi3_6t_bitsi3`5t_!sC$a5t_reti3b8t_!v4%i3c8t_!vP%i3d7t_!vk$i3e4t_lci3f4t_dci3g4t_lbi3h4t_dbi3i7t_!w}$i3j6t_nleni3k7t_!xW$i3l7t_!xq$i3m4t_nxi3n7t_!yG$i3o7t_!ya$n011290101G113Y13Z13[13\13]13^13_13`13a13b13c13d13e13f13g13h13i13j13k13l13m13n13o!va+U!vc$!#3X$!{E/!{?8p2z!yf%pi3q2K!|J%qi3r2W!s2%ri3s5cout!s5%si3t4cin!s4%ti3u1w!s1$ui3v3osz!s3$vi3w2o!{#%wi3x1!yJ%xi3y1q!s1$yi3z1p!s1$zi3{1u!s1${!y&<<i3|3c_ui3}3c_pi3~3c_qi403c_ni414c_obi425c_oszi433c_wi446c_cin0i457c!y@$0i464c_W0i473c_Ki484c_zc!wV,<113|13}13~140141142143144145146147148fAf=!tx$6f2O!#3@$Ri493Hm'pB014!#8F$0i4:3Hb!w%$4:i4;2H!}F$4;i4<2H!v@$4!#BI$!#425!&vZ11!&vZ+!sF$L!s+$4!sLH5!sLHMi4=5bits!t[$4=i4>5hold!s5%>i4?4cin!s4%?i4@1m!s1$@i4A2cf!s2$Ai4B2l!s2%Bi4C2!~q%4Ci4D2cx!s2$Do").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mem_u32_eqmod {RCa1 : RunCtx}  : forall M a e e', e mod 4294967296 = e' mod 4294967296 ->
  mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M a e -> mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M a e'.
Proof.
  intros M a e e' E H. unfold mem_u32 in *.
  rewrite <- (Z_to_le_bytes_mod32 4 e) in H by lia. rewrite E, Z_to_le_bytes_mod32 in H by lia. exact H.
Qed.

(* [comment removed for export] *)
Lemma i_frame_flush5 {RCa1 : RunCtx}  : forall cx M, i_frame cx M -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + -192) (-5).
Proof. intros cx M H. unfold i_frame in H. destr_conj H. assumption. Qed.

Section TYPEDO_CODE.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)

(* [comment removed for export] *)
Lemma typedo_drop : forall cx fin MD T M0 (B : Z) R M st' lf cf hold1 bits1,
  ctx_ok ROMHI_S cx -> m_halted MD = None ->
  sinv cx st' lf cf -> meas cx st' < B ->
  t_hold st' = Z.shiftr hold1 3 -> t_bits st' = bits1 - 3 -> 3 <= bits1 <= 40 -> 0 <= hold1 < two64 ->
  s_fix cx R [] ->
  zget R kS9 = c_n cx - t_cin st' -> zget R kS4 = c_ob cx + t_cout st' -> zget R kS3 = c_osz cx - t_cout st' ->
  zget R kS10 = c_q cx + t_cin st' -> zget R kS8 = hold1 -> zget R kS1 = bits1 -> zget R kS7 = t_out st' ->
  k_mem cx fin M0 st' lf cf M ->
  KDISP cx fin MD T M0 B ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_TYPEDO_DROP (zupd R []) M MD) T.
Proof.
  intros cx fin MD T M0 B R M st' lf cf hold1 bits1 CX Hh SI MB Eh Eb Hb1 Hh1 FX E8 E3 E2 E11 E7 E0 E77 KM KD.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  unfold s_fix in FX. icx_cbn. destr_conj FX.
  zkeysb. unfold L_TYPEDO_DROP, L_DISP in *. zgetl_nil. pose proof two64_eq as TW64.
  zstep Rfd.                          (* [comment removed for export] *)
  zsetreg (Z.shiftr hold1 3) ltac:(rewrite (Z.mod_small hold1) by lia; reflexivity).
  zstep Rfd.                          (* [comment removed for export] *)
  zsetreg (bits1 - 3) ltac:(symmetry; rewrite ?swrap32_small by lia; first [reflexivity | lia]).
  zstep Rfd.                          (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ => eapply (KD R' Mx st' lf cf SI MB) end.
  - unfold s_regs_disp, s_fix, s_vars; icx_cbn; zkeys. rewrite Eh, Eb. split_conj; zreg.
  - exact KM.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition fp_typedo_f (p : Z) : list (Z * Z) := [(p + 8, 8); (p + 120, 24)].     (* [comment removed for export] *)
Definition fp_typedo_d (u p : Z) : list (Z * Z) := [(p + 8, 8); (u + 48, 8)].    (* [comment removed for export] *)

Lemma typedo_body : forall cx fin MD T M0 Rb l M st lf cf,
  ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
  (t_mode st = TYPE \/ t_mode st = TYPEDO) -> sinv cx st lf cf ->
  s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
  KALL cx fin MD T M0 (meas cx st) ->
  realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_TYPEDO (zupd Rb l) M MD) T.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof CX as CX0. pose proof SI as SI0. pose proof KM as KM0.
  open_K K. open_kmem KM. open_std STD. destruct SAT as [Hmode SREST].
  pose proof SI as SI'. dand SI' as (RNG_ & WIN_ & PROG_ & MODE_).
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  cbn [t_mode] in Hm. icx_cbn.
  unfold RNG in RNG_. icx_cbn. cbv [N_CODES N_LENS] in RNG_. destr_conj RNG_.
  pose proof (proj1 PROG_) as PG1. pose proof (proj1 (proj2 PROG_)) as PG2. clear PROG_. unfold Wm in PG1, PG2. icx_cbn.
  unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  pose proof (hold_u64 hold bits ltac:(lia) ltac:(lia)) as Hh64.
  (* [comment removed for export] *)
  assert (H12 : mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M (p + 12) last) by (unfold st_rest in SREST; icx_cbn; dand SREST as (H12 & _); exact H12).
  (* [comment removed for export] *)
  clear ROM Wob Ww CST HK Hmode SREST SRET SOUT Hlens Hcodes WIN_ MODE_. unfold i_frame in FRM; icx_cbn; dand FRM as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FR120 & FR128 & FR136 & FR144 & FR152 & _ & _ & _ & _ & _ & _ & _ & _). (* a worker 1.4: the frame slots the inflate_fixed reloads read *)
  zkeysb. unfold L_TYPEDO, L_TYPEDO_LAST, L_TYPEDO_BODY, L_TYPEDO_DROP, L_SETMODE, L_DISP, L_LEAVE_LD in *.
  pose proof two64_eq as TW64.
  fp_frame_from HP0.
  pose proof (mpostL_stable (run_segments R_segs rc_inp rc_sp rc_mb) M (fp_typedo_f p) ltac:(unfold fp_typedo_f; ranges_ok_tac)) as HSTf.
  assert (HAGf : framed (fun X => mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M X (fp_typedo_f p)) M) by (apply mpostL_refl).
  pose proof (mpostL_stable (run_segments R_segs rc_inp rc_sp rc_mb) M (fp_typedo_d u p) ltac:(unfold fp_typedo_d; ranges_ok_tac)) as HSTd.
  assert (HAGd : framed (fun X => mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M X (fp_typedo_d u p)) M) by (apply mpostL_refl).
  unfold fp_typedo_f, fp_typedo_d in HSTf, HAGf, HSTd, HAGd.
  tstep1 Rfd.                         (* [comment removed for export] *)
  destruct (Z.eq_dec last 0) as [Hl0 | Hl0].
  2: { (* [comment removed for export] *)
    pose proof (smod64_nz last ltac:(lia) Hl0) as Hnz.
    zbr Rfd true.                     (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    zsetreg (bits mod 8) ltac:(symmetry; apply land7_mod; lia).
    zstep Rfd.                        (* [comment removed for export] *)
    zsetreg (bits - bits mod 8) ltac:(symmetry; apply landm8; lia).
    zstep Rfd.                        (* [comment removed for export] *)
    zsetreg (Z.shiftr hold (bits mod 8))
      ltac:(rewrite (Z.mod_small hold) by lia; rewrite (Z.mod_small (bits mod 8)) by (Z.to_euclidean_division_equations; lia); reflexivity).
    zstep Rfd.                        (* [comment removed for export] *)
    destruct (sinv_bytebits _ _ lf cf SI0 Hm) as [SI1 MB1].
    clear H12 HSTf HAGf HSTd HAGd. open_kmem KM0. destruct SAT as [Hmode SREST].
    lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
      eapply (KSM R' Mx (bytebits_st (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext))
                  mode lf cf SI1 MB1) end;
      [ unfold s_regs_d0, s_fix, s_vars, bytebits_st; icx_cbn; cbv [CHECK]; zkeys; split_conj; zreg
      | exact STD | exact Hmode | unfold bytebits_st; exact SREST
      | unfold s_ret, bytebits_st in *; icx_cbn; exact SRET | unfold s_out, bytebits_st in *; icx_cbn; exact SOUT | exact Hlens | exact Hcodes | exact HAG ]. }
  (* [comment removed for export] *)
  subst last. zbr Rfd false.          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  (* [comment removed for export] *)
  assert (J : forall RJ cin1 hold1 bits1,
    zget RJ kSP = u + -240 -> zget RJ kGP = K0 kGP -> zget RJ kTP = K0 kTP -> zget RJ kS0 = p ->
    zget RJ kA0 = u -> zget RJ kA1 = 0 -> zget RJ kRA = p + 168 -> zget RJ kT6 = -16180 ->
    zget RJ kT4 = 30 -> zget RJ kT5 = 67008 -> zget RJ kS6 = 16209 ->
    zget RJ kS9 = n - cin1 -> zget RJ kS4 = ob + cout -> zget RJ kS3 = osz - cout ->
    zget RJ kS10 = q + cin1 -> zget RJ kS8 = hold1 -> zget RJ kS1 = bits1 -> zget RJ kS7 = out ->
    cin <= cin1 <= n -> 3 <= bits1 <= 40 -> 0 <= hold1 < 2 ^ bits1 -> bits1 <= 8 * cin1 ->
    8 * (n - cin1) + bits1 = 8 * (n - cin) + bits ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 87908 (zupd RJ []) M MD) T).
  { intros RJ cin1 hold1 bits1. intros. zkeys. clear H12 Hin.
    pose proof (hold_u64 hold1 bits1 ltac:(lia) ltac:(lia)) as Hh1.
    zstep Rfd.                        (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    zsetreg ((hold1 / 2) mod 4) ltac:(symmetry; apply bits2_of_shift; lia).
    zstep Rfd.                        (* [comment removed for export] *)
    tstep1 Rfd.                       (* [comment removed for export] *)
    (* [comment removed for export] *)
    assert (DROP : forall RD Mq m fx,
      (m = STORED \/ m = TABLE \/ m = BAD \/ m = LEN_) -> (fx = true <-> m = LEN_) ->
      zget RD kSP = u + -240 -> zget RD kGP = K0 kGP -> zget RD kTP = K0 kTP -> zget RD kS0 = p ->
      zget RD kA0 = u -> zget RD kA1 = 0 -> zget RD kRA = p + 168 -> zget RD kT6 = -16180 ->
      zget RD kT4 = 30 -> zget RD kT5 = 67008 -> zget RD kS6 = 16209 ->
      zget RD kS9 = n - cin1 -> zget RD kS4 = ob + cout -> zget RD kS3 = osz - cout ->
      zget RD kS10 = q + cin1 -> zget RD kS8 = hold1 -> zget RD kS1 = bits1 -> zget RD kS7 = out ->
      mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 8) m -> mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 12) (Z.land hold1 1) ->
      (fx = true -> mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 120) 67422 /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 128) 69470 /\
                    mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 136) 9 /\ mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) Mq (p + 140) 5) ->
      (fx = true -> mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M Mq [(p + 8, 8); (p + 120, 24)]) -> (fx = false -> mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M Mq [(p + 8, 8); (u + 48, 8)]) ->
      realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) 89492 (zupd RD []) Mq MD) T).
    { intros RD Mq m fx Hm1 Hfx E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E16 E17 E18 E19 Mm Ml HT HPa HPb.
      destruct (sinv_typedo (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
                  (IST mode 0 flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext)
                  lf cf m cin1 hold1 bits1 fx SI0 Hm ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbn; lia) Hm1 Hfx) as [SI1 MB1].
      (* [comment removed for export] *)
      clear HAGf HSTf HAGd HSTd HST HAG Wstk Wp.
      open_kmem KM0. open_std STD. destruct SAT as [Hmode SREST]. clear Hmode.
      unfold st_rest in SREST. icx_cbn.
      dand SREST as (_ & H24 & H64 & H68 & H92 & H96 & H100 & H104 & H112 & H120 & H124 & H128 & H132 & H136 & H140 & H144).
      fp_frame_from HP0.
      destruct fx;
        [ dand (HT eq_refl) as (T1 & T2 & T3 & T4); clear HT H104 H112 H120 H124; pose proof (HPa eq_refl) as HPq
        | clear HT; pose proof (HPb eq_refl) as HPq ]; clear HPa HPb.
      all: cbv [N_LENS N_CODES] in Hlens, Hcodes.
      all: zreattachL HPq.
      all: eapply (typedo_drop (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 _ RD Mq _ lf cf hold1 bits1 CX0 Hh SI1 MB1);
        [ reflexivity | reflexivity | lia | lia
        | unfold s_fix; icx_cbn; zkeys; split_conj; assumption
        | assumption | assumption | assumption | assumption | assumption | assumption | assumption
        | unfold k_mem; split_conj;
          [ close_std
          | unfold st_at, st_rest, typedo_st; icx_cbn; cbv [cp_addr LENFIX_ADDR DISTFIX_ADDR o_codes]; icx_cbn; split_conj; assumption
          | unfold s_ret, typedo_st in *; icx_cbn; assumption
          | unfold s_out; exact I
          | assumption | assumption | exact HAG ]
        | exact KD ]. }
    (* [comment removed for export] *)
    assert (Hc4 : 0 <= (hold1 / 2) mod 4 < 4) by (Z.to_euclidean_division_equations; lia).
    Local Ltac drop_apply DROP m fx :=
      lazymatch goal with HPq : framed _ ?Mx |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx m fx) end.
    destruct (Z.eq_dec ((hold1 / 2) mod 4) 1) as [E1 | E1].
    { (* [comment removed for export] *)
      clear HAGd HSTd.
      zbr Rfd false.                  (* [comment removed for export] *)
      zbr Rfd true.                   (* [comment removed for export] *)
      (* a worker 1.4: TYPE's fixed path CALLS inflate_fixed (0x17c90) instead of inlining fixedtables *)
      zstep Rfd. zstep Rfd.                       (* U: mv a0,s0; jal inflate_fixed *)
      zstep Rfd. zstep Rfd. zstep Rfd.            (* auipc a1; li a2,5; auipc a3 *)
      zstep Rfd. zlit.                            (* addi a1: lenfix *)
      zstep Rfd. zlit.                            (* slli a2,a2,32 *)
      zstep Rfd. zlit.                            (* addi a3: distfix *)
      zstep Rfd. zlit.                            (* addi a2,a2,9 *)
      tstep1 Rfd. tstep1 Rfd. tstep1 Rfd.         (* sd a1,120(a0); sd a3,128(a0); sd a2,136(a0) *)
      zstep Rfd.                                  (* ret *)
      tstep1 Rfd. zstep Rfd. tstep1 Rfd. tstep1 Rfd. (* U: ld t5,104(sp); li t4,30; ld t6,96(sp); ld ra,88(sp) *)
      tstep1 Rfd. tstep1 Rfd.                     (* U: ld a1,112(sp); ld a0,120(sp) *)
      zstep Rfd. zstep Rfd.                       (* addi a2,s4,-10; li a3,6 *)
      tstep1 Rfd.                                 (* sw a2,8(s0) *)
      zbr Rfd true.                               (* bne a1,a3 *)
      lazymatch goal with H120 : mem_u64 _ ?Mx (p + 136) 21474836489 |- realizes _ (zcfg _ _ ?RD ?Mx _) _ =>
        pose proof (mem_u32_eqmod _ _ 21474836489 9 ltac:(reflexivity) (mem_u64_lo32 _ _ _ _ H120)) as Hlb;
        pose proof (mem_u64_hi32 _ _ _ _ H120) as Hdb;
        change (Z.shiftr 21474836489 32) with 5 in Hdb; replace (p + 136 + 4) with (p + 140) in Hdb by lia;
        apply (DROP RD Mx LEN_ true) end;
        [ cbv [LEN_ STORED TABLE BAD]; lia | split; [cbv [LEN_]; lia | reflexivity]
        | zreg .. | assumption | assumption | intros _; split_conj; assumption | intros _; exact HAGf | discriminate ]. }
    clear HAGf HSTf.
    destruct (Z_lt_dec 1 ((hold1 / 2) mod 4)) as [L2 | L2].
    { (* [comment removed for export] *)
      zbr Rfd true.                   (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      destruct (Z.eq_dec ((hold1 / 2) mod 4) 2) as [E2 | E2].
      - (* [comment removed for export] *)
        zbr Rfd false.                (* [comment removed for export] *)
        zstep Rfd. zstep Rfd. zlit.   (* [comment removed for export] *)
        zstep Rfd.                    (* [comment removed for export] *)
        tstep1 Rfd.                   (* [comment removed for export] *)
        lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx TABLE false) end;
          [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ TABLE]; lia]
          | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ].
      - (* [comment removed for export] *)
        zbr Rfd true.                 (* [comment removed for export] *)
        zstep Rfd. zstep Rfd. zlit.   (* [comment removed for export] *)
        tstep1 Rfd.                   (* [comment removed for export] *)
        zstep Rfd. zstep Rfd. zlit.   (* [comment removed for export] *)
        tstep1 Rfd.                   (* [comment removed for export] *)
        lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx BAD false) end;
          [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ BAD]; lia]
          | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ]. }
    (* [comment removed for export] *)
    zbr Rfd false.                    (* [comment removed for export] *)
    zbr Rfd false.                    (* [comment removed for export] *)
    zstep Rfd. zstep Rfd. zlit.       (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    tstep1 Rfd.                       (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?RD ?Mx _) _ => apply (DROP RD Mx STORED false) end;
      [ cbv [LEN_ STORED TABLE BAD]; lia | split; [discriminate | cbv [LEN_ STORED]; lia]
      | zreg .. | assumption | assumption | discriminate | discriminate | intros _; exact HAGd ]. }
  (* [comment removed for export] *)
  clear HAGf HSTf HAGd HSTd.
  destruct (Z_lt_dec 2 bits) as [Hb3 | Hb3].
  - zbr Rfd true.                     (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    lazymatch goal with |- realizes _ (zcfg _ _ ?RJ _ _) _ => apply (J RJ cin hold bits) end; first [zreg | lia].
  - zbr Rfd false.                    (* [comment removed for export] *)
    destruct (Z.eq_dec (n - cin) 0) as [Hv0 | Hv0].
    + (* [comment removed for export] *)
      zbr Rfd false.                  (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      clear H12. open_kmem KM0. destruct SAT as [Hmode SREST].
      lazymatch goal with |- realizes _ (zcfg _ _ ?R' ?Mx _) _ =>
        eapply (KLL R' Mx (IST mode 0 flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf SI0) end;
        [ unfold s_regs_leave_ld; icx_cbn; zkeys; split_conj; zreg
        | exact STD | split; [exact Hmode | exact SREST] | exact SRET | exact SOUT | exact Hlens | exact Hcodes | exact HAG ].
    + (* [comment removed for export] *)
      zbr Rfd true.                   (* [comment removed for export] *)
      pose proof (Hfin cin ltac:(lia)) as Hb0.
      tstep1 Rfd.                     (* [comment removed for export] *)
      tstep1 Rfd.                     (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      zsetreg (fin cin * 2 ^ bits) ltac:(rewrite (Z.mod_small bits) by lia; rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
      zstep Rfd.                      (* [comment removed for export] *)
      zsetreg (bits + 8) ltac:(symmetry; apply lor8_small; lia).
      zstep Rfd.                      (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      pose proof (pullbyte_bound hold bits (fin cin) ltac:(lia) ltac:(lia) Hb0) as Hpb.
      lazymatch goal with |- realizes _ (zcfg _ _ ?RJ _ _) _ => apply (J RJ (cin + 1) (hold + fin cin * 2 ^ bits) (bits + 8)) end;
        first [zreg | lia].
Qed.

End TYPEDO_CODE.

Theorem arm_TYPEDO_s {RCa1 : RunCtx}  : arm_stmt L_TYPEDO TYPEDO.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  eapply typedo_body; try eassumption. right; exact Hm.
Qed.

Theorem arm_TYPE_s {RCa1 : RunCtx}  : arm_stmt L_TYPE TYPE.
Proof.
  intros cx fin MD T M0 Rb l M st lf cf CX Hh Hfin Hm SI RE KM K.
  pose proof KM as KM0. open_kmem KM. pose proof STD as STD0. open_std STD.
  pose proof (i_frame_flush5 _ _ FRM) as F48.
  pose proof CX as CX0. destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc]. open_cx CX.
  pose proof RE as RE0. unfold s_regs_arm, s_fix, s_vars in RE. icx_cbn. destr_conj RE.
  zkeysb. unfold L_TYPE, L_TYPEDO in *. pose proof two64_eq as TW64.
  zstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zbr Rfd true.                       (* [comment removed for export] *)
  lazymatch goal with |- realizes _ (zcfg _ _ (zupd ?R' ?l') ?Mx _) _ =>
    eapply (typedo_body (ICX u p q n ob osz w cin0 cout0 W0 K0 zc) fin MD T M0 R' l' Mx st lf cf CX0 Hh Hfin (or_introl Hm) SI) end.
  - unfold s_regs_arm, s_fix, s_vars; icx_cbn; zkeys; split_conj; zreg.
  - exact KM0.
  - exact K.
Qed.
