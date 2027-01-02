(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_tr_emit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 17 of its 230 lines of code are new or changed and 27 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_trkit ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees FillWinModel SendModel BitsModel BitsModel2 TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZA_tremit () := KReplay.lz_vm "##e4I47Corelib7Numbers7BinNums1N00!sD>Z!sD/4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`<4of_N!sD<3pow!t#@2!sD=8positive!sKI3!tS=divC!v376eq_ind!s_=ad!sC>sub!w182eq00C35stdpp7tactics<f_equal_helpK!s];!w,44Znat3N2Z9is_nonnegC4!sI&9micromega9SatDivModCZ_div!sP&!sW'!u8;>pow_pos!sNC2lt!u_84True!yk>:pow!t&&!sf29Datatypes:comparison!sp>7!sL%eK!sm;4list01I!v:5:ZM!s1';!s|%Proof!|54!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!st13Op2!spG3!sIE4K!uqA1!vX<8B!uJ&C!z,@CZ!sT$Checker_sou!w5?bool00K!sFA1!t@A=!t@0C!y}<4f!#5L?mul!sC<9pow_add_r!zfF8!sJF5!sJF3!y-I3!v\<6option!yw8!y,21!t:I5!#9G78!#9G$_r!v^<;mul_pos_pos!#5E<div_mod!v9F7!#7@75Fals!#7A>6modulo!u;,7Classes9MorphismsFtrans_co_impl_m!s>&!sY5?Relation!s6&=eq_Tran!#=-$!zD+;setoid_ring6Ncring>ring_plus_compC5!t%+!#=t%6PosDef3Pos3mul!#?0?!#>>=opp!tU8>!tU%_initial4Zops!sOG2Zr!uMEmult!uM%!w'>?eq_proper_proxy!#=sBmod!#=s0!#;XA!{W7!#;X:!#6|D5Psatz06!sOK4!|}>3Pol!|{F!sp&2!u^<3nat!sEC1!u|N1!#EBF!#9xE5!sIE6!~_=mod_addC4!#Dt$9bitvector;def!zD$ons8bv_swrapI!sM@2bv!#9O-!#Jo52!t6A;bv_unsigne!t`B7bv_wrap!#3~<shiftr!slBZ_to_bv!sLA@!sL&!ti,99OSSVerify6!x;$s4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface5wrap8!swn6wrap16!y&E7!y&Amo!#=N<7add_0!#9r=9div_smal!#=u<=mod_pos_bou!#>a=!sp$add_!#>g=rem_mul!t^>?!x{%_div_pow2!w6n:!w6%!vN$!s|m9!y,$!s{i3Lib6MState<!{$'_lit!vL<4lxo!vj=4lno!sb?a!x<>4one!#?s<9bits_inj'C!#9b;andb!zV=testbit!se=xorb!sD=neg!t'=3lt!sC=8ltb_spec!#HE;8BoolSpec!#M?,4Bool!s'$;xorb_true_r!sE7and!sE'!#I/A2!se6<!se$false!|3>C!v\&_one!#TXC9lnot!uh$!sI>and!sIA;!}N&!snBxor!t9G!ys$!}:eB9ZA_tremit?lo8!#8D'_wz!#8v@=!#:2%!#5P%!sR@:bv_modulus!sOA>!#<i&!#6NA7!#52$!|l=Bdiv_le_upper!#6t$!#@;M3!#KL73not!zN<!#Yg-2!#\w7!#Zu$1!#59h9LiaTuning9zify_done!#C{J5!sOK7!wsA?bv_half!xI'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition eA_cells (L : dlay) (s : deflate_state) (PD : Z) (h1 h2 h3 h4 h5 : list byte) : list cell :=
  [C8 (wz (dl_S L)); C4 (wz (ds_status s)); CB 4 h1; C8 (wz (dl_Ab L)); C8 (wz (ds_pending_buf_size s));
   C8 (wz (dl_Ab L + ds_pending_out s)); C8 (wz PD);
   C4 (wz (ds_wrap s)); CB 4 h2; C8 (wz (ds_gzhead s)); C8 (wz (ds_gzindex s)); C1 (Z_to_bv 8 (ds_method s)); CB 3 h3;
   C4 (wz (ds_last_flush s)); C4 (wz (ds_w_size s)); C4 (wz (ds_w_bits s)); C4 (wz (ds_w_mask s)); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (ds_window_size s)); C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L));
   C4 (wz (ds_ins_h s)); C4 (wz (ds_hash_size s)); C4 (wz (ds_hash_bits s)); C4 (wz (ds_hash_mask s)); C4 (wz (ds_hash_shift s)); CB 4 h5;
   C8 (wz (ds_block_start s)); C4 (wz (ds_match_length s)); C4 (wz (ds_prev_match s)); C4 (wz (ds_match_available s));
   C4 (wz (ds_strstart s)); C4 (wz (ds_match_start s)); C4 (wz (ds_lookahead s)); C4 (wz (ds_prev_length s));
   C4 (wz (ds_max_chain_length s)); C4 (wz (ds_max_lazy_match s)); C4 (wz (ds_level s)); C4 (wz (ds_strategy s));
   C4 (wz (ds_good_match s)); C4 (wz (ds_nice_match s))].

Definition eD_cells (L : dlay) (s : deflate_state) (wbb wbv : word) (h0 h1 h2 h3 h4 : list byte) : list cell :=
  [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz (ds_sym_next s)); C4 (wz (ds_sym_end s)); CB 4 h1;
   C8 (wz (ds_opt_len s)); C8 (wz (ds_static_len s)); C4 (wz (ds_matches s)); C4 (wz (ds_insert s));
   C2 wbb; CB 2 h2; C4 wbv; CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Definition EM (m : mem) (L : dlay) (s : deflate_state) (PB : arr) (PD : Z) (wbb wbv : word) : Prop :=
  (exists h1 h2 h3 h4 h5, rw_cells bsegs m (dl_As L) (eA_cells L s PD h1 h2 h3 h4 h5))
  /\ (exists h0 h1 h2 h3 h4, rw_cells bsegs m (dl_As L + 5881) (eD_cells L s wbb wbv h0 h1 h2 h3 h4))
  /\ u8arr bsegs m (dl_Ab L) (av8 PB 65536) /\ arr_len PB = 65536.

Lemma EM_of_groups : forall m L s, dsA bsegs m L s -> dsD bsegs m L s -> dpend bsegs m L s -> arr_len (ds_pending_buf s) = 65536 ->
  EM m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)).
Proof.
  intros m L s (h1 & h2 & h3 & h4 & h5 & HA) (h0 & g1 & g2 & g3 & g4 & HD) HP LN. unfold EM.
  split; [exists h1, h2, h3, h4, h5; exact HA|]. split; [exists h0, g1, g2, g3, g4; exact HD|]. split; [exact HP| exact LN].
Qed.

Lemma EM_to_groups : forall m L s PB PD (wbb wbv : word) BB BV,
  EM m L s PB PD wbb wbv -> le2 wbb = le2 (wz BB) -> le4 wbv = le4 (wz BV) ->
  dsA bsegs m L (upd4 s PB PD BB BV) /\ dsD bsegs m L (upd4 s PB PD BB BV) /\ dpend bsegs m L (upd4 s PB PD BB BV).
Proof.
  intros m L s PB PD wbb wbv BB BV ((h1 & h2 & h3 & h4 & h5 & HA) & (h0 & g1 & g2 & g3 & g4 & HD) & HP & LN) E2 E4.
  split; [|split].
  - exists h1, h2, h3, h4, h5. exact HA.
  - exists h0, g1, g2, g3, g4. unfold dsD_cells, upd4. dsred. eapply rw_cells_sim; [exact HD|].
    unfold eD_cells. cbn [cells_sim cell_sim]. repeat split; try reflexivity; assumption.
  - exact HP.
Qed.

Ltac open_EM H :=
  let hA1 := fresh "hA1" in let hA2 := fresh "hA2" in let hA3 := fresh "hA3" in let hA4 := fresh "hA4" in let hA5 := fresh "hA5" in
  let hD0 := fresh "hD0" in let hD1 := fresh "hD1" in let hD2 := fresh "hD2" in let hD3 := fresh "hD3" in let hD4 := fresh "hD4" in
  let GA := fresh "GA" in let GD := fresh "GD" in let Gp := fresh "Gpend" in let LN := fresh "LNP" in
  destruct H as ((hA1 & hA2 & hA3 & hA4 & hA5 & GA) & (hD0 & hD1 & hD2 & hD3 & hD4 & GD) & Gp & LN);
  unfold eA_cells in GA; unfold eD_cells in GD;
  lazymatch type of Gp with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.

Ltac close_EM GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [eexists _, _, _, _, _; unfold eD_cells; close_cells GD|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Lemma swrap_mod : forall (n : N) x k, 0 <= k <= Z.of_N n -> (bv_swrap n x) mod 2^k = x mod 2^k.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_tremit ()) [] "#$7Tp%1p%2p%3p'2g0000g000NS10Q1!s1$lS11g001GS12g001cS13f0O2S14Q12f0g002AS15f2O1O2O2g002_S16g003<S17g003ZS18g004?S19O1O1S1:Q15f3O1O2!t5%4dS1;f0Q1:!s8'5AS1<Q10Q16Q1:g005]S1=g006:S1>Q15f5O1f3O2S1?!s,%@!sa'6WS1A!sa+Q15f6O1O2S1Bf0O3i201zpB0120g0071!sO$!sR&O1S1CQ1C!t,&Q1@g007NS1D!sL%pB1000Q1CO2Q!s:&;f1!u+$S1EO2Q!tF$f0Q1EO3S1FeS1GQ1F!sR'B!sH+2Q1BO3S1HeS1IQ1Hg007hS1Jf7O1Q12Q13Q15f7!u,%Kg008KS1Lf4!t9&M!sJ%f4O2!sT'!s>$N!s4';f!uE$2O2!u%%!s+%S1Og009<S1P!v7&9!t0%Qg009dS1R!sq,S!tU,:!wn%!sC%!vq';!x]%!t,1TQ1Ng00:@S1Ug00:\S1V!sV&<O1f1O3pB0000i212Ha!wK$1S1WQ1NQ1U!t?'6!sX,O2S1X!t3-!sU$Yf1Q1Dg00;@g00;f!u&'O2Q1SeS1ZO1S1[!u5,!tx$S1\!u8'!sw+S1]Q!{N'<GS1^g00<gS1_O1g00=SS1`Q!s3&>3S1a!sP%>QS1b!x2$O2f!sB$oS1cQ10O1O4S1dg00?MS1e!s8$g00?kS1fg00@OS1g!s;'A:S1hg00AYS1iQ1ig00B9S1jg00BYS1k!t9%CDS1l!tq$9O2S1mg00CgS1ng00DNS1o!sL%E1S1p!sL$mQ!sU&8Q1!xH&qO3S1rQ1qO3O4g00ETS1sO7g00F4Q!t^&Q1jO2S1tg00FVf!z[$Dg00GHS1ug00GhS1v!zx&ug00HHf!us$Q1vO3dg00I4!tC$3f1O3O4S1wi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!x~$5i264__x2!s4$6!}T'!|f'=Q1>f0f1O2f1O2O3!y'$5!s+$6f0f;Q15f=O1O2i277__arith!t4$7i286__sat1!s6$8i29!s6%0!s6$9!s<':!s<%2!s6$:i2;4cstr!s4$;i2<5heq_M!s5$<i2=!s5$!t0%=O8g00ISS1x!{''?O2!s1%f3O2O2S1yg00J0!sB%f3Q!~|&IQ1HQ!~['KQ1MQ1OQ1QQ1TQ1WQ1YQ1[Q1]p-0!v+'^!zV$Q!z^&Q1dQ!z-,JSS1z!xI,hQ!yw$Q!yr$K7S1{!sB;[S1|!sB7f4O6Q1f!sA7Q!zh$Q1qg00L?S1}Q1mO4Q1sO7!yz$LfS1~Q1iO1!sg@g00MHS2!uR%3O2S21Q1}Q1r!sr'8Q1tQ1w!yf%!yZ%!yQ%!yI%!yA%i2>4__p!y]%>S22!vO-1f2Q12f1f0!#3-$!~z%>f1f2!#4t/!yb+!s+$>S23f0!#6j%;O2S24!yx+f:O4!yo%!yO%!y[/!yQ%!yI%!y@%!y7%!x^Y!x[3bQ1!{g$S25!xe'Q!x`9Q!x[9!x;A!wB&!x6'S26Q!y-:3O6O7Q!xO'26!wmH>S27!uP'1Q14f1!wV'f1!wO6>S28!wI$!~9-f;f:O3!wCSO5O6!#3N%1Q1yO3S29eQ29Q1PQ1:f4!#=g+2!#;I$2:!#=E'1Q2:O3S2;eS2<Q2;!sR'!#:I&!#=?$2=!sW+3Q2=O3S2>eS2?Q2>Q1Jf8O!#=q,8!sX%@!tL%Q!#@`$9O1f7O2O2S2AQ!#<p+>!#<s%f8O2S2B!#<z2>!#;'%f9O2S2CO2S2D!#=/12E!#<Q&V!sY,<!{'$2S2F!#=/+!#=%%2G!#=%52FO2S2H!#<}12IQ1Lf7!vQ&J!x9&7O2Q!#?t-9!#?t62K!ut'!#>'&2L!um-!x\&S2M!#?b2>!#?b52N!uY15f?!#?X-!uO'O!#?R8?!t8%P!uS3Q!y4&<O2S2R!tk+f=!wK1f>!t^5S!t^/f?!tY5T!tY5f?O2S2U!tT3VQ!#@^&f>O2S2W!tJ&!sP,S2Xf4Q1ZO1S2Y!v_,A!#C@6B!ub%Z!sb,[f8!sb&\!z20BO1f@O2S2]!z28CO1fAO2S2^O2S2_!sv,`!#4c4!#AW$!#4^+!#40@g00MkS2aQ!#8b%:O2!#4=%!#3h:Q1Sf!#=_$7S2bi2?!#=\$6!s9$?i2@!s6%!sT%@!#3<?@i2A!sT%!#8/$Ai2B!s6%5!s6$B!sz%!s+$!#8,0!~z%!~O02@Q2AQ2EQ2GQ2IQ2JQ2KQ2LQ2NQ2OQ2QQ2RQ2SQ2TQ!xT%2XQ2YQ2[Q2\Q2`Q27Q!#5V&BQ15fDO1O2fBfA!#5V/?!uLG!uB%!u8AO4!{<04!#;s$!#4P,7O1f5O2S2c!#6,+!#JP%2d!#5T'2Q2dO3S2eeS2fQ2e!#6,2!#5S%g!sW+4Q2gO3S2heS2iQ2hQ1Jf9!#6,-!#FL$2j!t[&2BO2S2k!#33+2C!z`+!#4P/!zM$l!#5S5=O1!#=h$m!}O5n!#5S6m!#>f11S2oQ1Lf8!ut&p!}W&8!#5P1:!sF&q!td3r!#5S+!#5>%s!#5S/>!}r-!#4G/!sd$t!#5D2@!#5D6u!#5D8@!#6>1!sR$v!#5A%=O2S2wQ1SQ2X!t<'x!#4z/@!t75y!#4z5@O2S2z!t53{!#4z+?!uV,!sM+S2|Q!#4p-B!#4p6C!u6/S2}Q!#4f'2^!#4X7DO1fBO!#Cq,S2~Q2bi2C!~7%!|=%C!{}-A!|C;i2D!sZ%!}1%Di2E!s6%!|{%E!sp-!~{2!{p$!{E02jQ2kQ2lQ2nQ2oQ2pQ2rQ2sQ2tQ2uQ2vQ2wQ2xQ2yQ!vU%!v:%!uf%2~Q22Q!#Ev,CO2fCQ15fE!uc$!#Es-!uOH!uE%!u;A!~~1Q2cO!#[8$NR!~>$x!w;08O1f6O2O2S3!~Z&f6O2S3!#[;$!so%f0O2S32i2F1M!yb$Fg00O0Q30Q31f0f1O4f4f2O6!sU&4!t=$OUQ1=f8f4O2S33f5!#4:+5!||%34!#3a,34O3S35eQ35!#472:!}/$36!sT+6Q36O3S37eQ37Q1Jf;O1Q1\!#3}&FO2!#3z,m!z&8>O1f<O2!#>O2!#425?O1!||$38!|_3!}m638!}i3Q1L!#3d%!xp&:!#4%1<!#BS5!#3{+?!|h%!#3x,!~u$S39!|}3A!#BM4!#4+2B!#4+4!u:0!#?T+!u2'P!#@}%!#B2+@!vm1fA!tC?fB!vREfBO2S3:!tH3!#4,&A!t>+!sJ,!#4&/D!#4&6E!#4&/3;Q!#Aj1EO1fC!#;~$!y14FO1fD!y1/!#OF6!#O<E!#N}A2a!#N}+!#N]&g00P6!stU1mQ1nQ21!#T7&!#OJCS3<Q10Q3!#MP+13O3g00PZ!x9/!#OH$S3=f0fCf>O!sp%!#4\r3!tS%Q33Q1=Q1xf5Q1;Q33f5!#4f%Q7S3>!s7+!sV'f6!#4y+2!yZ$?!yg&8O2S3@O2S3A!uK$QW!vC$A!v]$g00RJ!vg&=f!#5C%B!tH&7!tH$Bf7O2S3CO2S3DQ3>!s8+EO2!sO%Q1xQ2D!t=&9O2S3FO2S3GQ!s[%HQ3E!u0$S:!tH$3Q17Q19!tA$!s7$!s%&!w>$!s107g00Se!#XP$S3IO1S3Jg00TFS3KQ!s6%Li2G1yi2H2y'n0112G0003001012H!s'$!sx/3LQ3J!sM9i2I1xi2J2x!sn%I!sG,J!s'$!yB$G!s+$IS3MQ1>g00TdS3N!vk-UAS3Og00UjS3PQ3DQ3Hg00VQ!uo5!sh$Q!sc,Q3OQ3Pf7Q3Gf0Q3CQ3Cg00W<S3!sc$3CO2O@Q3E!s%$!s9%EO2O@O7i2K5lemm!#hj$Kf4f0!#8j&Q1=f9f5O2S3R!wr&3A!xD$R!xY%SO2!xA$!s5&T!yg$3C!}K$!vX%!xC$;!#;E%D!s?$q!#9q'9Q2qO3S3UeQ3U!sE'P!sE+;Q2PO3S3VeQ3VQ1Jf@O1Q39g00WhS3WQ1=f@f<O2S3X!#QT$2!wk$XO2Q2W!s4'>Q1=fBf>O2f?!#6\4Lf>!#<,%Y!sZ$!#9A,@!#Tn63Z!#9D+C!#92$[Q1SQ3;!sG'\!#8v2F!#E|53]!#E|8F!sy%^!#7f0S3_Q!#lL-E!#7K,!sR,!{r/!s%/g00XYQ1_g00Y9g00Ye!s;%ZN!s-%[7!x|$K!#j^%g00[XS3`!sC%\AS3aQ3ag00\`S3bO1O1!xS%`!s\$bO2!~t$]?O2!#7}&O3!#Rb+a!tR$!s+/bQ10f7O2f4!#S$&O4f2!s>&6O2O4f1!sX68O2f5!sX-3!s2,O4!#94b1}!#m\,8!#mb'1S3c!ue$!#9N0!t4X1o!s+$!#nm+g00]kS3d!t9&O2S3eO3Q1nQ!#oK&^PS3f!w+$!s+$!s_%!sW'2S3g!s9'cO2S3hO3Q1qO3!sN-8!t&-iO3!u=g!#<Y%!t1'!v>:!v#H!uR-g00_!#7a$qO2Q3gO3Q3hO3!v,&p!sN$iQ3e!u:+O8O8!#j@JL4__x3!s4$Li2M4__x!sH%Mi2N4__x!sP%Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$!#74$!s%82Q13f6!#6=-1!s5%!#;-%f3f4O2f2O2f5!#<k$RQ13f9!sX/3!#;Y%3Nf4!#Vy$!#Jq$Q1>f7f8!#r`%!#?=-!#?C'!#l6,L!s+$M!s+$N!s+$O!s+$P!s+$Qf0!#MO$GO1fB!#5{%FfBO2fCO2f9f:f;fFf6f<f>O!#?G$7!#@'E!#?q/i2R1!#uD$Ri2S1!#sU$Si2T1q!s1$Ti2U1!#@]$U!#9e,!ut+Q3SO1Q3?O2Q3@!uw&Q3T!vW'!$%_$=f:!sW-CO1Q2DO2S3jQ3F!sZ%!#@:%Q3>f!#:,&:O2S3kO2Q3>f;Q3k!vq%!$%T%_Vf:Q!sf$!#My+!#fi%3lO!#MK,lO3S3meQ3m!sO'X!sE+8Q1XO3S3neQ3nQ1Jf=O1Q2MQ!#:S$=!#@t$of!#L6'Q3oO2Q24!#:S/?f;O2!#Mn$!#:S1Q1=f>!u=%p!#<K$!s]%p!s1'f<!s;+1;Q!#;e$!#M'8>!#Lt%!#fM$!#kH2AO1!#;|$!#Rb0]!#Km>Q2^!#M-@_!#Kd13YQ3ZQ3[Q3\Q3]Q3_!#M@%C!t^-fD!tR1fE!tQ?fF!#M@EFO2S3q!#M@:E!t>+!sJ,!#M@/H!#M@6I!#M@-!#M=2IO1fGO!#M=8JO1fHO!#M=-3<Q3=!zq+IO2fD!#JQfi2V7!#~Q$!#ga$Vi2W!s7&!#~c$W!s+$!#XQ3>Q3Ef6O2f0O6i2X1H!sA$X!s+$Ui2Y3HM!$$x$Yi2Z2H!~L%Zi2[3Hk!u,%[i2\2H!$#,$\i2]1!$#%$]!s+$F!}\+g00`7f3!$&L$!ur$1O2S3r!}e%2Q3rO2O3ei2^2Hk!xK$^i2_1!s1%_!#H-$i2`1n!s1$`o").
Qed.

Lemma lo16_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^16 = E mod 2^16.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_sx16 : forall w : word, bv_unsigned (sx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold sx16. rewrite lo16_unsigned_wz. apply (swrap_mod 16). cbn. lia. Qed.
Lemma lo16_zx16 : forall w : word, bv_unsigned (zx16 w) mod 2^16 = bv_unsigned w mod 2^16.
Proof. intros. unfold zx16. rewrite lo16_unsigned_wz. apply Z.mod_mod. lia. Qed.
Lemma lo16_swrap32 : forall x, (bv_swrap 32 x) mod 2^16 = x mod 2^16.
Proof. intros. apply (swrap_mod 32). cbn. lia. Qed.
Lemma lo16_mod64 : forall x, (x mod 18446744073709551616) mod 2^16 = x mod 2^16.
Proof. intros. change 18446744073709551616 with (2^64). apply mod_pow2_mod_pow2. lia. Qed.
Lemma lo16_lor : forall a b, (Z.lor a b) mod 2^16 = Z.lor (a mod 2^16) (b mod 2^16).
Proof. intros. apply lor_mod_pow2. lia. Qed.
Lemma lo16_shl : forall x k, 0 <= k -> (Z.shiftl x k) mod 2^16 = (Z.shiftl (x mod 2^16) k) mod 2^16.
Proof.
  intros x k Hk. rewrite !Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia. reflexivity.
Qed.
Lemma lo16_idem : forall x, (x mod 2^16) mod 2^16 = x mod 2^16.
Proof. intros. apply Z.mod_mod. lia. Qed.

Lemma lo8_of_lo16 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = y mod 2^8.
Proof.
  intros x y H. rewrite <- (mod_pow2_mod_pow2 x 16 8), <- (mod_pow2_mod_pow2 y 16 8) by lia. rewrite H. reflexivity.
Qed.

Lemma lo8_wrap8 : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 y mod 2^8.
Proof. intros x y H. rewrite wrap8_mod, Z.mod_mod by lia. apply lo8_of_lo16. exact H. Qed.
Lemma lo8_wrap8_land : forall x y, x mod 2^16 = y mod 2^16 -> x mod 2^8 = wrap8 (Z.land y 255) mod 2^8.
Proof.
  intros x y H. rewrite wrap8_mod. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite !Z.mod_mod by lia.
  apply lo8_of_lo16. exact H.
Qed.
Lemma hi8_lo16 : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)))) mod 2^8 = wrap8 (Z.shiftr (wrap16 y) 8) mod 2^8.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_tremit ()) [] "##gup%1p%2p'2g00`^g00aAS10g003ZS11Q!s%1g004?S12O1O1O1S13O1S14!s2%5O1S16O1g000NS17g006WS18Q!s1$Q7S19g00a_S1:Q16f1O2g002_S1;g003<S1<!t2$!t&$S1=Q1<Q14O1S1>O2S1?O2Q19f0Q1?O2O3g00NRS1@!t'%bIQ10Q!t\%Ag00boS1BQ!t6%2O2!sq$!sC$CO2S1DO2Q17Q!th$f0Q19Q!sS+3O2S1EQ!sN%FQ1;Q1=!s4&GO2S1HO3i201zpB0120g007NS1I!st$9Q1DQ!sL%JO2!sv$Ag00cOS1KQ1AQ1DO2O2S1Lg00d5!s8+6!tV%Q1LQ1JO3Q!uI$Q1H!tp+!t$$:Q16Q1KQ16f0O!uH$G!v-$g00ddS1MQ1Bg00f5S1Nf3O1!u%$O1!t]&OO3!t~%!t'8f0!sM&PQ!sP?f0!sE6!vX%Nf2!tA&S1Q!th&!u3/!v{'4O2S1R!sO$!tA&SQ1P!sz4f2!xR$S1T!sm-S!sp$9Q1Bf0!sh/U!s-$!tf9T!tb&V!sR&W!sv/f0!s['g005AS1X!s`'E!tM&Y!tM1U!t31g004dS1Z!sV$!ui1P!tO'9Q1R!ss$!u$,!tx3ZQ1Y!vQ6Z!s`$G!xW+!vD-E!sJ$!tQ&5]S1[Q1Pg00ISS1\Q1G!sf%!xD&!up&]!z9%^!t32f!y8'_!s-&`Q1]!t8,!{>%RO2!xp,RO3S1aeS1bQ1ag008K!sj&g001GS1cg001cS1df1O2S1eQ1cQ1d!t+&f!s4'Zf3!v'%2pB1000!s+%g009<S1g!}%,hg009dS1i!s\$=O2S1j!sj'!sG$kQ!sB&!t-$l!sn%S1m!s/'n!sT'!sb$og00:@S1pg00:\S1q!t8%f1!ui$000i212Ha!uu$1S1rQ1oQ1pQ1f!tt+!s>$sg00WhS1t!{=&8O2S1u!yK&v!t@'uO2!s1'!s?$w!s4'!~+&f:O!{N%!u{1S1xQ!uy&>O2S1yQ!ui,>O2!uf'?!s\'S1z!s/'{!t~'!uN%>!uN,!uH'|!sH'w!uH1}Q1tf:!tw&~!t=%!tn%!u+,f<!t|720Q1t!~@,<!{Q&S2!yp&2!u{'21O2Q!xp,!~t->!|,0!t,23Q1tf9!{1&!te$9O2S24!sq/f;!sa6!te$Zf:!tU&5!si-Q25!tZ3Zf<!|=,!so1f5Q1Ig00;@g00;f!yd'O2Q1jeS26O1Q1zf9Q!s0%m!|A$7g00<GS2!s-$gS28O1g00=SS29Q!s3&>3!sM%>QS2:Q17f2O2f!s?$oS2;Q17O1O4g00?MS2<!s5$g00?kS2=g00@OS2>!s;'A:S2?g00AYS2@Q2@g00B9S2Ag00BYS2B!t6%DNS2C!s1%^PS2D!s1%CDS2!#3V$2O2S2Fg00gGS2G!sD%MHS2!#8O$=O2S2IQ1AO3S2JO3Q!s\&!#=E%2S2KO3g00CgS2LQ!t7$Q2KQ!t5$Q2JQ2FO3O3!uG$ETS2MO7g00F4Q!u<&Q2AO2S2Ng00FVf0f2!w9%GHS2Og00GhS2P!#44$!s6$HHf0f2O2Q2PO3dg00I4!t\$df1O3O4S2Qi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!|6$5i264__x2!s4$6!x?%!#64&[Q1\!#6Y%f!{8$[f1Q1\Q1G!#=-$O3!|b$5!s+$6f0Q19f>!yq&!y~$>!y~/i277__arith!tW$7i286__sat8!s6$8i29!s6%5!s6$9i2:!s6%0!s6$:i2;!s6%1!s6$;i2<!s6%2!s6$<i2=!s6%3!s6$=i2>!s6%4!s6$>!s|'?!s<%6!s6$?i2@!s6%7!s6$@!tZ'A!s<%9!s6$Ai2B5heq_X!s5$B!v@/Q1]!u]&!w}$^O3Q!#<M%!sD%`!v0'!#9w&2RO2S2S!#:=22!vK,S2T!#::/@!su'`Q1ZQ2!#;s$S2UO!#<7,2T!#<#,S2V!s\'d!sI19Q1[Q2Tf0O!#=98`Q!sa,`!sa/!#?%+!#;r&`!xV&!uW%g00gjS2WQ1_Q1G!sJ':Q16f5O2S2XO!#<H&1Q2XO3S2YeS2ZQ2YQ1hQ1nQ1rQ1sQ1vQ1xQ1yQ1{Q1|Q1}Q1~Q20Q22Q23f3Q26O1S2[Q1zf7!s3&\Q1mQ27Q28O1Q!#3{%Q!#3]%Q!#3V+P6!}8,?Q2@!s%$AQ2=!s=9BQ!~+&LQ!~v&dO2S2]O4Q2MO7O6Q2NQ2Q!x~$!z?%!z5%4!xC'GQ1dO3g00PZ!#6[%!{-%!y~%?!zb%S2^!s/$:!s+$;!s+$<!sA%!s+$!zs&!sY-BS2_O3O6!x~'d!wA$hKQ1`O1O6Q2Ug00hl!y<%g00iOS2`!z9$Q!w4RQ!w,$Q!v~H!veB]g00MkS2aQ2J!v_&!v]=l!vG9b!vGSO3!vF%ZQ2S!za'j6!zn%Q2RQ2_O4!vf%2R!#5,$!{:$O2f0O6i2C2H!tV%C!#JV%!sH%GO2!sp%Yf0!s7%Q1bQ1a!vv1!#Ae&7O2S2c!#?S$2d!#=%&cO!#?T/!sR&9O2S2e!#?_7f!wj1tf9!sy&gQ24!#@G/;!sf8h!#@G/;O!#@G&i!#3P%!#BT&2iO!#@G9=O!#@G=kQ!{,U!vT62dQ!u`22gQ2hQ2jQ2kQ!xoV5O6i2D1!#7[$D!uC$Y!u<$g00k<S2l!s6%!x%32X!v|&m!v5'X!ww2!xA&!u~3n!wm37!so&o!#CV%7!sn1!x5&!sm3p!wt&2e!wm&q!wm&r!t^'q!wm2!x7&!so3s!}yrL?S2t!#5e&CO2!~%Dk!~%7!x5MS2u!}y%FQ2lQ1EQ1CQ!s9'Tf1O6!za$W!#<#$2WQ1V!}E$!yi/mQ!w\22oQ2pQ2rQ2s!ztPS2v!tG%Nf2O1g00kef2O!tR$MQ1Q!s9$m;!s0$!tf&H!tf,FQ1GQ!sg'!#X,+Q1H!#3T%nPQ1HQ2`!sQ&!u9N!{|NO3g000lS2!z@+HO!#M{$!ty%O2!#4s86O2S2x!#U2%!z?%x!#4p2u!{06!#OB&<Q15O1S2yO2!#OG+!s4%!#OG$;Q1=!s7$S2z!#OR'2{!sl'!#OO,2y!#OO2!sE'!s{%z!tP-!sC$!#:y>f6!#L7$2{f:!#LA-!|74:Q17f1O2!#?4,JS!|;7g00K7S2|!#?PU]Q2tQ2F!|a&S2}!sVBFQ!#<<-O7g00LfQ2@O1Q!tN;!syIG!s2$IQ16O3!t++O8!~C;!#Je$!sZ$!x~&!#E2$i!#JX%O2!s?$eQ1if1!wg$!wi05!#br1A!#9^-f=O!t:%!#3F$A!{,%!{?-!#8UF!#IH%!sh-C!#bh$:Q1AQ!#c5%F!#>6+E1E!sL$Ei2F1H!uU$Fi2G1y!s1$Gi2H1w!s1$Ho").
Qed.

Lemma srlw_val : forall V k, 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land V 65535)) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k Hk. rewrite (Z.mod_small k 32) by lia. unfold wrap16.
  assert (R : 0 <= Z.land V 65535 < 2^16) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia).
  assert (E : bv_wrap 32 (Z.land V 65535) = Z.land V 65535) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia).
  rewrite E. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as P.
  split; [pose proof (Z.div_pos (Z.land V 65535) (2^k) ltac:(lia) P); lia|].
  apply Z.div_lt_upper_bound; [exact P|]. nia.
Qed.

Lemma lo8_wz_wrap8 : forall X, 0 <= X < 2^64 -> bv_unsigned (wz X) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite unsigned_lit by lia. rewrite wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.

Ltac bits8 :=
  unfold wrap8, wrap16; change 255 with (Z.ones 8); change 65535 with (Z.ones 16);
  rewrite <- ?Z.land_ones by lia;
  apply Z.bits_inj'; intros n Hn;
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ];
  destruct (Z.ltb_spec n 8); cbn [andb]; rewrite ?andb_false_r; try reflexivity;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end;
  cbn [andb xorb negb]; rewrite ?andb_true_r, ?xorb_true_r, ?xorb_false_r; try reflexivity.

Lemma lo8_unsigned_wz : forall E, bv_unsigned (wz E) mod 2^8 = E mod 2^8.
Proof. intros. rewrite unsigned_lit_wrap. apply mod_pow2_mod_pow2. lia. Qed.

Lemma lenb0 : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 (Z.land (wrap16 len) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb1 : forall len, bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb2 : forall len, bv_unsigned (wz (Z.lxor len 65535)) mod 2^8 = wrap8 (Z.land (wrap16 (Z.lnot len)) 255) mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma lenb3 : forall len, bv_unsigned (wz (Z.shiftr (Z.lxor len 65535) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8) mod 2^8.
Proof. ltac2:(KReplay.run1z (kr_t_ZA_tremit ()) [] "##Z;p%1p%2p'2g000NS10g00NRS11Q!s1$Q7S12g00boS13g00ojS14f0g003<S15g00]kS16Q!s%Lg004?S17O1!s$B2Q!t,$3ZS18Q!s%&!s\&S19O1S1:O2S1;g002_Q15!sG,Q!s@%<O2S1=!u=%6WS1>Q10f0Q!uE$ddS1?Q!uH$f5S1@Q1@g010HS1Af!tO&!sl$O1Q1<O2O3i201zpB0120g005AS1B!t$$10fS1CQ13Q!v5%11DS1D!t]'!tu$EO1S1FO1S1GO2!tj&HQ1DQ1:O1S1IO2S1JQ10Q!tp,Q!sy&C!s%$!ta$Q!sd%!si'Q1IO2!tj&!te%Q!t`$!sZ'!sc-0!sc9S1K!s-&L!tK+!sa'4f1!sT2f0!t6'g011bQ1JQ!s^$g001GS1Mg001cS1Nf0O2S1OQ11g00GHS1Pg012ES1Qg012cS1R!t/&!t]%S1S!v0&Tf1O2S1UQ1RQ1I!s3%VO2Q1P!ti$Pf0!s@$!uT43!uT4S1W!v<&IO2f2!x+%11b!u5$1Q11!sz$Q!su'!sr-2!sr&S1X!s-&Y!sx&Z!vI&[!tg%\Q!tj0!st'!uO$3!tX,f2O2!uF&2O2S1]O2S1^!vi+!tZ2Z!t&%_!t&3^Q1Qf0Q!sd%`!sb3RQ1Sg005]S1af!{a'bO2S1c!sj-`!t3$!t6%W!te%]!s'&!sw'S1d!sz%g013DS1eQ1Rf2Q!sr%f!s`$G!s4&gO2Q!sT'!s?$Y!s?&h!v11!si$3Q1af!w`'iO2S1j!ss'!s4$k!tV&S1l!s[$`!td2m!vD1X!t9&nQ!tU%!sE2!x3&!sI$o!sI&!ta+l!u|'!vn$kO2S1p!v#5!u|,bS1qQ1fO1!sj8Q1pQ!u4+!sh94@S1rQ1bQ1F!yE3eQ1jf0!sd+Q!s%-qQ1jO1S1sf0!}/$!t0<Q1r!xa+t!t,5Q1rQ1i!tJ$S1u!sq'!t8/sQ1uO2Q!sC'f0!t0,g014]S1v!t/&g015?S1wg009dS1x!tF+yQ1MQ1:f1O2Q1tO3Q1r!x\&!tY$wQ1xf3!s6&!sO$3O2!y936Q1af5!sw&zO2S1{!u2$z!u2&|O2S1}!t1%!vG2{O1Q1|O2!s'$S1~f1O2f1O2O3f1Q1xf4!tI&v!st'!ta%!s4,MQ1FQ1z!sh%3!tE$af6!tZ%20!tO%21!uB+Q1af7!sD&2!si/22!uN5:Q1af9!sT$O2S23f1O2g00GhS24!uB523O1S25!u8'Q!sJ$24!uB+Q1af8!tI&6!tI&!tg%eQ23!sP$S27!xu+f0!vK4Rf;Q1af:!t`+8O1S29!t8,!tB/!#4Q3!s%$25!t7&:!s-&;!s-&<!z>-eQ28!s=$!#5A+S2=!sq&2;Q!s2,:!s2-5!s20!u=-29!zS,07NS2!t4$25O2Q27g015c!vZ$O6Q2:g016BS2?Q25!s8%;Q2?Q2:!s3%<!s3$;!s3$1Q!s6$!u3$@!s>$<!s>+7!s>&A!s>$7!s>%!tD%AQ2@O3ei222H0!td$2!#<P$!xt%6O2p-0!#;_$<GS2Bg00<gS2CO1g00=SS2DQ!s3&>QQ10f1O2S2Eg00?MS2FQ10!sB$JSS2Gg00@OS2H!s;'A:S2Ig00AYS2JQ2Jg00B9S2Kg00?kS2LQ!sQ&Q2IQ!sG$Q!sB$BYS2M!t`%MHS2NQ1!{='Og00L?S2Pg00DN!sI%CD!sF$7O2S2QQ!sT&!z2$RO3S2SO4g00ETS2TO7g00LfS2UQ2JO1Q2G!tO7Q!tf9Q!ta$Q2Qg00MkQ2RO4Q2TO7Q!st&g00K[!s_7f3O6O8O8g00F4!sG,KO2S2Vg00FVf0f2Q!y:&4!}K'g00HHf0f2!{F%3dg00I4!uS$Nf1O3O4S2Wi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!xt$6i274__p!s4%7!xs%!#3e&af!vc%O2Q1yf3pB1000!s++126!s+$7f0!#3H/28g016aS2X!}P'!~//29Q!s?%X!#321:f1f5O4i287__arith!t}$8!zk,n20021210!s#$211000!s'$i292b0!sU$9!s+$1!t_-}!tR0~!tB/ei2:1H!t/$:!{t+:f4!#4Q'2X!#4F@7Q20O2O1Q21O2!s'&!uS'!#491!sq-Q2X!#B',!xa&X!tr0XO2S2Y!s-&Zg017AS2[Q2Y!~J'1}!sC&\Q2[Q1}!~J/\Q2ZO3e!uN,!vW/1!vW/!vQ1Vg017aS2]Q1:f1Q2B!~Q$Q!~Y-oS2^!zx&!~R%!|5B!}=%NO2S2_Q2P!|>/VQ2W!zo%!zc%!zZ%!wH$N!z3$f!tl%8S2`!sr$!t\1Q2E!tR,!}xW!t^%Q!t^&S2a!}y'Q2aO8!tn;!|B%!uL$O!tz%f1O2!{y/f0f2!#5t$b!u6'cO4O6Q1gQ2]!|e$b!uC5!vtP!u1%O!viJF!vi,!vfZ!v9-!tfFS!tf&!vcOQ1b!vd1Q!v\,d!v\%og018Nf2!v]$dO3O6Q1ng0191S2e!#Lt+Q1b!sB%hQ2eQ1X!s9/_g019TS2fQ1Y!{I&!wa&cg01:9f2!sT/UQ2fQ1S!sO1\!s|$Z!#OQ$!sM$!#NL$[!#Nt$!~_$e!s5%!sG1T!sG1T!sG+i2;2Hn!v1$;i2<1!s1%<O3Q12Q1KQ1<O2g01:\S2g!s6$:Q2`!t$%2Q1H!sF$Q2g!s1$!sA,!#Rt$=!sJ$?Q13Q1@!s%$Af0!#U}6e!#V]$a_g00aA!#W]&E!#W]%2hg00cOQ2hQ1;!#8\$!tc%;?Q1;O1O6i2=3le!u1%=o").
Qed.

Definition nbv (BB BV V : Z) : Z := wrap16 (Z.lor BB (Z.shiftl (wrap16 V) BV)).

Definition sbF_PB (PB : arr) (PD BB BV V l : Z) : arr :=
  if 16 - l <? BV then arr_set (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) else PB.
Definition sbF_PD (PD BV l : Z) : Z := if 16 - l <? BV then PD + 1 + 1 else PD.
Definition sbF_BB (BB BV V l : Z) : Z := if 16 - l <? BV then Z.shiftr (wrap16 V) (16 - BV) else nbv BB BV V.
Definition sbF_BV (BV l : Z) : Z := if 16 - l <? BV then BV + l - 16 else BV + l.

Lemma send_bits_sbF : forall s PB PD BB BV V l,
  send_bits (upd4 s PB PD BB BV) V l = upd4 s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l).
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV, nbv.
  destruct (Z.ltb_spec (16 - l) BV) as [C|C].
  - rewrite send_bits_flush_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; exact C).
    unfold sb_nb, Buf_size. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
  - rewrite send_bits_keep_eq by (unfold Buf_size; rewrite TrSmallModel.upd4_bi_valid; lia).
    unfold sb_nb. rewrite !TrSmallModel.upd4_pending_buf, !TrSmallModel.upd4_pending, !TrSmallModel.upd4_bi_buf, !TrSmallModel.upd4_bi_valid.
    apply TrSmallModel.upd4_upd4.
Qed.

Lemma nbv_canon : forall BB BV V, 0 <= BV -> nbv BB BV V mod 2^16 = Z.lor (BB mod 2^16) ((Z.shiftl (V mod 2^16) BV) mod 2^16).
Proof. intros. unfold nbv. rewrite !wrap16_mod, lo16_idem, lo16_lor. reflexivity. Qed.

Lemma or_sllw_lo16 : forall A V k BB, A mod 2^16 = BB mod 2^16 -> 0 <= k < 32 ->
  bv_unsigned (wz (Z.lor A (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) mod 2^16 = nbv BB k V mod 2^16.
Proof.
  intros A V k BB HA Hk. rewrite nbv_canon by lia. rewrite lo16_unsigned_wz, lo16_lor, HA, lo16_mod64, lo16_swrap32.
  rewrite (Z.mod_small k 32) by lia. rewrite lo16_shl by lia. reflexivity.
Qed.

Notation Wem L := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (only parsing).

Definition ct_readable (W : list ivl) (m0 : mem) (T : Z) (fc dl : arr) (n : Z) : Prop :=
  forall m', munch W m0 m' -> wmono bsegs m0 m' -> mem_inv bsegs m' -> forall i, 0 <= i < n ->
     ov_read_bytes bsegs m' (wa (T + 4 * i)) 2 = Some (le2 (wz (arr_get fc i)))
  /\ ov_read_bytes bsegs m' (wa (T + 4 * i + 2)) 2 = Some (le2 (wz (arr_get dl i))).

Lemma ct_readable_rebase : forall W W' m0 m T fc dl n,
  ct_readable W m0 T fc dl n -> munch W m0 m -> wmono bsegs m0 m -> sub_fp W' W -> ct_readable W' m T fc dl n.
Proof.
  intros W W' m0 m T fc dl n H MU WM SUB m' MU' WM' MI i Hi. apply H; [|eapply wmono_trans; eassumption| exact MI| exact Hi].
  eapply munch_trans; [exact MU|]. eapply munch_weaken; [exact SUB| exact MU'].
Qed.

Lemma ct_readable_ro : forall W m0 T fc dl N n, (forall m, mem_inv bsegs m -> bytes_at bsegs m T (u16s (avct fc dl N))) -> n <= N ->
  ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n HB HN m' _ _ MI i Hi. specialize (HB m' MI). split.
  - apply (ZA_trrod.u16ro_read m' T (avct fc dl N) (2 * i)); [exact HB| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (ZA_trrod.u16ro_read m' T (avct fc dl N) (2 * i + 1)); [exact HB| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Lemma ct_readable_rw : forall W m0 T fc dl N n, u16arr bsegs m0 T (avct fc dl N) -> 0 <= N -> n <= N ->
  disjoint_from W T (4 * N) -> ct_readable W m0 T fc dl n.
Proof.
  intros W m0 T fc dl N n ARR H0 HN D m' MU WM _ i Hi.
  assert (ARR' : u16arr bsegs m' T (avct fc dl N)).
  { eapply u16arr_transport; [exact ARR| exact MU| exact WM|]. rewrite avct_length. replace (2 * Z.of_nat (Z.to_nat (2 * N))) with (4 * N) by lia. exact D. }
  split.
  - apply (u16arr_read bsegs m' T (avct fc dl N) (2 * i)); [exact ARR'| apply avct_nth_fc; lia| lia| f_equal; lia].
  - apply (u16arr_read bsegs m' T (avct fc dl N) (2 * i + 1)); [exact ARR'| apply avct_nth_dl; lia| lia| f_equal; lia].
Qed.

Tactic Notation "sb_or" ident(w) ident(LO) constr(BB) tactic3(HA) :=
  match goal with
  | |- context [wz (Z.lor ?a (bv_swrap 32 (Z.shiftl ?V (?k mod 32)) mod 18446744073709551616))] =>
      let Ew := fresh "Ew" in
      remember (wz (Z.lor a (bv_swrap 32 (Z.shiftl V (k mod 32)) mod 18446744073709551616))) as w eqn:Ew;
      assert (LO : bv_unsigned w mod 2^16 = nbv BB k V mod 2^16) by (rewrite Ew; apply or_sllw_lo16; [HA | lia]);
      clear Ew
  end.

Ltac sbf_b0 L Gp PB PD nb LO :=
  repeat zs;
  pb_store Gp PB 65536 (dl_Ab L) PD (wrap8 (Z.land nb 255)) ltac:(apply lo8_wrap8_land; exact LO).
Ltac sbf_b1 L Gp GD PB PD nb LO :=
  repeat zs; rd_c2 GD 55%nat 1; zs; repeat zs;
  pb_store Gp (arr_set PB PD (wrap8 (Z.land nb 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)) ltac:(apply hi8_lo16; exact LO).

Lemma srlw_val16 : forall V k, 0 <= V < 2^16 -> 0 <= k < 32 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 V) (k mod 32)) = Z.shiftr (wrap16 V) k.
Proof.
  intros V k HV Hk. rewrite <- (srlw_val V k Hk). unfold wrap16.
  replace (Z.land V 65535) with V; [reflexivity|].
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. exact HV.
Qed.

Lemma srliw7 : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 7) = Z.shiftr x 7.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZA_tremit ()) [] "##ftp%1p%2p'2g000NS10g000lS11g001GS12g001cS13f0O2S14g009dS15f0g002_S16g003<S17g003ZS18g004?S19O1O1S1:Q!s@$]kS1;Q!s%,!sD&<!s,%=O1S1>O2S1?O2O2S1@g01<]g00aAS1AQ18!s%1!sd$!s$%S1BO1S1Cf1g009<S1DQ!tB$Q!s>%EO2S1FQ15Q13Q1:O2S1GQ12!s4$EO2!s?'6!s[$!sS$HO2pB1000S1I!s/'J!sY'!sg$Kg00:@S1Lg00:\S1M!sc%f1O3pB0000i202HapB0120S1NQ1KQ1L!si'HO2S1O!t$%pB1!sI$PQ!u,&!uz$QQ!tr,>!tr,?!tg,R!s/'S!t&'!tR%>!tR,!tL'T!tL1?O2S1U!tL1V!vZ$7NS1Wg00;@S1Xg00;f!uh'O2Q1GeS1YO1S1ZQ1Rf4Q1YO1Q1IQ!yF$<GS1[g00<gS1\O1g00=SS1]Q!s3&>QS1^Q10f1O2S1_g00?MS1`Q10!sE$JSS1ag00@OS1b!s;'A:S1cg00AYS1dQ1dg00B9S1eg00K7S1fQ!sQ&Q1cQ!sG$Q!sB$?kS1g!sB:BYS1h!u#%MHS1iQ10Q13O2S1jg00L?S1kg00CDS1l!sA$9O2S1mO4g00ETS1nO7S1oQ!t,9Q!t$$Q1mg00MkS1pg00gGS1q!s<$!t9%!yR$rQ1AQ1=O1O3S1sO4Q1nO7O7g00LfS1tQ1dO1Q!uU9Q!tLEQ1pQ!tB&rQ1CO3S1u!t2+O8g00F4!sg,eO2S1vg00FVf0f2Q!xm$GHS1wg00GhS1xO2g006WS1yQ!s;$HHf0f!x~$xO3dg00I4!vd%f1O3O4S1zi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zl$!sr%@Q11!zl%!yF%{Q15f1!|F$!{g'!zw$4f0f8f7O2i257__arith!s{$5i266__sat3!s6$6i27!s6%1!s6$7i28!s6%0!s6$8!s<'9!s<%2!s6$9!sb%!t[$!tQ'6Q1:g002AQ1CO!tk$|O2O2e!sK-g01=I!sE&O2eO3Q1y!z2%bIS1}Q1Cf1O2f1O3g00NRS1~Q1!wB$0!sO+`7Q1Cg00boS20f0Q17Q1<O1S2!sy$Q20f3Q!s2$3i2:1z!vY$:g01>2Q1CQ20f2!sE$S22Q!t+$g004dS23f2!#5>%!so&10!w0%g00TdS24Q23Q1H!zf%25O1S26f0O2Q15f0Q25!wE%!t:'_f2!tg$!#76$B!#72%27Q1QQ1SQ1TQ1VQ1ZQ1Rp-0!t9$[!~m$Q!~u&Q1_Q!~a&Q1a!{;9!{l;g00K[S28!sE7f3O6O7S29Q!|[+oO8Q1vQ1z!zR%!zF%!z=%!z5%i2;4__p!zC%;!t~'1Q14!z@$2:Q1{!z7/!s+$;f0Q15f6!#6Q$2;f6f5O!z/%5!yg%!ys/!v55!v/3g00>oS2<!uH&!v9'!~N@j!~N$iQ10Q27O2S2=!~K&!uf;!#9A%!sS%>f0!t};S2?O4!#9%%!yO$27O2O2g01?@f3Q27f3g008KS2!s5%O2S2A!}k&3O2!s`'!s>$B!sn,5!sn&!vk+000S2CQ2?!}%%Q2AQ2C!yY;g00XYS2DQ1\g01?lS2Eg00[XS2F!sD%\`S2GO2S2Hg00Y9S2Ig00YeS2J!v@$HQ!sO+AS2KQ2KQ2G!zu%LO2S2M!}J$]?S2N!|-%!wg%O3!zrN!z6/!#7QBkg00^PS2O!tl$=Q1mO3!#7S&!zpB!zh02:Q12f1g00ISS2PQ27f1!#6&2!zq/8!zq$f8f7!zn=!wV%O5Q12Q23!xR&!xI$2@f4!s4$!x]&4O2S2QQ!xU/6!xU6Q1FQ1JQ1NQ1PQ2@!#3o&Q1OQ1K!sa'5!sZ3!xw,g00OUS2R!s_'g01@XS2S!#64$Q1:Q13O3S2TO1!s9'Hg005]S2UQ2PQ1:!t,$g00Q7S2V!#5?+WO2O3!t>%g00iOS2X!sC%Q1WQ1Xg01A!~c$YQ1GeO3!#:;'Q2WO2S2ZQ15Q2W!#A^%g01AWS2[g01B3S2\!t5,]eQ2]Q2Rf=!v[%!u0+27!u0&^!u0'f>Q!u&%27Q23f>!vl&Q2V!s2&S2_!u',Q2X!s=$Q2YQ2>!tp1_!#Dk$2_!si+[Q2\f?!sl&`eQ2`f0Q1LQ1Kf8f0f1O2i2<1!#F9$<!w`$U!yQ$<f9!#Cy%Rf3!sW&>!sW%!sR-O!sR&?!#DM&!#6J&!s%-!}v$Q2EQ!}L&F!s+$!}D%LO1S2aO1S2bO2!sA'aO2S2cO3S2dQ2I!s]%g01CMS2e!s1%D6!#5X+fQ2HO3S2g!t-7!s%%b!~R%hO1S2iO1O2!sz'0ZN!s-%[7!s-%TF!#K1$!tZ+hO2S2jO3!t''MQ!tR$Q2f!t7-GO1O2O3S2kO3!s$%Q!#3X%!ur,!uA,Q!ty3i!t_'Q2j!s/'cQ!ss5!#4M'!#4O+g00>3S2l!sZ$!s+%!#9F$f2Q!#HP$5O2O4f1!sD&!s:%4O2f3!sP'O4O4!#=/Z!#:JBkQ!#H$%8!#Oi+O2S2m!#:T'!sh?2mQ1pQ!#;%'O7!#6h+!tu:a!#J#9P6S2n!u9U2=g00CgS2oQ1j!tT'6!#8>I!uo%!ul&2S2pQ2og00DNS2q!t'$!#8T'!vA+!sP&rO3Q2!#8i0!unB!we9!#Af9!u9$!u1I8!wz-sQ1pQ1r!wSbQ!wNW1rQ!wIXuQ2oQ!w4/1rQ1mO3Q2s!v|e!{cF2p!{NIp!vy$s!vy6!tIUg00_3!tQ$mO2!tS$r!tSIr!tS$m!#PK,!s$'!#GrB=4__x!#8d$=i2>4__x!sB%>i2?4__x!#@L$?i2@4__x5!s4$@!#HJ0!s%/1Q2QQ15!#?\%O2Q2^g00PZS2t!#>e&yQ10f4!#;|'f3O2f6!#;i,11f7Q15f5!#Wu&2TQ!sd1Q1H!se&1:f4O2f7!se0!#@z%6O2Q2;O2!s8&24f5O1!s<$15f6f5!#A'2!s+8!#Bl&=!s+$>!s+$?!s+$@!#C+'2ZQ2VfG!#>i%WfGQ23!s5+5f8f9f;f<fFO;!#CG$i2A!#Qr$!#CQ$Ai2B!s6%4!s6$Bi2C2z!#R|$C!#Ca$!#Cm,C!uE'6Q23f@!#<7%u!#>z%u!#Oa%ei2D2H6!sX$Di2E2H!t:%Ei2F2H!t6%Fi2G2H!#E'$Gi2H2H!y2%Hi2I2H!yD%I!tH-!#Sj%!tr%!u0'J!u0%!s<%Ji2K2H!#Kn$Ki2L1H!s1$LQ22g00k<f2Q21!#MsDQ!#MnSk!#Mn&1O2!#MkC!#BL$1O2!#Mh<O3O6!yM+Q23Q1|!#DH%vO1Q22!w4&2Q2vO!#VQ'2Q24g01D_Q1CO1S2w!sQ2wO!#Vb&}Q1Cf2O2f0O6i2M1E!tD$Mi2N2Hx!|j$Ni2O1!s1%Oo").
Qed.

Ltac state_eq tac := f_equal; unfold mkR; repeat f_equal; tac.
