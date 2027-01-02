(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeI5b.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeI5b () := KReplay.lz_vm "#$uuC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1ZARefDeflateInitLib?pow2_range_9_15I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive!sKI3!tR<3pow!v;~e_8_16!tL=add!u6G1!sh<>pow_pos_nonneg!w2>t!w2@1!x/84True!x0>:pow!tH&I!t+?0K!t+19Datatypes4list01I4!t0&9micromega:ZM!s1';!tE%!wa$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!sF<6option02!t3E3!wj<8B!ul&C!z[@CZ!sT$Checker_soundK!|[72eq!|u4!uI-bool!|7?!sF$!}]92eq!z&8!tt-=!tt0C!{k<4find!#5g~_7_15C:!t/`>!t/&SafeI5b9InitState9dFg_head!#4a<6shiftl!uYb6ZIface7arr_get!stb<!vL&!u:$7ds!u9$!vB{3dFgK!t~a=!xO,Rel3dwf01C!zW76eq_!yfe!w3&8arr_fil!x&os!x&d7!v#&7blk_ush!#>&<sub!sC=eqbC!~Y<neg!sD=3orb!z>o:GZIP_STATE!s}pINIT!s}u;EXTRA!t}vNAME!s}u=COMMEN!v#v:HCRC!s}vBUSY!s}u<FINISH!t#%!#;:A2!tGo9ds_status!~VjAd!t+-CheckI!#?|B0!tIb5ZProg3blk!#A7C!#>n85False!#?S3!#Ij-!#7v89!s_$_ind!sE83no!#;Qo=ds_window_blk!#3=ods_prev!s~whead!s~sBds_pending_buf!t,s9ds_w_bits!xF88!#=]$_r!#IQH1!tiusize!#IBD4!tGumask!#=L<mul!tdE5!tdo>!{y,size!#7:ods_hash!xv%!t#w!u$|!wl$!wO59SatDivModCZ_div!#WQ%!#Xz&!yCoMIN_MATCH!yC=div!#5sr!vt%hift!yzslit_buf!wxsC!#4v1!t-s:ds_sym_e!#K;j7arr_len!stb!#>l&9blk_bytes!#4Ys!~s$!s|o7!#;j%!vgi8arr_init!sujinit_u16!sui<!xU&!tpn;!sy'!#Prd!ts3!#Rce!~O4!}L-!}Gparr_u16_o!s}p7L_CODES!szpD!szu8B!twv!vr$s32!vrr9!wq$8!s|e!#69&swrap32!~Op!suk7!su%8!#mC?!#FGpEND_BLOCK!u8i6wrap!#5Vc!tq0?ds_dyn_ltree_fc!t&}dl!t&wd!u-~d!u-v=ds_bl_!u+v!t$/!u&q;!t$%coun!#imvp!#6|ods_depth!s{b9TreeModel9!vp$len!#CFsgzhea!#F3i5wrap8!sri:Z_DEFLATED!uismethod!x_sleve!#m9jZ_FIX!uoq;ds_strategy!$&p?3!|lswrap!#Z_H5!#W{D7!u2>N!#f1p!vP&start!zAsinsert!#f0;:comparison!$/+=7!sL%eK!smG!xEp<ds_lookahead!$02A!$%B6!$02:3!y>D5Psatz!$'%=3nat!$+:7!tB;2!tBK6!tBA!u^O1!#D,?!u|7!$/b2!x=c!#}=1>!#Fd&!$%c$!yBo>ds_match_!|Xt8!|X%_h!s{o=ds_high_water!w,q=!#It%!w+h!#TL-get!#VAf!y+916!t~%!$1z8or!$9uG6!wjslast_flush!zls!#W9&ou!zlp:!t%,!#:Erbi_valid!#:Erbi_buf!$20z6dFg_BQ!zrnFBT2!swe!u|&Overlay4nsymI!sya=!uy/12DX!#|zc!#@84ym_next!usq7sym_okb!s|q9freq_his!t|c!vv1;dmode!#6Zg!t#15!t#$K!xrs!$9r<sym!$BO<prod!yVd9!wX&LzCconfiguration_tabl!#E$<!tK%!#]6b!$BG48cfg_good!t$ylazy!t$ynice!t$t9cfg_chain!t%t7cfg_eta!#4,n=ds!x&$!#Cm$!t$oAds_max!x-$!t+u=ds!x-$!t$uC!u-&!x2$_lengt!t-p9MAX!#~5%!s|n?!#Hx'!u$u>!$4g&!t%uB!u,+available!y<s!u0$!y<t:!u/'!#}+c!#ka-3!#XSo=MIN_LOOKAHEAD!y$sblock!#O~t:ds_opt!$%ve!xx4static_lenI!t$n7tree_id!#DEp7!#lO&!#=d;andb!z9i7!$&E$!stj<!#sj$!#CQ%!#KEy:fill_cells!$Zv{u16!t0&!v6h;!#UB&setK!z>w1!s|x2!s|x3!|:u!#tac!#I[-L1<CHAIN_heads0!t$p5!t$$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma wrap8_range' : forall z, 0 <= wrap8 z < 256.
Proof. intros z. pose proof (wrap8_range z). change (2 ^ 8) with 256 in H. lia. Qed.
Lemma init_u8_range : forall g b i, 0 <= init_u8 g b i < 256.
Proof. intros. unfold init_u8. apply wrap8_range'. Qed.
Lemma init_u16_range : forall g b i, 0 <= init_u16 g b i < 65536.
Proof. intros. unfold init_u16. pose proof (wrap8_range' (g (b + 2 * i))). pose proof (wrap8_range' (g (b + 2 * i + 1))). lia. Qed.
Lemma init_u32_range : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof. intros. unfold init_u32. pose proof (init_u16_range g b (2 * i)). pose proof (init_u16_range g b (2 * i + 1)). lia. Qed.

Lemma cleared_get : forall (a : arr) n h, arr_len a = n -> 0 <= h < n ->
  arr_get (arr_fill (arr_set a (n - 1) NIL) 0 (n - 1) 0) h = 0.
Proof.
  intros a n h Hl Hh. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, Hl.
  destruct (Z_lt_le_dec h (n - 1)).
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (n - 1)) && ((0 <=? h) && (h <? n))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? h) && (h <? 0 + Z.max 0 (n - 1)) && ((0 <=? h) && (h <? n))) with false
      by (symmetry; apply andb_false_iff; left; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace h with (n - 1) by lia. rewrite arr_get_set_same by (rewrite Hl; lia). reflexivity.
Qed.

Section InitState.
  Variable b0 : blk.
Variable bw : blk.
Variable bp : blk.
Variable bh : blk.
Variable bb : blk.
Variable g0 : Z -> Z.
Variable gw : Z -> Z.
Variable gp : Z -> Z.
Variable gh : Z -> Z.
Variable gb : Z -> Z.
Variable cs : cstrm.
Variable wrap : Z.
Variable wb9 : Z.
Variable meml : Z.
Variable lv : Z.
Variable strat : Z.
Variable method : Z.

  Definition S5g : deflate_state :=
    s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 cs wrap wb9 meml) (Some (bw, gw))) (Some (bp, gp))) (Some (bh, gh))) meml) (Some (bb, gb)).

  Definition dFg : deflate_state :=
   {| ds_status := if wrap =? 2 then GZIP_STATE else INIT_STATE;
      ds_pending_buf := blk_bytes gb (Z.shiftl 1 (meml + 6) * 4);
      ds_pending_buf_size := Z.shiftl 1 (meml + 6) * 4;
      ds_pending_out := 0;
      ds_pending := 0;
      ds_wrap := wrap;
      ds_gzhead := 0;
      ds_gzindex := init_u64 g0 64 0;
      ds_method := wrap8 method;
      ds_last_flush := -2;
      ds_w_size := Z.shiftl 1 wb9;
      ds_w_bits := wb9;
      ds_w_mask := Z.shiftl 1 wb9 - 1;
      ds_window := blk_bytes gw (2 * Z.shiftl 1 wb9);
      ds_window_size := 2 * Z.shiftl 1 wb9;
      ds_prev := blk_ush gp (Z.shiftl 1 wb9);
      ds_head := arr_fill (arr_set (blk_ush gh (Z.shiftl 1 (meml + 7))) (Z.shiftl 1 (meml + 7) - 1) 0) 0 (Z.shiftl 1 (meml + 7) - 1) 0;
      ds_ins_h := 0;
      ds_hash_size := Z.shiftl 1 (meml + 7);
      ds_hash_bits := meml + 7;
      ds_hash_mask := Z.shiftl 1 (meml + 7) - 1;
      ds_hash_shift := (meml + 7 + MIN_MATCH - 1) / MIN_MATCH;
      ds_block_start := 0;
      ds_match_length := MIN_MATCH - 1;
      ds_prev_match := init_u32 g0 164 0;
      ds_match_available := 0;
      ds_strstart := 0;
      ds_match_start := init_u32 g0 176 0;
      ds_lookahead := 0;
      ds_prev_length := MIN_MATCH - 1;
      ds_max_chain_length := cfg_chain lv;
      ds_max_lazy_match := cfg_lazy lv;
      ds_level := lv;
      ds_strategy := strat;
      ds_good_match := cfg_good lv;
      ds_nice_match := cfg_nice lv;
      ds_dyn_ltree_fc := arr_set (arr_fill (arr_u16_of g0 212 4 573) 0 L_CODES 0) END_BLOCK (wrap16 1);
      ds_dyn_ltree_dl := arr_u16_of g0 214 4 573;
      ds_dyn_dtree_fc := arr_fill (arr_u16_of g0 2504 4 61) 0 D_CODES 0;
      ds_dyn_dtree_dl := arr_u16_of g0 2506 4 61;
      ds_bl_tree_fc := arr_fill (arr_u16_of g0 2748 4 39) 0 BL_CODES 0;
      ds_bl_tree_dl := arr_u16_of g0 2750 4 39;
      ds_l_max_code := swrap32 (init_u32 g0 2912 0);
      ds_d_max_code := swrap32 (init_u32 g0 2936 0);
      ds_bl_max_code := swrap32 (init_u32 g0 2960 0);
      ds_bl_count := arr_u16_of g0 2976 2 16;
      ds_heap := arr_s32_of g0 3008 4 573;
      ds_heap_len := swrap32 (init_u32 g0 5300 0);
      ds_heap_max := swrap32 (init_u32 g0 5304 0);
      ds_depth := arr_u8_of g0 5308 1 573;
      ds_lit_bufsize := Z.shiftl 1 (meml + 6);
      ds_sym_next := 0;
      ds_sym_end := (Z.shiftl 1 (meml + 6) - 1) * 3;
      ds_opt_len := 0;
      ds_static_len := 0;
      ds_matches := 0;
      ds_insert := 0;
      ds_bi_buf := 0;
      ds_bi_valid := 0;
      ds_high_water := 0;
      ds_self_blk := b0;
      ds_window_blk := Some bw;
      ds_prev_blk := Some bp;
      ds_head_blk := Some bh;
      ds_pending_buf_blk := Some bb;
      ds_strm := cset_adler (cset_data_type (cset_msg (cset_total_out (cset_total_in cs 0) 0) MSG_NULL) Z_UNKNOWN)
                            (if wrap =? 2 then crc32_init else adler32_init) |}.

  Lemma dFg_eq : LM (tr_init (RK0 (s_fin S5g lv strat method))) = dFg.
  Proof. reflexivity. Qed.

  Lemma reset_S5g : 0 <= wrap -> deflateReset (s_fin S5g lv strat method) = (dFg, Z_OK).
  Proof.
    intros Hw. rewrite deflateReset_eq; [| reflexivity | exact Hw].
    rewrite dFg_eq. reflexivity.
  Qed.

  Hypothesis H1 : 9 <= wb9 <= 15.
  Hypothesis H2 : 5 <= meml <= 9.
  Hypothesis H3 : 0 <= lv <= 9.
  Hypothesis H4 : 0 <= strat <= 4.
  Hypothesis H5 : 0 <= wrap <= 2.
  Hypothesis H6 : method = 8.

  Let Ews : Z.shiftl 1 wb9 = 2 ^ wb9 := Z.shiftl_1_l wb9.
  Let Ehs : Z.shiftl 1 (meml + 7) = 2 ^ (meml + 7) := Z.shiftl_1_l (meml + 7).
  Let Elbs : Z.shiftl 1 (meml + 6) = 2 ^ (meml + 6) := Z.shiftl_1_l (meml + 6).

  Lemma dFg_head0 : forall h, 0 <= h < Z.shiftl 1 (meml + 7) -> arr_get (ds_head dFg) h = 0.
  Proof.
    intros h Hh. cbn [ds_head dFg]. apply (cleared_get (blk_ush gh (Z.shiftl 1 (meml + 7)))); [| exact Hh].
    unfold blk_ush. rewrite arr_len_init. reflexivity.
  Qed.

  Lemma dFg_dwf : dwf dFg.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeI5b ()) [] "#%nfp%1p%2p%3p%4p%5p%6p'2g0000p,3wb9p,2H1O2g001QS10g001lS11g002HS12g002fS13Q!s%:g003KS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g0040S1>Q12!sn$!sf&?!tb%O2S1@O2Q11Q1@!sI'!s%2<O1!s$,S1AO1S1BO2S1C!uC$4Mg005nS1Dp,4memlQ!uB$6KS1EQ1E!t@+FO1S1GO2S1Hg0070S1IQ!tU/Jg007XS1Kg0084S1LQ1?O2S1M!tk$L!sO'Q1KQ1LQ1@O2pB1000!s+%S1N!sN%!s\&Og008RS1Pg008nS1Q!t:+f1O3pB0000i202HapB0120S1RQ1OQ1P!sl'!t-/!sF$SQ!u#$Q!u^/!v>$!uY,TO1S1UO2S1VO2S1WQ!u3'Q1V!u0,>!sl$!sH$X!u;3Y!tS'Q!sK%!t{,!tu'Z!tu1X!tu3[!tu'HO2S1\!tQ-H!tQ3!sH$]!tQ3^!tQ1H!tQ5_!tQ1]!tQ3`g009RS1ag00:0S1bg00:PS1cO1g00;<S1dQ!s3'\S1eQ1af1O2S1fg00<:S1gQ1a!sE$<XS1hg00=<S1i!s;'=gS1jg00>FS1kQ1kg00>fS1lg00?FS1mQ!sQ&Q1jQ!sG$Q!sB%jS1n!sB:@NS1oQ!u#$A9S1pQ1a!xL$E!|A/qO1S1rO2S1sg00A\S1tg00BCS1u!sV$4O2S1vO4g00BfS1wO7Q!t?9Q!t:$Q1vQ1tQ!t;0!~4$xO1S1yO2S1zO4Q1wO7S1{O7S1|g00CFS1}Q1kO1Q!u`9!tBB!t<+6O1S1~O2Q!u<$ChS20!tc'!sJ%GO2S21O3S22!tU&!t%A22!uE17O1S23O2S24!u='25O7O8g00DK!so,lO2S26g00Dmf0f2g00E_S27g00F9S28g00FYS29O2g00G9S2:Q!s;$GSf0f2O2Q29O3dg00H?!tH$Lf1O3O4S2;i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{L$4!sr$0!{I$rf0O2Q11f0Q!w]$2<O2S2=!sE'~Q1Df1!vN&>!#6J$2>Q!uq%?!|&04f0!#3B%p,2H2O2S2@i257__arith!tV$5i267__sat10!s7$6i27!s7&1!s7$7i28!s7&2!s7$8i29!s7&3!s7$9i2:!s7&4!s7$:i2;!s7&5!s7$;O2!u6'2Q1;O1S2A!~$$!s9$]!#51&A!{`$2BO2!wE$H^Q1VQ1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`!v\$b!~C$Q!~K&Q1fQ!~7&Q1h!y^9|Q!{B_21Q1tQ!{,3UO2O3S2C!{&IC!}I4FO1S2DO1S2EO2S2F!sn&O7O8Q26Q2;!yu%!yi%!y`%!yX,!y<,G!y<&UO2S2G!y<&GQ2EO2!y91Q2@!xv%!xk%!x`%!xU%!xJ%!x?%!x46:O1S2HQ1X!x4&XQ1BO2S2I!x&$J?!{9-Lf0O2S2JQ1Kf0g00KaS2K!sk$4O1!#8g$2LO!|l$:!#5m$LAS2M!s1%MOS2Ng00NcS2OO1f1O3S2PQ1LO3!u?%i2<1h!uD$<g00P?Q2Og00QRS2Q!v3$L!tX$!t[$!tQ&f1O!{t$R!t>%Q!t9'QnS2S!s1%S=S2T!s1%TKS2Up,2ghf!zV%UZS2Vf2!u7'O2S2WQ1LO4Q1LQ!s1%5!tu%X!tu-!tp%i2=1z!wx$=f0Q1]p,3EhsO6S2Y!tr1!|,$O2S2Z!ts/Q!tn$Q!ti$Q!td&!sP$S2[Q2V!|Z'!td&\!td$S2]!tg$!s4$5S2^!tj%_!tj4S2`g00V7S2ap,4wrap!#@l$2bQ28!s%$!#5c%VTS2cg00W2S2dQ!s%6aQ28Q1a!x[$WOS2eg00XfS2fn010!s#$20000S2gQ2fO2!sW$gQ2e!xr%aQ2gg00Z=S2h!s80[US2i!s80\lS2j!s80^FS2k!s80_]S2l!s80a4S2mO2O2O1g00bMS2nO3f0Q27!u\$nO2S2oQ2oi2>1bn0112>01!u%%!{o$>!v$%Q2cQ!uv:g00bmS2pQ2OO1!uZ,!s6'!u_,!s8'h!s84i!s84j!s84k!s84l!s84!u_&Q2nO3e!x1+dC!sE&nO3S2qei2?3Hh!uU%?Q2qeQ2YQ2`Q2:g00e\S2rg00f>S2s!vR$gGS2tQ2sp,2bwO2S2uQ1}Q2sO!yq$vQ2QQ2r!s6$Q2u!s1,rQ2sp-0f0Q1Pg00giS2wi2@1on10112@0002!y7&i2A1e!|7$AS2xg00hFS2y!t4'f0O6Q2wg00hbQ2w!#3f$zi2B2H!u:%Bi2C1H!sf$Cg00iAS2{Q2vO1e!uY'{!v&$!th%g00iZ!v/%!u=+O1!uz,!u8,!uk'pO2S2|!uk/}!uk0|Q2xQ!t~4Q2z!tl%!tg%!tS$}!tb=k4!tbPhO2S2~!tb-30!tb0~!tbK30!tb=lL!tbPbO2S3!sT-S32!tb/31!tbL2!tb=md!tb<!#>||!#G5VzQ1tQ1v!#>[G!#H~$!#>@,S33!#@?'33!#>NF!#<m%y!#E$+!#>?$!s?,1!s?%1!#>X5f!#VF0!t&$!#>dG!wk&!t2'g00oCS3!{1%!#>j$!s3&!tC&eg010YS35!u%$@Q1a!#;8$f0Q1@O!uE%=!x=m!w:Ag0117S36!wl-!w,@S37!u#-f0O3!v\%S38!u6%1S39!vZT!#AT+!#WW'3:p,3EwsO6!#A[&11^S3;!{`&>Q1?!vv'O2O3eQ!vn4Q2Vf0!#>],3<Q3<O3S3=!w%%S3>!w+~!w+,g0134S3?Q!#G_/!te,@O3S3AQ36Q3A!wJJBQ1aQ3=!wA'CQ!w:V!w#63W!zf&VQ!w/+!tv'!w%8g014mS3DQ1?f0O2S3EQ3EO3S3F!{+~!{+3g015JS3G!si$!v{%?O2S3HQ1vO3S3I!vy$I!vyH!vv$F!#JI%!vsi5m!vh%!vD$!vv'O2S3JO3!#7\~!#7\$!#OZ`!zj,3Q1TO1O1S3KO2Q1tQ!#W]+!#Vu$!#NlM3KQ2>O2Q!#Tm2!#NZO!w7&!sx'g017HS3L!#6t-!#=P%23O2O2!z|+]Q!#6o-]!#6o&S3M!wSN37Q!#5G$]O1S3N!u,MS3O!u0&2L!#Lz&!yA+8aS3P!#57/L!#574]Q!#4fO3BQ3CQ!tqO!tn=::!~~,P!~~6!tdLg01;SQ2VQ1DQ1Hg01<DS3QO!#Pq-3RQ!s8%1Q1LQ3R!s1,!s<+g01=ZS3SQ!sR&S3T!#eD0!wm+3TO1!uwMi2D!#Zl%!sO%D!v0'!u}&>7!~0&!u9'!z$'!u91!s5$!v5,!x,&X!z=0!xT$2VQ1H!uq/UO2!#>F'!#>@~!#Z1$36Q!#:;$22Q3@O3!#6#K!#<T$1Df0Q1UO2!v'%f0Q1G!u}/!#>`&!#`''!wQO!t2'VQ3UO3Q!#X0$1V!tL-X!vc%f0!vR-27!sA%O2Q3Uf0O!t3%C!#?M,!#m7$3Vp,4Elbs!sH&!xQ,?QS!#;S&!wj+!xT'!uP,!xL?Q3D!#?d%5O1S3XO2S3YQ3YO3S3Z!xJ~!xJ-!#;Y%!#?Y&!tR%[O3S3\!xc$\!#;YLZ!x2'Q1XO1S3]!x1N!w+=@l!#;a'!w4'!ts%^!vwAQ3<!vx$!#ry'3_O2S3`Q3`O3S3a!v}~!v}43A!v}'_O2O3S3b!vz$b!vzMa!#?U&!vsiB!#4;&D!zs$W!zs2!tv&!#CS8CcS3c!s1%E1S3dp,2gwQ3!#M[$3E!#Kc1!#^f-1aQ!s`$Q!s[+DQ1?Q1@O2S3eO2S3fO2Q3eO3S3g!#\i$1aQ!s@%hQ3h!#\d%0!#\d/3geQ3g!#Rd&!#B:2Q!ty'FBS3i!#>7&!#B5$!#J'4!tl%!#ay$pf0O2O2!#L+$!uGC!sY&!uA&jO2Q1@O3S3k!u<+!s@%lQ3l!u<9keQ3k!u<DGXS3m!u<+!#DU%3!#@E5!tf'!#dH4f0O2!|&$!#er%!s1%5!u`6!s{%!so&]O2S3nQ3M!s=1[O2S3o!s=,1]!s2$O!u$+HlS3p!tk+g01J;S3q!#ez%Lf0O3i2E1i!tG$ES3rO3O2g01KJS3s!sw'rO3!v$,oQ1]!ui$ng01L]S3t!tW%!#fJ%4O6!tj'^!sp$MoS3u!u9%!#fp,!{x,!#@P1!sc'N!w++P!w++!#3s;!{;-bQ3Y!{p%Y!vm,!{j=b!{j$X!#5%%vO2S3wO2Q3vO3S3x!{j,!s@$yQ3y!yT9xe!s&%!~O9!wS+OBS3z!uO+!#6?3!yJ-g01P]S3{p,2g0!#IS&3!#||&E!#I_%O1S3|!s/'}Q3X!#6p&!sJ%!s%+6!$-=-O1S3~O4S40!#B}$R4S41!#kM$42O2S43!v~$0!u2%f0Q3~O3S44!s9+!v_'!tk1EQ!tY+45Q3XQ3~O4O2!sd&6!sd3!|$%!uW5!uZ+!u9+x!sz%7!u4+48!s/'9!ui02D!s>':O4S4;!uU%SHS4!|q'S4=Q4:O3!uAD!t1,>Q3XQ4:!uA$4:O3S4?!uAK!wH/!uM+qO1S4@!t&%A!uI,B!s/'C!uI&47O1S4DO4S4E!u?%T\S4F!u?+GQ4D!u?G!t#+H!u?$D!u?%!saE3!wW4!u?%!u6$IO1S4JO!yk0O1S4KQ1?Q23!t2$23!t24g01V1!t4<!t~%!s|6L!yd2!sy2WH!w?G!w:'M!t-5N!#<g&!t3/O2O!{s$O!s,%P!s6%!#Q=%4Q!}h040O2S4RQ!s=3;O2S4!y3$!u~+4R!{w&TQ10Q!{}-f0!yu&UQ!t;1!sy1EO2S4V!sy&!sk4Q4S!sl&W!s@$?!t,0DO3S4XQ!uI%!t17~!s~'!~J5p!sG,!#94$0Q1DQ45Q3DQ3Xf!uw$YO2!#we%012ES4ZO3O2S4[!w{%!sx84:!sx39Q!sn4\!sn%]!}q9!sn:>!sn5^!sn%_!sn?D!sn3C!sn5`!sn%a!|U9!sn:H!sn5b!sn%c!sn>23!sn3KQ3E!sn2d!sn%e!}%7!x$/g01X^g01YlS4f!sx,L!th,O1!sz'g!sz%h!}#4!sw2[;S4i!sr,NQ3D!|\'!#CF$!tx0j!s|%k!{j&lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!z_=!t^&~!sn&s!zs&!sY6!y/%10Q!sK&!s+%UQ4q!{g6!sS8!|g&:!|g&t!sg'p!|R8!xg%!t>3t!s+-XQ4o!}7:!scD!tZ&D!~&&u!sw'n!sw,!sy223!t^Cu!s+,!#30&!y^$4m!s{/!#31;!s}KQ23!s~$S4v!s@$4Q4l!t/1!t1_!s{&sQ44!s{:!#PvG!#Ps0g01\IS4w!#Pj%!#P}&!#ey[3~O2S4xQ36Q4x!$=f&4y!sx;!s@=!t:F4:O2S4z!t:$!$A9'4{!t:<{!t:_DO2S4|!t:$|!t:+}!t:<}!$:9X4Q36Q!$A?'!vT>4yO7!s$1!#U7:!yuUs!yu3S4~f!#I}$!#UjH4~eQ4kQ!#Ms$3~Q4jO3O6Q4h!s9-g!s9%e!s9&23Q4d!s9%c!s9&4DQ4b!s9%a!s9-`!s9%_!s9':Q4^!s9%]!s9-\!s9%[!t@-Z!s9$!#>&?3}!#:`350O3O2!sm,!s6$6!vI$!#@$,!#?r3Q4V!#;9$!#?p-eQ4GQ!#P7$4EQ1LQ!#Fj&6Q4=!s?';!s?$<!s?+3!s?'0!s?$1!s?'!u?%!#S}$42g01\gS51g01^=!#Y['1S52!#Ct$t!sM%Q51Q!s9$!#Kr2g01_J!#Nt'~!#FU6`f!sFAbB!sF'!#?b5g01c^!sFAe:!sF+D!sF7fT!sFAgn!sF'!#He8iF!u60!sC1jZ!sC/!{g3eg01koS53!sK$!#Y8&!s5'!#v:N!#`q1!#6w3!#u[ELO2S54Q36Q54!#`kA!u[&1L!{8$!}zO!uY&!sf$g01m!xJ%!sm$!#WJ1!|R$!sN'nXf0O1g01odS55O3i2F6method!|]$F!#Vi%55O2p,!s@',2H6!#at2215!t@%55!#z<~!#z<&!#7RU54!$2r/S56Q1{O7S57!#{0'57!$2KI2JQ2<O!$2='Lf1O2S58!$2@$1yO!$2@52lvp,2H3!$2?\Lg022KS59!{`'11Q!s3&!tB&!w>~!w>@56!$6`F3[!$6`+5:!w;,:!w;M11f0Q3XO!$6Y%!w8'!s8%!w835stratp,2H4!w;O!w5+!sh'!w0$!s3'g023`S5;!w5$!wf54nS5<!wf/!s3%Q!sW&!wf~!wffH!|%+=O7!$+,dg026FQ1!$_O'5>O2S5?!$=005=O7!xnR1?O!$<I+5>!$<I+!s?%!$Z63wrapp,2H5!}1\5>g026dS5@!xI/!s3%!tD&!xI8!$f/$2Q18O1S5AO2S5B!$f7+5AO!$f70!sH%CO2S5D!$f:/5E!$f:/5A!$f:35F!$f:/5C!u~00S5G!#;%\!#6j[!#;5'S5H!sVCg0288S5Ig028_S5JQ1aQ3Hg029BS5K!v`$O3S5L!#3I'!#Ge>!u{%!#<g$MQ5DO2!#<9SDi2G!$'R%!sO%G!y$%S5N!~N/9`S5O!y'+KQ!s3&!wG$!~NR!wMY5HQ5H!v+A5MQ5M!uyV!#5//;8S5P!{d/!$1=%!ut+!ud,2:g02<NS5Qg02=4!wQ,Rg02=US5S!$&o$5QQ5R!s+$Q!$Qa&Q2wQ2wi2H1cn0112H0003!$Q]$!{O$AQ2yQ5S!$L'95M!#78'!u+&>;S5!#E\&!#x&011Q1D!ti,UQ3E!#TE'!w{Lp-0!s%%!sx$a!#5J$?TQ1cg02@4g02@`S5V!s>%AIS5WO2S5Xg02Ahg02BT!{b$XQ!sI'C=S5YQ!s%,W!#g8'2O3g02C\!#5P$!yA%O3S5Z!#Un+2DH!tR$eQ1af2O2f1!s2&3O2O4S5[!$N#w!#Fa$=O2!#7}/g02DfS5\!s`7f5O6S5]!#9X-!t^ns!tV$!$qo$!$'l%!$>n'!t^:6O6O7S5^!t^xz!t^-3!t^I7!t^%_!t^,!#W%?0!#6o%54O3S5`Q1t!$EJ+O8O8!#<LBi2I4__x!{c%Ii2J4__x!sB%Ji2K4__p!#eX$Ki2L4__p!sP%Li2M4__p!sP%M!{q5!#3D&=f0O2f3!#GT+rf3O2f5O2S5!sK+y!s:$7O2S5bQ11Q5U!$+6$!z{$!$<I/!#=u-!s+$I!s+$J!s+$K!s+$L!s+$Mf0Q1!$O=%Q2EO2S5c!s7$!$}{%yO2S5dQ1C!$qq'!sP$1@f;p,2H2!$T=$!$HX_!#3k$!#8b'!#Rn'3J!#6+'g02EJ!#t,74I!#rn,5eQ1LO!#:{,!#jK&!s?&S5f!#9w%f!#9r%!#4n/5BQ5EQ5FQ!#>F>!#EG~!#EG45IQ!#=d,S5g!#J/+g!#D?MKf0!ug+!#J/$Kf!#<m&!#D80Q5ff9!#D1S!$Ba$!#>;$C!xP&!#;],FgS5h!#>>-h!#>>0!#>l0HBS5i!sT/i!#>l[!#E1'9O1S5jO2!#E-,j!#E-2jO2S5kO2S5l!$E|/!#E'/j!#E'2!#E$0k!#E$0!#@>]!#DhB5IQ!#D-&Q5K!uX$!$DJ'!#@xDl!#CsV!xS-!xM0IWS5m!ww/!$SY%5kO2!#?83!zR0!#4l$!$C2$!#U~+!$sb%!$:I/f!sI$f1O3S5n!t5&nQ2A!{$2E!#@'0!t;1!$oM$!#qg%i!t'%!%%h$!sP2!s}'012=S5og02K1S5p!sX0!tr&!#eH$e!sy20!#e?+qO3f1O3g02LMS5r!sU&5qf1!#c6&!uj0f!uY%s!uY&s!tZ&ei2N2H!$7R$N!t%%!wN&!#6G-!ue1J!vs8!|[%!t4%t!t4&t!vg6!w}42R!sr3!$=D&!w_+u!sv&uQ!%%k$!w_J1@!w_-!#i-$p!w_:B!w_/vg02M`!sU0!w\/!u0%!sv-!w\-w!w\%Q!wW%1@Q5w!wW:!~O$S5x!uQ&x!tR&e!wQP!$\D&!wV6m!wV-y!t3&y!v^6!$?P0!wV3X!s`%2X!w@F2Z!sq'LQ5v!#N5~!#4uH!#GD$!u-$!#4mI!#7]$!u`%!#qyO2_f2f!$$m$6!x/6!$?x,!x/2P!x/7P!w;&P!wu8!$@A4!sz2D!#_z'!#5R:bQ3Df2!sK&!y9%z!y9&z!#5R<!t52vO!#5L2b!|<'5oQ!#5+$b!#5+7v!sY2!|N-{!|N03vQ5{!|N:w!u-%|!u-&|!#5#&!wE/!$At5!u;2^!vC8z!|J-}!t/&}!#4z7!#Sz%!$D<%g02O=S5~!$$n&!%+K$!$?5+13Q1FO1O1S60!s,%1Q12Q4AO1S62!%+c163Q62O3Q!su+63Q61!s72!t%+!sw%O1S64!#qd'!sF&!$<],!$:J-S65!#qq&f0!}dgg02OWS66!#NfU!y-$61O2S67Q36!s7'2O2S68!#No&!t$W!su%67!sje!ta&4O2S69!su'!s^M5O2S6:!#47'!#4;?!xO,1!xq31!xq31Q!x_/1Q!xC/!#4oM!#7Sf!vzX8!wf$!xRa8!xRf!sj%!xGJ!sS%!x<T2!x<32!x<32!x<02!x<Z!%71,10!t[%>Q!#4D0Q2bQ2eQ!%9`36;!tr3;!tr3;!tr0;!tr-!#~$'!t9+!%6[%!sy1!s<+1!s<8!t',!s9+!t0,!#fQ~!#fQ$!#??@?Q1tQ5?!y=H!#p{%s!#?dG11Q5>Q5!%Kp%5>Q1r!xeS!wD&!ss'g02P;S6!#uf-!s3&!t&&!#?17!#A>$!s+%!#[O$Y!wA%!#>C&!#enVQ!#dX+Q!#d8~2HO!#d80Q!#cpF!#bZD!#aD-!#Eh<!#F&Y!#aj$\!#3S-!#anE!s+$I!s+$J!s+$K!s+$L!s+$!#aF<2H!#aF'5aQ5b!x_7Df3!#Dn'!#a4]5cQ5dQ2I!#`o1Xf9!#`oX!#CS6!#V&+QUS6=!{Q+!s>,S0S6>!{i-1DQ!sN&Q!s>,!#D5$!#[JV23O!#[B,23O2S6?!#[E/!s:%@O2S6A!#[E;23f!#[E>6@!#[Eh!#Me\1t!$A^+!$A`<!#\MU7!#\M/!#5zA!zd$6?!xP%5MQ6A!#5zW!#\_4!yF,TGS6B!#61-!$71%!%+|$!sP/U_S6C!sP+KQ!s3&!ws$!yc$OZ!t0%i2O2R!%[I$Oi2P2R!uI%Pi2Q2R!u[%Qo").
Qed.

  Lemma dFg_BQ : BQ dFg /\ nsym dFg = 0.
  Proof.
    apply BQ_fresh; cbn [ds_sym_next ds_dyn_ltree_fc ds_dyn_dtree_fc ds_bl_tree_fc dFg].
    - reflexivity.
    - intros c Hc. unfold L_CODES, LITERALS, LENGTH_CODES in *. rewrite arr_get_set. unfold arr_inb. rewrite arr_len_fill. unfold arr_u16_of. rewrite arr_len_init.
      unfold END_BLOCK. destruct (Z.eqb_spec 256 c) as [<-|Hne].
      + replace ((256 =? 256) && ((0 <=? 256) && (256 <? 573))) with true by reflexivity. reflexivity.
      + replace (256 =? c) with false by (symmetry; apply Z.eqb_neq; exact Hne). cbn [andb].
        rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_init.
        replace ((0 <=? c) && (c <? 0 + Z.max 0 286) && ((0 <=? c) && (c <? 573))) with true
          by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
        try replace (c =? 256) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - intros d Hd. unfold D_CODES in *. rewrite arr_get_fill. unfold arr_inb, arr_u16_of. rewrite arr_len_init.
      replace ((0 <=? d) && (d <? 0 + Z.max 0 30) && ((0 <=? d) && (d <? 61))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
    - intros b Hb. unfold BL_CODES in *. rewrite arr_get_fill. unfold arr_inb, arr_u16_of. rewrite arr_len_init.
      replace ((0 <=? b) && (b <? 0 + Z.max 0 19) && ((0 <=? b) && (b <? 39))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  Qed.

  Lemma u16_cells : forall g off st n i, 0 <= arr_get (arr_u16_of g off st n) i < 65536.
  Proof. intros. unfold arr_u16_of. rewrite arr_get_init. apply init_u16_range. Qed.

  Lemma fill_cells : forall (a : arr) ofs n i, (forall j, 0 <= arr_get a j < 65536) -> 0 <= arr_get (arr_fill a ofs n 0) i < 65536.
  Proof. intros a ofs n i Ha. rewrite arr_get_fill. destruct (_ && _); [lia | apply Ha]. Qed.

  Lemma dFg_DX : DX dFg.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeI5b ()) [] "#$wsp%1p%2p%3p%4p'2g0000p,3wb9p,2H1O2g001QS10g001lS11g002HS12g002fS13Q!s%:g003KS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g0040S1>Q12!sn$!sf&?!tb%O2S1@O2Q11Q1@!sI'!s%2<O1!s$,S1AO1S1BO2S1C!uC$4Mg005nS1Dp,4memlQ!uB$6KS1EQ1E!t@+FO1S1GO2S1Hg0070S1IQ!tU/Jg007XS1Kg0084S1LQ1?O2S1M!tk$L!sO'Q1KQ1LQ1@O2pB1000!s+%S1N!sN%!s\&Og008RS1Pg008nS1Q!t:+f1O3pB0000i202HapB0120S1RQ1OQ1P!sl'@O2S1S!t1+!sI$TQ!u&$Q!ua/!vA$!u\,UO1S1VO2S1WO2S1XQ!u6'Q1W!u3,>!sl$!sH$Y!u>3Z!tV'Q!sK%!t~,!tx'[!tx1!sh/!sF$\!tu'HO2S1]!tQ-H!tQ3!sH$^!tQ3_!tQ1H!tQ5`!tQ1^!tQ3ag009RS1bg00:0S1cg00:PS1dO1g00;<S1eQ!s3'\S1fQ1bf1O2S1gg00<:S1hQ1b!sE$<XS1ig00=<S1j!s;'=gS1kg00>FS1lQ1lg00>fS1mg00?FS1nQ!sQ&Q1kQ!sG$Q!sB%jS1o!sB:@NS1pQ!u#$A9S1qQ1b!xL$E!|D/rO1S1sO2S1tg00A\S1ug00BCS1v!sV$4O2S1wO4g00BfS1xO7Q!t?9Q!t:$Q1wQ1uQ!t;0!~7$yO1S1zO2S1{O4Q1xO7O7S1|g00CFS1}Q1lO1Q!u]9!t?B!t9+6O1S1~O2Q!u9$ChS20!t`'!sJ%GO2S21O3S22!tR&!t%A22!uB17O1S23O!sc'O7O8g00DK!si,mO2S24g00Dmf0f2g00E_g00F9S25g00FYS26O2g00G9S27Q!s;$GSf0f2O2Q26O3dg00H?!t?$Lf1O3O4S28i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{@$4!sr$0!{=$sf0O2Q11f0Q1zO2O2S29!sB'~Q1Df1!vB&:!#6>$2:Q!ue$!{p/4f0!#30%p,2H!sj$;i257__arith!tP$5i267__sat10!s7$6i27!s7&1!s7$7i28!s7&2!s7$8i29!s7&3!s7$9i2:!s7&4!s7$:i2;!s7&5!s7$;O2!u3'2Q1;O1S2<!}n$!s9$^!#4w&A!{N$2=O2!w?$H^Q1WQ1JQ1NQ1RQ1TQ1XQ1ZQ1[Q1\Q1]Q1_Q1`Q1a!vV$c!~1$Q!~9&Q1gQ!}}&Q1i!yO9|Q!{3_21Q1uQ!zv3VO2O3S2>!zsI>!}74FO1S2?O1S2@!z{0Q24Q28!yl%!y`%!yW%!yO,!y6,G!y6&VO2S2A!y6&AQ!sx$!y60Q2;!xs%!xh%!x]%!xR%!xG%!x<%!x16:O1S2BQ1Y!x1&YQ1BO2S2CO2g02W5Q10g02XTS2Dg00NcS2EO1Q27Q1bg02YeS2FQ!s9$1LO3S2G!t'%2D!s;%2Gg02[8S2H!s6$f!s@,10!sk+\JS2I!s<$g014mS2J!vb'!#6,$2KQ!t3&!wY%L!u5'L!s>,S2M!s<$!},+Lf0O2S2NQ1Kf0!sf-2g02]bS2OQ2Ef!s_$P!vg%i2<1j!vl$<S2Qg02_8S2R!t,+SO2S2TQ2GQ!uB&!#;'%2Uf0Q2LQ2T!uI$MQ2SQ!s:%!s1$10Q2QQ!sn&!s?&!s6-Gg02`P!v0+!u/$g02aiS2V!tI&!xb$!s3%!v5$5O1S2W!u@&c<Q2Eg02dNg02djS2XQ!s%%1bQ1bO2S2Y!s-&Z!s-&[g02eJS2\p,2lvO1g02fgS2]Q!sH$Q2]Q!sY$Q2]!sj%g02gG!sR,ha!s2&O4g02j;!s4/kU!s4+S2^g02m0!s7+Q27Q2[Q2^Q!tH+O3e!s<'!tL?n!y1'2oc!v1%4g031A!s2,2[!s2&Q2\g022K!s5%!t/$!#3zG!#3w0g01\IS2_!~J&!#4%&!#;l\LO2S2`Q1uQ2`!~g&S2a!#3WA`g0288S2!sl'2=O2S2c!#3O'!#3M:!|&,!tF%d!#C/%!#72$S2ef0!#30LQ2ee!zV/HBS2f!zV+KQ!s3&!t'&eg010YS2g!ul$@!u+$Ni2=1zpB012=!wSGp-!}{%!#8RT!wf]=O!#?Y$w!wc+hg02DfS2!t98f3O6S2jO7!#9k+!x8A!t'2k!#8RBi2>4__p!#?1$>!v0'!wL%=!#5,$lf!~x&1L!#4s$m!#8\-!s+$>f0Q1CQ1@fKO3!xaN1Seg00KaS2nQ12Q14O1!#Ms'2op,3EwsO6Q11g02;8!}R&11^S2p!y0&!}+XQ!}#g!w2$g0134S2q!xP,2KO2S2r!#=6,4!#7{$sO3S2t!w`+u!t+Bt!#={0!#No$9!#R/%2vO2S2w!}WMg00UZS2xQ2K!tb/yO2S2zQ11Q2yQ2vO2O2!}iP!#;b+xg01<DS2{!t,/|O2S2}!t,$|g034;S2~!}s$S30!ti-35QS31!#;D&3!z&$!s6&Q!sW&Q!sW16mS33!sW+4!sW$3!sW1!y,fg02OW!y/Wg0117S35!#7&,36!ydD35Q2s!sV+!xD>g02O=S38!#@c$!#6}%3S39!s7-!wK&3S3:O2S3;!xEP3;eQ!t,'g038HS3<!#>S%!t7$=!t7&!s<+!t<,>O2eg02EJp,2g0!zy'3!#QJ&3Q1rO1S3?!{/&3@!s,%A!t$$!xQ-1YlS3B!sk%!sD&S3C!#8X$3C!#Ua&2Q18O1S3DO2S3EO2O2S3F!xi1IQ1?Q3DO2!#VQ+!s4%K!s1$E!#VF0!#VC/3D!#VC2!#V@/!sb0!sC$!#K-o!#4A82k!#TLC2bg028_!#4A+1?O2S3Gg029B!vO$O3!#TP+3H!#9Q'3H!#JPF10Q!#Fh&!w9%!s8$mQ1Kf1!s8&!#P\0Q3Cf9O2!z>Mi2?!#On%!sO%?i2@!s7&!sZ%@i2A1H!s1$AQ3F!#>u-39gS3I!#>u,!s3&!th&eQ!#>p%LQ!#;-+Lg03;AS3J!#3X'KQ11Q!s6&Q1Df0!vb$!uQ%!#?DJ!#9kZ!#C4D!#PP+2`Q3G!x<-!#8V>2d!zv&1DQ!#bQ&3L!|B%M!~}QM!w8$!vD1!sq%e!#Ll&f1O6Q!#B|-!#8v%JQ1?f0!vhQp-0!s%%!sn$!#Hy%?TQ1dg02@4g02@`S3N!s>%AIS3OO2S3Pg02Ahg02BTQ1bQ3PQ!sI'C=S3QQ!s%,O!#gQ'2O3g02C\!{=%!x-%O3!#H{+2DHS3R!tR$fQ1bf2O2f1!s2&!#[}%!~4YhQ!#D-95O6!#D'-!#Efm!#?G$!#a:$!#R]%!#^s'!t[:6!t[|{!t[-3!t[I7!t[1!#C1F5JS3S!x{$GQ1w!|F,8O8!#GNDB4__x!zt%Bi2C4__x!sB%C!#Gb$i2D4__p!sH%Di2E4__p!sH%E!{$5!}H$lf3!#Xn+sf3O2f5!s7,z!s7$7!#HJ&!|J&!#`=0!s+/!#H[&B!s+$C!#Hg$!s+$D!s+$Ef0Q1!#H-%Q2!#pP$!#m&'zO2Q1C!#a/'!sJ$1@fKp,2H2!#rd$9!#3%M!u$-Q1@!~x&!#IG1IW!#IG&5m!#ID'!#??$!#W&&2KO3S3T!#IZ~!}H;!#HnD2bQ2r!#C6'UO7Q!s'$!#HY>0Q2zQ1KQ2y!#JF$3VO2Q3V!#HDP!#?w$Q3T!sy'}!sy$|Q2{O2S3WO2Q3W!y:'e!sN,34Q1K!#GN+{!#5;$K!#H9+{!yq,eg00iAS3X!wW3WO3S3YO1S3Z!w\h36!vO<39!v4OS3[!v7'ZQ39!ut+ZQ3=!s3'!#:--3Y!vZ'0Q3:!zo$!#FD$!#Wr$3\!#_Z%3]Q11Q2{Q2|O2S3^!}T&2|!#<6&!#L]'3_O2S3`!sw$\!}{'?g03<XS3aQ2xQ1LQ!#FR&1!#zU1E!#G?%b!#:&'!#H;$O2O1S3cO2S3dQ11Q3cQ1DQ2xf2g03=eS3eO2!tR,!s$'!u2%!#30-012=!uj$!#<]J!#@M[u!|x<!#8~83!#7k+!#8892O6O8!#9e;!}\@rQ1uQ!#S|'!t7,jO8!#Af>!#X\%B012D!v,'!}r%0Q3:f!#ef%!xv$KQ2yO2f!w91!#6w'f!#Qm&2yQ3_!#8&$!y3%!x=1Q1@Q!x97S3fO2Q3\!#GeN!{m'!{G/]Q!zx%3`Q3f!y65!#7C/!s_%3!tz%>!|$-g029`S3g!#GM'h!u~-{!#3N&!#:_'!#3^&1Dg02>;S3i!#P<0!#JY%3h!|:+Q!|5%!t0&g02F!t:'O1S3j!#;P$3j!vQ&!#[J%Q!{iI!#9Q2!#P`$k!#9Q~36!#9kRaQ2aO7!sv?!#J8D3G!#J,'!#J1B3!#r[$0Q2dQ2d!wU&9Q1O!z;'l!#:6VkQ3l!#6}'kQ!#q3&Q!xn+!w@$m!tI&!#N?&??S3n!yW+1Q!s3&!x{'!yD'!x3&I!sq,Q!#Ni-?!xm1eQ1Kp,4wrap!#7}%o!#5XN!#Tf4!#Is$!xn&f!s651gO4!#I|E!#G2?!#G+$FO2S3pQ2b!#\3+!#HHv!yJ&p!#H;'!#h:-!#7694O6!#GWD!#6A6b!#V5$!wP%q!x=$mf2O2f4!#:E&1!#g~1!#6D'!xf&5!$-l$V7S3r!xG+?O2g00WOg00Xfn010!s#$20000g00a4S3sO3S3t!#Fn$!sZ+!s2&f7p,2H5O5!{PUoQ3t!z#,g026d!zV+2!#^}&0b!#F\$Q!tT%u!|%+tQ!#@A+t!#@A-uQ3m!#4c'!#WU,!{b12JQ2Kf0O2O3!#W;n!#c'D!#MY$2rQ2`!#MY'!#3l;!#bp'!t}$!xi&vO3S3w!#VrPwe!uv23vO3!#Vm7!#Zy&2N!$/0$2xg01?Q!#3$+S3xO!#W#+!s\&Y!s\'!#Xu&2x!#[=W!#s[~!#s[92BO!#s[0!}|1!#\V`!#ax$w!#\V0!~[J!#sT-2Bf0O2!#sQ$!w+1!#7]+!~^5f0Q2CQ1YfI!#s^P!t00!xK$!t1&eQ!#sq+Q1W!~d$ElbsO6!s[0!y8%!yu>!#d6-f!#:<$!$'c&!u0$<!yH'!sO'3qO2S3y!yY^!#9b$!s+51gf!}~+O4!s2G!zIw!#yq%!#:[$7O2S3z!#:U'!s^?3z!#;&/!#Hs1!y}N3yf!yW:OQ2Ef8O2f8f7!y]O!#lh,<!t0%!xR2S3{eQ3{!y=0f2!$0@&e!s/,3[Q39eS3|!#pb'@Z!#@P+eQ!s?-B1!s?/!z2/3XQ3kO1S3}!#An'!#GT,!#Ag&O2S3~O2S4!#HR$~Q1DQ2JQ2v!}1$!#qh%!|}1!#P&$}!#|8~!#|8D!#3p%2`Q2`O3S41!yTH4!$;U,!#:6%w!sg$!#:;-!$-?F!#TL$1LO2S42!#EX$42!vZ+!s?&3!s-$O2O2S44!#GAV}Q44!#=}'!x5$!wm/43!wf7!yt0g03CKS45!ur$5!#Gf,0LAS46!yY%DaS47Q2E!#6o%3S48!#[0$48!$/d%f1!yp&!#B/%3F5Q3rg01\gS49f0O2g03FS!#@N$Qn!s-$1P]S4:!#w}8EQ1U!#wx%4;!s/'<Q2W!sP$!sJ+!s%+6!#X4+!sR%=O4S4>!#xH$R4S4?Q1LO5S4@Q49O3O2S4Ag01^=!#ON'1S4BQ!ug$Q4@f0O3!#C~0Q!#7G/!$3W&4!#f%$=Q4AQ25!us$!xn+5Q1bf0Q!s|/2!s|3S4!#y0%4D!vg'0g03Ga!te,!sx,4B!sR&B!#zL%!$GP$O2!|vI!#y&~!#y&6Q!$7V,S4E!#7+'4E!#xcF4C!#ID$!#xT$!v:%!#73-!vx$f7!#WmNi2F1W!s1$Fg03I4S4FQ!y9$Q4?f1!zu%JWS4G!zQ%!z,%4=f0O5!#7Y$O5i2G1bn0112G0102010!u5%G!xR%g00S=!xZ%Q49Q4BO4f0O3g03L9!s=+!u0$O5!#>^$!xH&!y7%7Q2Eg03MKS4HO2f0O3S4I!xb&I!$9]&Q4FQ!|D5!$%F-!{x%y!{:%J!{y,K!s/'L!|V02!$%q&4MO4!|?%SHf!{W$!v%+!sX$4M!v%/!u4;NaS4N!u4'O!u4&O!u4A!~$/!s5$!$'U&!th'P!s/'Q!u1&4JO1S4R!u#'T\!u#2!sN$4R!u#GP7S4S!u#'T!u#&T!u#'i2H1t!x`$H0003010101i2I1i!s~$I!s+$HQ!#6?$!t07f1!t&'U!t&&U!{5,!sg$112HS4VeQ!s&$!#702!yp'3QMS4W!#7'/X!sw&X!#7'+!uw'!vz&EQ!#6<&!{2,!tt4WQ2EQ!z0,Y!s|&Y!wz,!s{4K!s{-M!s{>!xw+Z!s{&Z!s{>P!s{-R!s{>!ws+[!s{&[!s{'!wn3!wiFW!wi0\!sx&\!wi8]eQ4]eQ1b!#;2$g01[;!u;&D!{49!$3T$!{0/^Q!$OG%4O1!$$E$S4_!#]X$4`Q!#9[1<O!#P8'g02K1!{C&!sV%!y/'1Hl!u@$!#4#$`!uj%S4aO3!#4&$2LM!sF&4af0O4!#4#3g01WH!t%&^!#L9'4=!#4k$S4b!v3&b!t_&S4ce!t4%!s~$c!vC%e!v|5g01j!#El$!so%d!so&d!uP+!s_/!ul+3!t3%!y943!#5C3EQ!#oE-!w',f!#;d$f1O5i2J2H!}b%J!u'-e!xw4!#4C%!sb'O4!|r%g!u&&g!#9z4!u0%!sq4g01gn!#B>&3S4h!sh&h!sh83}g03RaQ2E!#D`&!#r]'4iQ4ig00J?!v@1g018a!#C\'!#Wk%!#9v&MO!tI+!y<$!t<%i2K1h!tA$KeO4i2L2_H!v+$L!tO%T;S4j!|k$iQ4i!s\'eQ3}Q!s>%!#J5,!to-kQ4k!sS-9!#\n,9!#\n,!#KP%2S0!#KP+!s;+QU!s;,!sW'!#\f~!#\f&1uQ21!#\[B!xE%1GO2S4!#i1OQ4le!$#{$TG!uV&GO2eONi2M2Hm!sK$Mi2N2Qn!wN$Ni2O2Q!#Q6$Oi2P2Q!#AB$Pf1f0O2n20!#Df&12!s/&!sF$Ai2Q2Q!#3&$Q!sRER2Q!#5k$R!sRC!sF=i2S1a!u7$Si2T2R!#R^$Ti2U2R!vV%Ui2V2R!vh%Vo").
Qed.

  Lemma dFg_DD : DD dFg.
  Proof. split; [exact dFg_dwf | exact dFg_DX]. Qed.
End InitState.

Definition ohd (chs : DCH) : option (blk * (Z -> Z)) := match chs with [] => None | c :: _ => c end.
Definition otl (chs : DCH) : DCH := match chs with [] => [] | _ :: t => t end.

Lemma dhooks_zalloc : forall a b chs, zalloc dhooks a b chs = MRet (ohd chs, otl chs).
Proof. intros a b [|c t]; reflexivity. Qed.

Definition dend_rc (s : deflate_state) : Z := if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK.
Lemma dhooks_end : forall s chs, deflateEnd_core dhooks s chs = MRet (dend_rc s, chs).
Proof.
  intros s chs. unfold deflateEnd_core, try_free.
  destruct (ds_pending_buf_blk s), (ds_head_blk s), (ds_prev_blk s), (ds_window_blk s); reflexivity.
Qed.

Lemma dpure_sbind' : forall A B (m : SM DCH A) (f : A -> SM DCH B) chs a chs',
  m chs = MRet (a, chs') -> dpure (sbind m f) chs = dpure (f a) chs'.
Proof. intros A B m f chs a chs' H. unfold dpure, sbind. rewrite H. reflexivity. Qed.

Ltac dpeel' name :=
  lazymatch goal with
  | |- dpure (let x := ?v in @?b x) ?c = ?r => set (name := v); change (dpure (b name) c = r); cbv beta
  end.

Definition S5og (b0 : blk) (g0 : Z -> Z) (cs : cstrm) (wrap wb9 meml : Z) (rw rp rh rb : option (blk * (Z -> Z))) : deflate_state :=
  s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 cs wrap wb9 meml) rw) rp) rh) meml) rb.

Lemma S5og_proj : forall b0 g0 cs wrap wb9 meml rw rp rh rb,
  let s := S5og b0 g0 cs wrap wb9 meml rw rp rh rb in
  ds_window_blk s = option_map fst rw /\ ds_prev_blk s = option_map fst rp /\ ds_head_blk s = option_map fst rh
  /\ ds_pending_buf_blk s = option_map fst rb.
Proof.
  intros. subst s. unfold S5og.
  split; [apply s5_window_blk|]. split; [apply s5_prev_blk|]. split; [apply s5_head_blk | apply s5_pending_buf_blk].
Qed.

Lemma some_pair_fst : forall {A B} (a : A * B) (x : A) (y : B), Some a = Some (x, y) -> fst a = x.
Proof. intros A B a x y H. injection H as H'. subst a. reflexivity. Qed.
Lemma some_pair_inj1 : forall {A B} (x1 x2 : A) (y1 y2 : B), Some (x1, y1) = Some (x2, y2) -> x1 = x2.
Proof. intros A B x1 x2 y1 y2 H. injection H as H1 H2. exact H1. Qed.

Section Run.
  Variable zc : ZCall.
Variable level : Z.
Variable method : Z.
Variable wb : Z.
Variable meml : Z.
Variable strategy : Z.
  Hypothesis HML5 : 5 <= meml.

  Definition dinit_body (s5 : deflate_state) : option deflate_state * ZRet :=
    if all_some s5
    then (Some (fst (deflateReset (s_fin s5 (di_level level) strategy method))),
          zret_of_cs (ds_strm (fst (deflateReset (s_fin s5 (di_level level) strategy method))))
                     (snd (deflateReset (s_fin s5 (di_level level) strategy method))))
    else (None, zret_of_cs (ds_strm (s_fail s5)) Z_MEM_ERROR).

  Lemma dinit_run_bad : forall chs, di_bad level method wb meml strategy = true ->
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (None, zret_of_cs (cs_init zc) Z_STREAM_ERROR).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad.
    cbv delta [deflateInit2_m]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota.
    lazymatch goal with |- dpure (if _ then _ else if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    apply Bool.orb_true_iff in Hbad. destruct ((wb <? 0) && (wb <? -15)) eqn:Hb0.
    - cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
    - destruct Hbad as [Hbad|Hbad]; [discriminate Hbad|]. rewrite Hbad. cbv beta iota delta [dpure sret fst]. subst csX. reflexivity.
  Qed.

  Lemma dinit_run : forall chs, di_bad level method wb meml strategy = false ->
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs =
    Some (match ohd chs with
          | None => (None, zret_of_cs (cs_init zc) Z_MEM_ERROR)
          | Some (b0, g0) =>
            dinit_body (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml
                          (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs))))))
          end).
  Proof.
    intros chs Hbad. unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hchk].
    cbv delta [deflateInit2_m]. cbv beta.
    dpeel' csX. dpeel' lvX. rewrite di_triple. cbv beta iota. rewrite Hb0.
    lazymatch goal with |- dpure (if ?c then _ else _) _ = _ => replace c with (di_chk level method wb meml strategy) by reflexivity end.
    rewrite Hchk. dpeel' wb9X.

    erewrite dpure_sbind' by apply dhooks_zalloc.
    destruct (ohd chs) as [[b0 g0]|].
    2: { cbv beta iota delta [dpure sret fst]. subst csX. reflexivity. }
    cbv beta iota.

    dpeel' s0'. dpeel' s1'. dpeel' s2'. dpeel' s3'. dpeel' s4'. dpeel' s5'. dpeel' s6'. dpeel' s7'. dpeel' s8'. dpeel' s9'. dpeel' s10'.
    replace s10' with (s_setup g0 b0 csX (di_wrap wb) wb9X meml) by reflexivity. clear s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s11'.
    replace s11' with (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) by reflexivity. clear s11'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s12'.
    replace s12' with (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) by reflexivity. clear s12'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s13'. dpeel' s14'. dpeel' s15'.
    replace s15' with (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) (ohd (otl (otl (otl chs))))) meml) by reflexivity.
    clear s15' s14' s13'.

    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s16'. dpeel' s17'.
    replace s17' with (S5og b0 g0 csX (di_wrap wb) wb9X meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) by reflexivity.
    clear s17' s16'.
    subst csX lvX wb9X. change (cset_msg (cstrm_of_call zc) MSG_NULL) with (cs_init zc).
    change (if level =? Z_DEFAULT_COMPRESSION then 6 else level) with (di_level level).
    change (if di_wb wb =? 8 then 9 else di_wb wb) with (di_wb9 wb).

    remember (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as S5 eqn:ES5.
    pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ.
    cbv zeta in PJ. rewrite <- ES5 in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
    unfold dinit_body, all_some. rewrite Ew, Ep, Eh, Eb.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map].
    1: { change (set_method (set_strategy (set_level (set_sym_end S5 ((ds_lit_bufsize S5 - 1) * 3)) (di_level level)) strategy) (wrap8 method))
           with (s_fin S5 (di_level level) strategy method).
         destruct (deflateReset (s_fin S5 (di_level level) strategy method)) as [s' rc'].
         cbv beta iota delta [dpure sret fst snd]. reflexivity. }
    all: change (set_strm (set_status S5 FINISH_STATE) (cset_msg (ds_strm (set_status S5 FINISH_STATE)) (MSG_ERR Z_MEM_ERROR))) with (s_fail S5);
         erewrite dpure_sbind' by apply dhooks_end; cbv beta iota delta [dpure sret fst]; reflexivity.
  Qed.

  Lemma dinit_some : forall chs s zr,
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s, zr) ->
    di_bad level method wb meml strategy = false
    /\ exists b0 g0 bw gw bp gp bh gh bb gb,
         s = fst (deflateReset (s_fin (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml) (di_level level) strategy method)).
  Proof.
    intros chs s zr H.
    destruct (di_bad level method wb meml strategy) eqn:Hbad.
    { rewrite (dinit_run_bad chs Hbad) in H. exfalso. apply some_pair_fst in H. cbn [fst] in H. discriminate H. }
    split; [reflexivity|].
    rewrite (dinit_run chs Hbad) in H.
    destruct (ohd chs) as [[b0 g0]|]; [| exfalso; apply some_pair_fst in H; cbn [fst] in H; discriminate H].
    cbv beta iota in H.
    remember (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as S5 eqn:ES5.
    pose proof (S5og_proj b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) as PJ.
    cbv zeta in PJ. rewrite <- ES5 in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
    unfold dinit_body, all_some in H. rewrite Ew, Ep, Eh, Eb in H.
    destruct (ohd (otl chs)) as [[bw gw]|]; [destruct (ohd (otl (otl chs))) as [[bp gp]|]; [destruct (ohd (otl (otl (otl chs)))) as [[bh gh]|];
      [destruct (ohd (otl (otl (otl (otl chs))))) as [[bb gb]|]|]|]|]; cbv beta iota delta [option_map] in H.
    1: { apply some_pair_inj1 in H. injection H as H1.
         exists b0, g0, bw, gw, bp, gp, bh, gh, bb, gb.
         change (S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml)
           with (S5og b0 g0 (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (Some (bw, gw)) (Some (bp, gp)) (Some (bh, gh)) (Some (bb, gb))).
         rewrite <- ES5. symmetry. exact H1. }
    all: exfalso; apply some_pair_inj1 in H; discriminate H.
  Qed.

  Theorem dinit_DD : forall chs s zr,
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s, zr) -> DD s.
  Proof.
    intros chs s zr H. destruct (dinit_some chs s zr H) as [Hbad (b0 & g0 & bw & gw & bp & gp & bh & gh & bb & gb & Es)].

    unfold di_bad in Hbad. apply Bool.orb_false_iff in Hbad as [Hb0 Hc].
    unfold di_chk, MAX_MEM_LEVEL, Z_DEFLATED, Z_FIXED in Hc.
    apply Bool.orb_false_iff in Hc as [Hc C10].
    apply Bool.orb_false_iff in Hc as [Hc C9]. apply Z.ltb_ge in C9.
    apply Bool.orb_false_iff in Hc as [Hc C8]. apply Z.ltb_ge in C8.
    apply Bool.orb_false_iff in Hc as [Hc C7]. apply Z.ltb_ge in C7.
    apply Bool.orb_false_iff in Hc as [Hc C6]. apply Z.ltb_ge in C6.
    apply Bool.orb_false_iff in Hc as [Hc C5]. apply Z.ltb_ge in C5.
    apply Bool.orb_false_iff in Hc as [Hc C4]. apply Z.ltb_ge in C4.
    apply Bool.orb_false_iff in Hc as [Hc C3]. apply Bool.negb_false_iff in C3. apply Z.eqb_eq in C3.
    apply Bool.orb_false_iff in Hc as [C1 C2]. apply Z.ltb_ge in C1. apply Z.ltb_ge in C2.
    pose proof (di_wrap_range wb) as Hwr.
    assert (H9 : 9 <= di_wb9 wb <= 15).
    { unfold di_wb9. destruct (Z.eqb_spec (di_wb wb) 8) as [E8|N8]; lia. }
    rewrite (reset_S5g b0 bw bp bh bb g0 gw gp gh gb (cs_init zc) (di_wrap wb) (di_wb9 wb) meml (di_level level) strategy method (proj1 Hwr)) in Es.
    cbn [fst] in Es. subst s.
    apply dFg_DD; try assumption; lia.
  Qed.
End Run.
