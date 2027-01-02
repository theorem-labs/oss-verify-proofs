(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflateInitLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFBT.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeI5b () := KReplay.lz_vm "#$\uC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1ZARefDeflateInitLib?pow2_range_9_15I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z02!sD=8positive!sKI3!tR<3pow!vS~!vS=8_16!td=add!uNG1!sh<>pow_pos_nonneg!wJ>t!wJ@1!xG84True!xH>:pow!tH&I!t+?0K!t+19Datatypes4list01I4!t0&9micromega:ZM!s1';!tE%!wy$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!sF<6option02!t3E3!wj<8B!ul&C!z[@CZ!sT$Checker_soundK!|[72eq!|u4!uI-bool!|7?!sF$!}]92eq!z&8!tt-=!tt0C!{k<4find!#6#~!#6#;7_15C;!tGx>!tG&SafeI5b9InitState9dFg_head!#59<6shiftlC9!thq1Z6ZIface7arr_get!t/u<!w2&!u`$7ds!u_$!w$~!w$83dFgK!yey=!ye,Rel3dwf01C!|,76eq_ind!x1|8arr_fil!y;~arr_s!y;w7!v`&7blk_ush!#@9<sub!sC=eqbC!#4h;neg!sD=3orb!{b~tate:GZIP_STATE!t8~!t8$INIT!t8~!t8,;EXTRA!uK~!uK-NAME!t8~!t8,=COMMEN!v`~!v`-:HCRC!t8~!t8-BUSY!t8~!t8,<FINISH!t:%!#?1A2!tZ~!#<J$s_status!#4d|Ad!t?-CheckI!#DAB0!t\u5ZProg3blk!#EgC!#CF85False!#D'3!#NB-!#:x89!s_$_ind!sE83no!#?>~!}i$ds_window_blk!#5K~ate;ds_prev!t9~!t9/head!t9~!t9'Bds_pending_buf!t@~!t@'9ds_w_bits!yM88!#Af$_r!#O0H1!t|~!t|,size!#O4D4!tZ~!tZ,mask!#AB<mul!twE5!tw~tate>!}N,size!#9n~ate<ds_hash!yj%!t:~!t:/!uN~!uN4!x`$!xC59SatDivModCZ_div!#^J%!#_s&!zJ~ate9MIN_MATCH!zJ=div!#8O~!#8O%!wU%hift!{<~!{<'lit_buf!xl~!xl'C!#7?1!tA~!tA':ds_sym_e!#Qe}7arr_len!t/u!#Bu&9blk_bytes!#75~!#75&indow!t7~t!#Y5%prev!w[|8arr_init!t0}init_u16!t0|<!yo&!u>~ace;!t4'!#X^w!uA3!#Zux!#5'3!#3m,!#3h~ate:arr_u16_o!t8~!t8$7L_CODES!t5~!t5$D!t5~!t5,8B!uE~!uE-!wf$s32!wf~!wf&9!xx$8!t7x!#9a&swrap32!#5'~it_u!t0~7!t0%8!#yL?!#Lq~!wq$END_BLOCK!u^|6wrap!#8kv!u?0?ds_dyn_ltree_fc!t=~!t=5dl!t=~!t=/d!uT~!uT6d!uT~!uT-=ds_bl_!uR~!uR-!t;/!uP~!uP%;!t;%coun!#w-~!#w-,p!#:L~ate8ds_depth!t6u9TreeModel9!wd$len!#I]~!#I]&gzhea!#M'|5wrap8!t,|:Z_DEFLATED!vJ~!vJ'method!yy~!yy'leve!#{<}Z_FIX!vP~!vP%;ds_strategy!$;&?3!~z~!~z'wrap!#eMH5!#bCD7!uE>N!#r_~!vv/start!{[~!{['insert!#r^;:comparison!$?w=7!sL%eK!smG!x~~!x~$<ds_lookahead!$A8A!$:H6!$A8:3!ywD5Psatz!$</=3nat!$=@7!tB;2!tBK6!tBA!u^O1!#I&?!u|7!$@h23!$:hy!$5E1>!#L4&!$:i$!ym~t!#Vn%match_!}Q~!}Q+8!}Q%_h!t6~!#D_&high_water!w~~!w~-=!#P&%!w}{!#\{-get!#_>$!zP~!zP416!uQ%!$Dd8or!$L_G6!xh~!xh'last_flush!|K~!|K'!#`;&ou!|K~!|K$:!t<,!#=C~!#=C%bi_valid!#=C~!#=C%bi_buf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wrap8_range' : forall z, 0 <= wrap8 z < 256.
Proof. intros z. pose proof (wrap8_range z). change (2 ^ 8) with 256 in H. lia. Qed.
Lemma init_u8_range : forall g b i, 0 <= init_u8 g b i < 256.
Proof. intros. unfold init_u8. apply wrap8_range'. Qed.
Lemma init_u16_range : forall g b i, 0 <= init_u16 g b i < 65536.
Proof. intros. unfold init_u16. pose proof (wrap8_range' (g (b + 2 * i))). pose proof (wrap8_range' (g (b + 2 * i + 1))). lia. Qed.
Lemma init_u32_range : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof. intros. unfold init_u32. pose proof (init_u16_range g b (2 * i)). pose proof (init_u16_range g b (2 * i + 1)). lia. Qed.

(* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Definition S5g : deflate_state :=
    s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 cs wrap wb9 meml) (Some (bw, gw))) (Some (bp, gp))) (Some (bh, gh))) meml) (Some (bb, gb)).

  (* [comment removed for export] *)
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
    ltac2:(KReplay.run1z (kr_t_RefDeflSafeI5b ()) [] "#%nfp%1p%2p%3p%4p%5p%6p'2g0000p,3wb9p,2H1O2g001iS10g002DS11g002`S12g003>S13Q!s%:g003cS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004HS1>Q12!sn$!sf&?!tb%O2S1@O2Q11Q1@!sI'!s%2<O1!s$,S1AO1S1BO2S1C!uC$4eg006^S1Dp,4memlQ!uB$7;S1EQ1E!t@+FO1S1GO2S1Hg007`S1IQ!tU/Jg008HS1Kg008dS1LQ1?O2S1M!tk$L!sO'Q1KQ1LQ1@O2pB1000!s+%S1N!sN%!s\&Og009BS1Pg009^S1Q!t:+f1O3pB0000i202HapB0120S1RQ1OQ1P!sl'!t-/!sF$SQ!u#$Q!u^/!v>$!uY,TO1S1UO2S1VO2S1WQ!u3'Q1V!u0,>!sl$!sH$X!u;3Y!tS'Q!sK%!t{,!tu'Z!tu1X!tu3[!tu'HO2S1\!tQ-H!tQ3!sH$]!tQ3^!tQ1H!tQ5_!tQ1]!tQ3`g00:BS1ag00:`S1bg00;@S1cO1g00;lS1dQ!s3&<LS1eQ1af1O2S1fg00<jS1gQ1a!sE$=HS1hg00=lS1i!s;'>WS1jg00?6S1kQ1kg00?VS1lg00@6S1mQ!sQ&Q1jQ!sG$Q!sB%ZS1n!sB:A>S1oQ!u#$AiS1pQ1a!xL$E!|A/qO1S1rO2S1sg00BLS1tg00C3S1u!sV$4O2S1vO4g00CVS1wO7Q!t?9Q!t:$Q1vQ1tQ!t;0!~4$xO1S1yO2S1zO4Q1wO7S1{O7S1|g00D6S1}Q1kO1Q!u`9!tBB!t<+6O1S1~O2Q!u<$DXS20!tc'!sJ%GO2S21O3S22!tU&!t%A22!uE17O1S23O2S24!u='25O7O8g00E;!so,lO2S26g00E]f0f2g00FOS27g00FiS28g00GIS29O2g00GiS2:Q!s;$HCf0f2O2Q29O3dg00H!uW%Lf1O3O4S2;i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{L$4!sr$0!{I$rf0O2Q11f0Q!w]$2<O2S2=!sE'~Q1Df1!vN&>!#6J$2>Q!uq%?!|&04f0!#3B%p,2H2O2S2@i257__arith!tV$5i267__sat10!s7$6i27!s7&1!s7$7i28!s7&2!s7$8i29!s7&3!s7$9i2:!s7&4!s7$:i2;!s7&5!s7$;O2!u6'2Q1;O1S2A!~$$!s9$]!#51&A!{`$2BO2!wE$INQ1VQ1JQ1NQ1RQ1SQ1WQ1YQ1ZQ1[Q1\Q1^Q1_Q1`!v\$b!~C$Q!~K&Q1fQ!~7&Q1h!y^9|Q!{B_21Q1tQ!{,3UO2O3S2C!{&IC!}I4FO1S2DO1S2EO2S2F!sn&O7O8Q26Q2;!yu%!yi%!y`%!yX,!y<,G!y<&UO2S2G!y<&GQ2EO2!y91Q2@!xv%!xk%!x`%!xU%!xJ%!x?%!x46:O1S2HQ1X!x4&XQ1BO2S2I!x&$KG!{9-Lf0O2S2JQ1Kf0g00MAS2K!sk$4O1!#8g$2LO!|l$:!#5m$MaS2M!s1%OBS2Ng00PiS2OO1f1O3S2PQ1LO3!u?%i2<1h!uD$<g00R]Q2Og00THS2Q!v3$L!tX$!t[$!tQ&f1O!{t$R!t>%Q!t9'TdS2S!s1%VFS2T!s1%WgS2Up,2ghf!zV%YIS2Vf2!u7'O2S2WQ1LO4Q1LQ!s1%5!tu%X!tu-!tp%i2=1z!wx$=f0Q1]p,3EhsO6S2Y!tr1!|,$O2S2Z!ts/Q!tn$Q!ti$Q!td&!sP$S2[Q2V!|Z'!td&\!td$S2]!tg$!s4$5S2^!tj%_!tj4S2`g00YfS2ap,4wrap!#@l$2bQ28!s%$!#5c%ZCS2cg00ZaS2dQ!s%6aQ28Q1a!x[$[>S2eg00\hS2fn010!s#$20000S2gQ2fO2!sW$gQ2e!xr%aQ2gg00^RS2h!s80`=S2i!s80agS2j!s80cTS2k!s80e>S2l!s80fhS2mO2O2O1g00hTS2nO3f0Q27!u\$nO2S2oQ2oi2>1bn0112>01!u%%!{o$>!v$%Q2cQ!uv:g00i4S2pQ2OO1!uZ,!s6'!u_,!s8'h!s84i!s84j!s84k!s84l!s84!u_&Q2nO3e!x1+j]!sE&nO3S2qei2?3Hh!uU%?Q2qeQ2YQ2`Q2:g00lIS2rg00lkS2s!vR$nGS2tQ2sp,2bwO2S2uQ1}Q2sO!yq$vQ2QQ2r!s6$Q2u!s1,rQ2sp-0f0Q1Pg00niS2wi2@1on10112@0002!y7&i2A1e!|7$AS2xg00oFS2y!t4'f0O6Q2wg00obQ2w!#3f$zi2B2H!u:%Bi2C1H!sf$Cg010AS2{Q2vO1e!uY'{!v&$!th%g010Z!v/%!u=+O1!uz,!u8,!uk'pO2S2|!uk/}!uk0|Q2xQ!t~4Q2z!tl%!tg%!tS$}!tb=2G!tbPhO2S2~!tb-30!tb0~!tbK30!tb=42!tbPbO2S3!sT-S32!tb/31!tbL2!tb=5]!tb<!#>||!#G5VzQ1tQ1v!#>[G!#H~$!#>@,S33!#@?'33!#>NF!#<m%y!#E$+!#>?$!s?,1!s?%1!#>X5f!#VF0!t&$!#>dG!wk&!t2'g017OS34!wi$!#>j$!s3&!tC&eg0198S35!u%$@Q1a!#;8$f0Q1@O!uE%=!x=m!w:Ag019VS36!wl-!w,@S37!u#-f0O3!v\%S38!u6%1S39!vZT!#AT+!#WW'3:p,3EwsO6!#A[&1:=S3;!{`&>Q1?!vv'O2O3eQ!vn4Q2Vf0!#>],3<Q3<O3S3=!w%%S3>!w+~!w+,g01;fS3?Q!#G_/!te,@O3S3AQ36Q3A!wJJBQ1aQ3=!wA'CQ!w:V!w#6<I!zf&VQ!w/+!tv'!w%8g01>2S3DQ1?f0O2S3EQ3EO3S3F!{+~!{+3g01>OS3!#HO$!v{%?O2S3HQ1vO3S3I!vy$I!vyH!vv$F!#JI%!vsi?!#97%!vD$!vv'O2S3JO3!#7\~!#7\$!#OZ`!zj,3Q1TO1O1S3KO2Q1tQ!#W]+!#Vu$!#NlM3KQ2>O2Q!#Tm2!#NZO!w7&!sx'g01@`S3L!#6t-!s3%Q23O2O2!z|+]Q!#6o-]!#6o&S3M!wSN37Q!#5G$]O1S3N!u,MS3O!u0&2L!#Lz&!yA+BLS3P!#57/L!#574]Q!#4fO3BQ3CQ!tqO!tn=D8!~~,P!~~6!td4g01EdQ2VQ1DQ1Hg01FUS3QO!#PY-3RQ!s8%1Q1LQ3R!s1,!s<+g01H>S3SQ!sR&S3T!#e+0!wmD3TO1!uwMi2D!#Zl%!sO%D!v0'!u}&H[!~0&S!uQ&!z$'!uQ1!s5$!v5,!x,&X!z=0!xT$2VQ1H!v1/UO2!#>F'!#>@~!#Z1$36Q!#:;$22Q3@O3!#6#K!#<T$1Df0Q1UO2!v'%f0Q1G!u}/!#>`&!#`''!wQO!t2'VQ3UO3Q!#X0$1V!tL-X!vc%f0!vR-27!sA%O2Q3Uf0O!t3%C!#?M,!#m7$3Vp,4Elbs!sH&!xQ,JHS3W!}@/2V!xT+!uP,!xL?Q3D!#?d%5O1S3XO2S3YQ3YO3S3Z!xJ~!xJ-!#;Y%!#?Y&!tR%[O3S3\!xc$\!#;YLZ!x2'Q1XO1S3]!x1N!w+=L6!#;a'!w4'!ts%^!vwAQ3<!vx$!#ry'3_O2S3`Q3`O3S3a!v}~!v}43A!v}'_O2O3S3b!vz$b!vzMa!#?U&!vsiMi!vs+2V!vv+!#4D,_!#CS<OSS3c!s1%Q4S3dp,2gwQ3!#M[$3E!#Kc1!#^f-1aQ!s`$Q!s[+DQ1?Q1@O2S3eO2S3fO2Q3eO3S3g!#\i$1aQ!s@%hQ3h!#\d%0!#\d/3geQ3g!#Rd&!#B:2Q!ty'RXS3i!#>7&!#B5$!#J'4!tl%!#ay$pf0O2O2!#L+$!uGC!sY&!uA&jO2Q1@O3S3k!u<+!s@%lQ3l!u<9keQ3k!u<DTAS3m!u<+!#DU%3!#@E5!tf'!#dH4f0O2!|&$!#er%!s1%5!u`6!s{%!so&]O2S3nQ3M!s=1[O2S3o!s=,1]!s2$O!u$+UhS3p!tk+g01WJS3q!#ez%Lf0O3i2E1i!tG$ES3rO3O2g01XlS3s!sw'rO3!v$,oQ1]!ui$ng01ZRS3t!tW%!#fJ%4O6!tj'^!sp$\7S3u!u9%!#fp,!{x,!#@P1!sc'N!w++P!w++!#3s;!{;-bQ3Y!{p%Y!vm,!{j=b!{j$X!#5%%vO2S3wO2Q3vO3S3x!{j,!s@$yQ3y!yT9xe!s&%!~O9!wS+]]S3z!uO+!#6?3!yJ-g01_KS3{p,2g0!#IS&3!#||&E!#I_%O1S3|!s/'}Q3X!#6p&!sJ%!s%+6!$-=-O1S3~O4S40!#C=$a5S41!#kM$42O2S43!v~$0!u2%f0Q3~O3S44!s9+!v_'!tk1EQ!tY+45Q3XQ3~O4O2!sd&6!sd3!|$%!uW5!uZ+!u9+x!sz%7!u4+48!s/'9!ui02D!s>':O4S4;!uU%b\S4!|q'S4=Q4:O3!uAD!t1,>Q3XQ4:!uA$4:O3S4?!uAK!wH/!uM+qO1S4@!t&%A!uI,B!s/'C!uI&47O1S4DO4S4E!u?%dCS4F!u?+GQ4D!u?G!t#+H!u?$D!u?%!saE3!wW4!u?%!u6$IO1S4JO!yk0O1S4KQ1?Q23!t2$23!t24g01ek!t4<!t~%!s|6L!yd2!sy2gU!w?G!w:'M!t-5N!#<g&!t3/O2O!{s$O!s,%P!s6%!#Q=%4Q!}h040O2S4RQ!s=3;O2S4!y3$!u~+4R!{w&TQ10Q!{}-f0!yu&UQ!t;1!sy1EO2S4V!sy&!sk4Q4S!sl&W!s@$?!t,0DO3S4XQ!uI%!t17~!s~'!~J5p!sG,!#94$0Q1DQ45Q3DQ3Xf!uw$YO2!#we%012ES4ZO3O2S4[!w{%!sx84:!sx39Q!sn4\!sn%]!}q9!sn:>!sn5^!sn%_!sn?D!sn3C!sn5`!sn%a!|U9!sn:H!sn5b!sn%c!sn>23!sn3KQ3E!sn2d!sn%e!}%7!x$/g01i>g01j_S4f!sx,L!th,O1!sz'g!sz%h!}#4!sw2lAS4i!sr,NQ3D!|\'!#CF$!tx0j!s|%k!{j&lO2S4mO2S4nO2S4oO2S4pO2S4qO2S4r!z_=!t^&~!sn&s!zs&!sY6!y/%10Q!sK&!s+%UQ4q!{g6!sS8!|g&:!|g&t!sg'p!|R8!xg%!t>3t!s+-XQ4o!}7:!scD!tZ&D!~&&u!sw'n!sw,!sy223!t^Cu!s+,!#30&!y^$4m!s{/!#31;!s}KQ23!s~$S4v!s@$4Q4l!t/1!t1_!s{&sQ44!s{:!#PvG!#Ps0g01mbS4w!#Pj%!#P}&!#ey[3~O2S4xQ36Q4x!$=f&4y!sx;!s@=!t:F4:O2S4z!t:$!$A9'4{!t:<{!t:_DO2S4|!t:$|!t:+}!t:<}!$:9X4Q36Q!$A?'!vT>4yO7!s$1!#U7:!yuUs!yu3S4~f!#I}$!#UjH4~eQ4kQ!#Ms$3~Q4jO3O6Q4h!s9-g!s9%e!s9&23Q4d!s9%c!s9&4DQ4b!s9%a!s9-`!s9%_!s9':Q4^!s9%]!s9-\!s9%[!t@-Z!s9$!#>&?3}!#:`350O3O2!sm,!s6$6!vI$!#@$,!#?r3Q4V!#;9$!#?p-eQ4GQ!#P7$4EQ1LQ!#Fj&6Q4=!s?';!s?$<!s?+3!s?'0!s?$1!s?'!u?%!#S}$42g01n@S51g01oi!#Y['1S52!#Ct$t!sM%Q51Q!s9$!#Kr2g021I!#Nt'!#@Z4g0238!sFA4g!sF'!#?b5g026V!sFA8E!sF+D!sF7:2!sFA;_!sF'!#He72=J!u60!sC1?1!sC/!{g3eg02@YS53!sK$!#Y8&!s5'!#v:N!#`q1!#6w3!#u[ELO2S54Q36Q54!#`kA!u[&1L!{8$!}zO!uY&!sf$g02B?!ua$!sm$!#WJ1!|R$!sN'Chf0O1g02EGS55O3i2F6method!|]$F!#Vi%55O2p,!s@',2H6!#at22Fk!t@%55!#z<~!#z<&!#7RU54!$2r/S56Q1{O7S57!#{0'57!$2KI2JQ2<O!$2='Lf1O2S58!$2@$1yO!$2@52lvp,2H3!$2?\Lg02HTS59!{`'11Q!s3&!tB&!w>~!w>@56!$6`F3[!$6`+5:!w;,:!w;M11f0Q3XO!$6Y%!w8'!s8%!w835stratp,2H4!w;O!w5+!sh'!w0$!s3'g02J<S5;!w5$!wf5K]S5<!wf/!s3%Q!sW&!wf~!wffH!|%+=O7!$+,dg02MHQ1!$_O'5>O2S5?!$=005=O7!xnR1?O!$<I+5>!$<I+!s?%!$Z63wrapp,2H5!}1\5>g02MfS5@!xI/!s3%!tD&!xI8!$f/$2Q18O1S5AO2S5B!$f7+5AO!$f70!sH%CO2S5D!$f:/5E!$f:/5A!$f:35F!$f:/5C!u~00S5G!#;%\!#6j[!#;5'S5H!sVCg02OMS5Ig02P4S5JQ1aQ3Hg02PWS5K!v`$O3S5L!#3I'!#Ge>!u{%!#<g$MQ5DO2!#<9SDi2G!$'R%!sO%G!y$%S5N!~N/Q5S5O!y'+KQ!s3&!wG$!~NR!wMY5HQ5H!v+A5MQ5M!uyV!#5//R`S5P!{d/!$1=%!ut+!ud,2:g02TIS5Qg02To!wQ,Rg02UPS5S!$&o$5QQ5R!s+$Q!$Qa&Q2wQ2wi2H1cn0112H0003!$Q]$!{O$AQ2yQ5S!$L'95M!#78'!u+&V6S5T!to&!#x&011Q1D!ti,UQ3E!#TE'!w{Lp-0!s%%!sx$a!#5J$WbQ1cg02XBg02XnS5V!s>%YWS5WO2S5Xg02Z6g02Zb!{b$XQ!sI'[KS5YQ!s%,W!#g8'2O3g02[!$W?$!yA&O3S5Z!#Un+2\!#eY$eQ1af2O2f1!s2&3O2O4S5[!$N#w!#Fa$=O2!#7}/g02]4S5\!s`7f5O6S5]!#9X-!t^ns!tV$!$qo$!$'l%!$>n'!t^:6O6O7S5^!t^xz!t^-3!t^I7!t^%_!t^,!#W%?0!#6o%54O3S5`Q1t!$EJ+O8O8!#<LBi2I4__x!{c%Ii2J4__x!sB%Ji2K4__p!#eX$Ki2L4__p!sP%Li2M4__p!sP%M!{q5!#3D&=f0O2f3!#GT+rf3O2f5O2S5!sK+y!s:$7O2S5bQ11Q5U!$+6$!z{$!$<a/!#=u-!s+$I!s+$J!s+$K!s+$L!s+$Mf0Q1!$O=%Q2EO2S5c!s7$!$}{%yO2S5dQ1C!$qq'!sP$1@f;p,2H2!$T=$!$HX_!#3k$!#8b'!#48&Q3J!#6+'g02]X!#t,74I!#rn,5eQ1LO!#:{,!#jK&!s?&S5f!#9w%f!#9r%!#4n/5BQ5EQ5FQ!#>F>!#EG~!#EG45IQ!#=d,S5g!#J/+g!#D?MKf0!ug+!#J/$Kf!#<m&!#D80Q5ff9!#D1S!$Ba$!#>;$C!xP&!#;],_MS5h!#>>-h!#>>0!#>l0a;S5i!sT/i!#>l[!#E1'9O1S5jO2!#E-,j!#E-2jO2S5kO2S5l!$F<0!#E'-j!#E'2!#E$0k!#E$0!#@>]!#DhB5IQ!#D-&Q5K!uX$!$DJ'!#@xDl!#CsV!xS-!xM0bcS5m!ww/!s3%!v+$!#?83!zR0!#4l$!$C2$!#U~+!$sb%!$:I/f!sI$f1O3S5n!t5&nQ2A!{$2E!#@'0!t;1!$oM$!#qg%i!t'%!%%h$!sP2!s}'012=S5og02dPS5p!sX0!tr&!#eH$e!sy20!#e?+qO3f1O3g02fDS5r!sU&5qf1!#c6&!uj0f!uY%s!uY&s!tZ&ei2N2H!$7R$N!t%%!wN&!#6G-!ue1J!vs8!|[%!t4%t!t4&t!vg6!w}42R!sr3!$=D&!w_+u!sv&uQ!%%k$!w_J1@!w_-!#i-$p!w_:B!w_/vg02gj!sU0!w\/!u0%!sv-!w\-w!w\%Q!wW%1@Q5w!wW:!~O$S5x!uQ&x!tR&e!wQP!$\D&!wV6m!wV-y!t3&y!v^6!$?P0!wV3X!s`%2X!w@F2Z!sq'LQ5v!#N5~!#4uH!#GD$!u-$!#4mI!#7]$!u`%!#qyO2_f2f!$$m$6!x/6!$?x,!x/2P!x/7P!w;&P!wu8!$@A4!sz2D!#_z'!#5R:bQ3Df2!sK&!y9%z!y9&z!#5R<!t52vO!#5L2b!|<'5oQ!#5+$b!#5+7v!sY2!|N-{!|N03vQ5{!|N:w!u-%|!u-&|!#5#&!wE/!$At5!u;2^!vC8z!|J-}!t/&}!#4z7!#Sz%!$D<%g02i_S5~!$$n&!%+K$!$?5+13Q1FO1O1S60!s,%1Q12Q4AO1S62!%+c163Q62O3Q!su+63Q61!s72!t%+!sw%O1S64!#qd'!sF&!$<],!$:J-S65!#qq&f0!}dgg02j9S66!#NfU!y-$61O2S67Q36!s7'2O2S68!#No&!t$W!su%67!sje!ta&4O2S69!su'!s^M5O2S6:!#47'!#4;?!xO,1!xq31!xq31Q!x_/1Q!xC/!#4oM!#7Sf!vzX8!wf$!xRa8!xRf!sj%!xGJ!sS%!x<T2!x<32!x<32!x<02!x<Z!%71,10!t[%>Q!#4D0Q2bQ2eQ!%9`36;!tr3;!tr3;!tr0;!tr-!#~$'!t9+!%6[%!sy1!s<+1!s<8!t',!s9+!t0,!#fQ~!#fQ$!#??@?Q1tQ5?!y=H!#p{%s!#?dG11Q5>Q5!%Kp%5>Q1r!xeS!wD&!ss'g02j]S6!#uf-!s3&!t&&!#?17!#A>$!s+%!#[O$Y!wA%!#>C&!#enVQ!#dX+Q!#d8~2HO!#d80Q!#cpF!#bZD!#aD-!#Eh<!#F&Y!#aj$\!#3S-!#anE!s+$I!s+$J!s+$K!s+$L!s+$!#aF<2H!#aF'5aQ5b!x_7Df3!#Dn'!#a4]5cQ5dQ2I!#`o1Xf9!#`oX!#CS6!#V&+lJS6=!{Q+!s>,n8S6>!{i-1DQ!sN&Q!s>,!#D5$!#[JV23O!#[B,23O2S6?!#[E/!s:%@O2S6A!#[E;23f!#[E>6@!#[Eh!#Me\1t!$A^+!$A`<!#\MU7!#\M/!#5zA!zd$6?!xP%5MQ6A!#5zW!#\_4!yF,obS6B!#61-!s3%!%+|%!sP-31MS6C!sP+KQ!s3&!ws$!yc$OZ!t0%i2O2R!%[I$Oi2P2R!uI%Pi2Q2R!u[%Qo").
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
    pose proof (pow2_range_9_15 wb9 H1) as R1. pose proof (pow2_range_8_16 (meml + 7) ltac:(lia)) as R2. pose proof (pow2_range_7_15 (meml + 6) ltac:(lia)) as R3.
    destruct dFg_BQ as [(Q1 & Q2 & Q3 & Q4) Qn].
    assert (Hm : 0 <= dmode dFg <= 4) by (apply dmode_range).
    constructor; rewrite ?Qn;
      cbn [ds_good_match ds_max_lazy_match ds_nice_match ds_max_chain_length ds_level ds_ins_h ds_insert ds_w_size ds_match_length ds_prev_length
           ds_match_available ds_prev_match ds_matches ds_high_water ds_window_size ds_lookahead ds_strstart ds_match_start ds_block_start
           ds_sym_next ds_wrap ds_status ds_lit_bufsize ds_opt_len ds_static_len ds_depth ds_bl_count ds_pending ds_pending_out ds_bi_valid dFg];
      rewrite ?Ews, ?Ehs, ?Elbs in *; unfold MIN_MATCH, MAX_MATCH; try lia.
    - symmetry. apply cfg_eta.
    - pose proof (init_u32_range g0 164 0). lia.
    - exact Q4.
    - intros t i. destruct t; cbn [tree_fc ds_dyn_ltree_fc ds_dyn_dtree_fc ds_bl_tree_fc dFg].
      + rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range 1) as W; change (2 ^ 16) with 65536 in W; lia | apply fill_cells; intros j; apply u16_cells].
      + apply fill_cells; intros j; apply u16_cells.
      + apply fill_cells; intros j; apply u16_cells.
    - intros t i. destruct t; cbn [tree_dl ds_dyn_ltree_dl ds_dyn_dtree_dl ds_bl_tree_dl dFg]; apply u16_cells.
    - intros i. unfold arr_u8_of. rewrite arr_get_init. apply init_u8_range.
    - intros i Hi. apply u16_cells.
    - intros _. apply CHAIN_heads0. cbn [ds_hash_size dFg]. exact dFg_head0.
  Qed.

  Lemma dFg_DD : DD dFg.
  Proof. split; [exact dFg_dwf | exact dFg_DX]. Qed.
End InitState.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
Ltac dpeel' name :=
  lazymatch goal with
  | |- dpure (let x := ?v in @?b x) ?c = ?r => set (name := v); change (dpure (b name) c = r); cbv beta
  end.

(* [comment removed for export] *)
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

  (* [comment removed for export] *)
  (* [comment removed for export] *)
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
    (* [comment removed for export] *)
    erewrite dpure_sbind' by apply dhooks_zalloc.
    destruct (ohd chs) as [[b0 g0]|].
    2: { cbv beta iota delta [dpure sret fst]. subst csX. reflexivity. }
    cbv beta iota.
    (* [comment removed for export] *)
    dpeel' s0'. dpeel' s1'. dpeel' s2'. dpeel' s3'. dpeel' s4'. dpeel' s5'. dpeel' s6'. dpeel' s7'. dpeel' s8'. dpeel' s9'. dpeel' s10'.
    replace s10' with (s_setup g0 b0 csX (di_wrap wb) wb9X meml) by reflexivity. clear s10' s9' s8' s7' s6' s5' s4' s3' s2' s1' s0'.
    (* [comment removed for export] *)
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s11'.
    replace s11' with (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) by reflexivity. clear s11'.
    (* [comment removed for export] *)
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s12'.
    replace s12' with (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) by reflexivity. clear s12'.
    (* [comment removed for export] *)
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s13'. dpeel' s14'. dpeel' s15'.
    replace s15' with (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 csX (di_wrap wb) wb9X meml) (ohd (otl chs))) (ohd (otl (otl chs)))) (ohd (otl (otl (otl chs))))) meml) by reflexivity.
    clear s15' s14' s13'.
    (* [comment removed for export] *)
    erewrite dpure_sbind' by apply dhooks_zalloc. cbv beta. dpeel' s16'. dpeel' s17'.
    replace s17' with (S5og b0 g0 csX (di_wrap wb) wb9X meml (ohd (otl chs)) (ohd (otl (otl chs))) (ohd (otl (otl (otl chs)))) (ohd (otl (otl (otl (otl chs)))))) by reflexivity.
    clear s17' s16'.
    subst csX lvX wb9X. change (cset_msg (cstrm_of_call zc) MSG_NULL) with (cs_init zc).
    change (if level =? Z_DEFAULT_COMPRESSION then 6 else level) with (di_level level).
    change (if di_wb wb =? 8 then 9 else di_wb wb) with (di_wb9 wb).
    (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
  Theorem dinit_DD : forall chs s zr,
    dpure (deflateInit2_m dhooks zc level method wb meml strategy) chs = Some (Some s, zr) -> DD s.
  Proof.
    intros chs s zr H. destruct (dinit_some chs s zr H) as [Hbad (b0 & g0 & bw & gw & bp & gp & bh & gh & bb & gb & Es)].
    (* [comment removed for export] *)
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
