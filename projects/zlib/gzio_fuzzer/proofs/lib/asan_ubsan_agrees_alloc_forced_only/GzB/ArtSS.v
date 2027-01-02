(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/RT_sep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 106 of its 335 lines of code are new or changed and 493 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/ArtSS.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ArtSS () := KReplay.lz_vm "#$c7I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B6RT_sep7geo_prb!t'q8RT_state5l_PRB!t'z3lay!t%z4l_SB!xc<3add!sC=pow!x>G2!z,82eq!z+>6modulo!z0@1!v1utrans9reg_avoid!w:z2pr!u1z<pclass!u4~te3l_T!}Xx6geo_wf!}W{rt!t'}9layout_ok!t/z7regs!u6}7live!t,}6sec!u3~quar!yO~f!w?~9budge!zXu<R_depot_defs8!s1%!z[|3dep!wC{l_DNB!t'}SS!t'{7l_ACEIL!#B/=t!xb~3d_n!t,~5d_tot!vY{dep_inv!t,z8rt_coun!u5{6reg_wf!#A+8or00I!{5zregst00!uMz4reg!#C7=of_natC!uk19Datatypes6length!tjz2ca!t$pA;R_sizeclass8MaxCountI35stdpp4base5NoDup00!uh<3ap!#5lz4r_fl!yv,5Lists7ListDef6Forall!y}|4ck!y|~4r_stI!y\<option00C4!zF&!ur%4List9nth_error!zd=to_natK!t-C1K!vZ~01!uV<4bool!vz|7ca_ini!uu=!tM%2!tm=list00K!sFA!uU=3nat!x&92In!uk{r_muser!#9CzkUserCa!#A7{kUMap!#T2<mul!#5P|9ClassSize!uT{r_mfa!#<vzkFaCap!#<v74True!|wr!vY07rz!s3$!t0~!wc$ID!t0}6needed!t/}?!yv+_rangeK!wq73and!#[2p3Lib5Frame=disjoint_from!zFq;R_prim!#GU$rinfo!t-}6RIS_of!t/}2!}\rA6Shadow4shad!u,~rb!#69=ax!sC=div!sC=su!s}44Znat5Nat2Z9is_nonneg!sh<>pow_po!sND:pow!sJ'!#;|&9micromega9SatDivModCZ_mod!sP&!s,&!#=<A2I!sw5:ZM!s1';!tX%!wT$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#?6?!sEB1!t5K5!sOK7!v+N!tL76VarMap1t03!sD@2!sD@1I!sD?!wx75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#D`<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!yPF3Op2!x38!sp2!za=!v>%!uvG3!#K{C2!tWE!tzF7!#q&=N!t2G5!yB<8B!uC&!sH6!|O-CZ!sT$Checker_sound!#>X72eq01!#L;A1!t:A=!t:0!sR6!|a&4find!~VN3!#PO~02!#;xp!#q6%8slot_geo!#H^zp_abeg!t+}u!t+t!v8&<live_in_slot!zI9or!#;@L4!|S>3Pol!{;/!#{>53!#4FH1!#XT<eq_dec!#7[16Specif7sum!#W+%!#H\7not!s?86eq_ind!|Q+!tC&:!s,%_dec;Z_lt_le_dec!vc<!#6sI5!tR88!tR%_!#[G=divide!#BO<mod_!sJ%!#7:E7!#Pj75False!$$k=<!t/%_mul!ty>!sL'trans!#5V9x!xT>8mul_comm!t0Dad!vQ?7add_mod!|hx9geo_gran!#a&<4prod!#\c>!sF$1!#3]y5l_PA!#t/}TCX!t'}DTV!t'}F!#v9{>startup!y/%s!t4z8!t+$!#{\s6Layout?K_LOW_SHADOW_lo!t3x@K_HIGH!t4'hi!vIuiface8SEGTOP_A!#3';Amul!#Q50!tYq9RT_facts07rta_sp0C4ELinuxProcessSemantics?!s<25State<sp_window!wRt!#h8,tA!th`hi!#H+D4!~/}sp!#d>q!#[&%3SHB!#>U24Zdiv:Zminus_mod!$=y9x00!#Q[';setoid_ring<Ring_polynom!v8&!#QZ+!sP/!#?f%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3!#>h7!#ie$!ui9!sl0>mk_monpol_list!#^A<op!#nS=eq!#_]<7quotrem!xFE3Mon!xnG3P!#F+$!sNEeq!sLE:norm!xg%!u:=div_mul!sG<5max!#B1>div_pos!#CB=ax_spec!#a+Bdiv!#6u~!#Mt+frames!#D2xsep_!t-$!#:]y7fs!#qBt!#F@/apart!wr6;ZifyClasses;rew_iff_rev!#L+2Peano2l!siC5mkre!z44!#hI,6inj_l!$4Gz5!u]&!#HW93fs!sC>snd!|^Bo!sG==mod_pos_bou!#bL=:comparison!#JO=!sL/!#Y@o3Lib9LiaTuning9zify_don!#PXF6!zZx4ac_T!$8|zsec!$1~}3sec!t%z4s_m!$Zez4smsz!v1|!$Bqr!$]q&map!#a-t;R_glue!$D|$ru8!u1zod8_of".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

(* ---- the layout with a new shadow above the ceiling ---- *)

Definition lay_vsh (L : layoutA) (v : list byte) : layoutA :=
  mkLayoutA (l_sp0 L) (l_top L) (l_PRB L) (l_SB L) (l_PAB L) (l_T L) (l_TCX L) (l_DTV L) (l_FSB L) (l_DNB L) (l_SSB L)
    (l_f0 L) (l_tid L) (l_maps0 L) (l_al0 L) v.

Definition set_vsh (Σ : rtsA) (v : list byte) : rtsA :=
  mkRtsA (lay_vsh (lay Σ) v) (pr Σ) (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ) (fs0 Σ) (fs2 Σ)
    (fs4 Σ) (ia_init Σ) (credit Σ) (live Σ) (frames Σ).

Definition art_avoid_ss (W : list ivl) (Σ : rtsA) : Prop :=
  consts_avoid W (lay Σ)
  /\ (forall c, 1 <= c <= 31 -> reg_avoid W (l_SB (lay Σ)) c (pr Σ c) /\ pclass_avoid W (l_T (lay Σ)) c)
  /\ (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk_avoid W (l_SB (lay Σ)) c i st)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk_avoid W s)
  /\ sec_avoid W Σ /\ quar_avoid W Σ /\ dep_avoid W (lay Σ) /\ fs_avoid W Σ /\ dsjl W ia_lits
  /\ Forall (fun r => disjoint_from W (shad (fst r)) (shad (snd r - 1) + 1 - shad (fst r))) CS_ACC.

Section CompSS.
Variables (Σ : rtsA) (m : mem) (W : list ivl).
Hypothesis HA : ART_A Σ m.
#[local] Notation L := (lay Σ).
#[local] Notation SB := (l_SB (lay Σ)).

Hypothesis R_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from CS_W a n -> disjoint_from W a n.
Hypothesis R_grant : forall b gn a n, In (b, gn) (startup_grants L) -> apart b gn (l_PRB L) 0x2000011000 -> apart b gn (l_FSB L) 0xb09000 ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.
(* Section Comp's R_shad (and CompFs's), for shadow ranges of memory below the stack window only *)
Hypothesis R_shad : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= l_ACEIL L -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) ->
  (hi <= l_FSB L \/ l_FSB L + 0xb09000 <= lo) -> disjoint_from W a n.
Hypothesis R_shadf : forall lo hi a n, lo mod 8 = 0 -> hi mod 8 = 0 -> 0 <= lo -> hi <= l_ACEIL L -> shad lo <= a -> a + n <= shad hi ->
  (forall f k, In (f, k) (frames Σ) -> hi <= f \/ f + fs_size k <= lo) -> disjoint_from W a n.
Hypothesis R_prb : forall a n, l_PRB L <= a -> a + n <= l_PRB L + 0x2000011000 ->
  (forall c i n', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n') ->
     a + n <= p_ubeg SB c i n' \/ p_ubeg SB c i n' + n' <= a) -> disjoint_from W a n.
Hypothesis R_secmap : forall k0 s0 a n, nth_error (sec Σ) k0 = Some s0 -> s_mb s0 <= a -> a + n <= s_mb s0 + smsz (s_n s0) ->
  (s_quar s0 = false -> a + n <= s_ubeg s0 \/ s_ubeg s0 + s_n s0 <= a) -> disjoint_from W a n.
Hypothesis R_fsb : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0xb09000 ->
  (forall f k, In (f, k) (frames Σ) -> a + n <= f \/ f + fs_size k - 8 <= a) -> disjoint_from W a n.

#[local] Notation slot_geo := (slot_geo Σ m HA).
#[local] Notation live_in_slot := (live_in_slot Σ m HA).
#[local] Notation abeg_mod8 := (abeg_mod8 Σ m HA).
#[local] Notation map_geo := (map_geo Σ m HA).
#[local] Notation ac_slot := (ac_slot Σ m W HA R_prb).
#[local] Notation ac_T := (ac_T Σ m W HA R_grant).
#[local] Notation ac_DTV := (ac_DTV Σ m W HA R_grant).
#[local] Notation ac_lits := (ac_lits W R_img).

Lemma av_reg : forall c, 1 <= c <= 31 -> reg_avoid W SB c (pr Σ c) /\ pclass_avoid W (l_T L) c.
Proof.
  ltac2:(KReplay.run1z (kr_t_ArtSS ()) [] "#/axp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2S15Q12f0Q!s?$2HS16Q!s%,4O1O1S17O1S18O1S19O1S1:O2S1;O2S1<g002mp,2Σp,1mp,2HAO3Q11Q!t>$4Jg005gS1=!sI$!ss%>g007BQ!s:0?O2S1@!s^+8^S1AQ1AQ1?g009;S1B!tn%9XS1C!te+DQ13!tu$C!s+'!sB,EO1S1FO1S1GO1S1HO1S1IO2S1JO2!s]$C!s%@!se$KO1S1LO1S1M!s{%NO1!s$'S1OO1S1PO2!tv$>!szF!s%%6!s2:!s%2!t+$Q!t8%RO1S1S!s2%T!s,%U!tX,!s$=S1VO2S1WO2S1Xg00:=S1YQ!y0$:WS1ZQ1?Q1BQ!vf&!u_$[O2S1\O2S1]g00;7S1^O3S1_O2S1`O2!wh$@Q1`Q!yn$;US1ap,1WQ1?f3g00=6S1b!xF$f3O2S1cO4g00>PS1dp,1Wg00@4!xh1ef3O3O!z?$!s~&Q1XQ1_!s/$!t&+7Q!s}'7O2O4Q!su%Q1ef7!sd'XQ1_g00AO!zL3g00Bk!t@&!u,%DH!tR1f!s=%EiS1g!sO0GH!s50H!sD1JE!s50Kd!s50MA!s50Nbg00PFS1h!s=&g00Qa!tV1ig00S>!s:1jg00T[!s:1kO4!s{%V:S1lQ1Ag00VVQ!t%+O1Q1DO2Q1\!wx&!sJ&X5!sJ13!~H-9!yM+2!y&-!ze/!|g&mO1S1nO1S1oO1O2!t0$g00Y!tN0g00[5!s4'2!s$3S1pO2S1q!xR1<!xR+<O2S1r!xU0<!xU'fQ!s^&!wR,p!sn1@!sn+@!yB2@!sk'!sb30Q1<g00\US1sf1!sf+1O2S1tO2pB1000i201cpB1120S1u!s^%g00^3S1vQ1lf0!vP$4!v`%lQ1:f0!v=%Yg00^MQ1tg00_lO3!su%!sp%!tM+!#5R'aHS1wg00ahS1x!t1%bHS1y!ta-zO2!w%$cbf!ww&1g00eES1{!sW%eZS1|!s~$zg00f7S1}Q1tO1O3O2g00gSS1~!sE$!tN%1Q12Q1^f0O2S20!uB&wQ1xg00h4S21g00iRS22!v8+2O2O1S23O2!xr'Yg00jnS24Q2!xn%kPS25Q21Q23g00knS26f0O1!}F$lNS27Q!s~$m!tC$8O3O2i211ipB0121Q1zO3O2!wA'!vJ-Yg00nNS29g00nn!|Z+10MO3S2:!uI$Yg010mS2;Q10O1Q!vZ'0O2g011MS2<!s?$!wP$120!t2%!x?'11mS2=!v3'!x@%f!w'$2f1Q1:!ue&Q!u`&Q!u['f1O3Q28O3g012LS2>!tY$wf2O1Q!wS&!tV&3O2Q1}Q1c!wW$!x},!u_'1!ue&!uD'Q2;!t9&!wG,0O2O1Q2<!s?$!u?1!|t+2?!|#1D!sd+D!|#2D!|#$1Q1uQ2?f1fGfFO2Q1sfG!sY+G!~I&!yD+g012cS2!||,HO2S2AO1S2B!vL$Q2Bg014BS2C!sb+Y!uH$Z!sA%5bS2DO2Q1^!#>q+17?S2Eg017\S2FfHO1!zH%!w&$2Q!t-%G!z5%S2HQ!t:%1Q1lQ2BQ1AQ2HQ!s^%!t~69@S2I!sj&J!tr&Jg01:]S2K!tr5JQ!tm2Q2E!y$$EO1S2L!tg&10Q1}!s{&M!tg%Q!t+%1Q!}F$Q2M!s4&!}&1!|x0!uV&!vj'IO2S2NO1S2O!|q-!z23OQ!|b'!z7$O2!|K&2M!u$&~!sM$1Q21p-0f0g01<;S2P!sB$5!v8'Ag01<WS2Qf0!#DA%2RQ2FfJ!#3a$YQ10fJg01>9g01?[!t?$1S2S!}W%S2TQ2TQ2Pi222sti231nn0112200040010123!s'$00!tm$2Q2GO3!vl$H!#9`&:O2S2UO!#8w3!vV&!{$+IQ2N!zw0I!#7x&!xS&Q!zN-J!#4R$V!xW&VQ!zF7!sU,KO2S2WO1S2X!xf72FfK!zK3!sT$Y!zK'ZQ2X!zK,X!zK$Z!s^&!zK3Q2I!se&[!tm&[Q!zA7[!tY8!z92!sn$\!z9'[!z90\!z9TLO2S2]O1S2^!v_%_!z<:^!z<;\!z<9Q!z72!y|%M!y|-MQ!yl,`Q2`Q2P!yaCY!ya&ZQ!yV>!x\-!uP%a!xP:LO1Q2_O2S2bQ2a!x;,a!x;$b!sI&!x;8!s~$c!x;&c!x;8c!x;G!sn$d!x;'c!x;0d!x;TMO2S2eO1S2f!#3N=f!x8;d!x8ON!x8-N!x8-gQ2g!x8F^!x8&b!x88!t8$!~f+MQ2e!~f0M!~f'!~76N!#;q$!x_8O!~12!sZ'OO2S2hO1S2i!~='j!yU$!s:$k!y0,k!y0$j!sr&!y08!sY$l!y0&l!y08l!y0G!sn$m!y0'l!y00m!y0TPO2S2nO1S2o!~E%p!y3:o!y3;m!y3OQ!y3-Q!y3-qQ2q!y3Fi!y3&j!y3=!xA'PO1Q2pO2S2r!wx$!uZ$s!wx,s!wx$r!sQ&!wx8!sY$t!wx&t!wx8t!wxG!sn$u!wx't!wx0u!wxTQO2S2vO1S2w!~&>w!wu;u!wuOR!wu-R!wu-xQ2x!wuFo!wu&r!wu6!t6$!~$+QQ2v!~$0Q!~$'!x>'R!}Y:RO2S2y!u~$!v}$@Q!s4%!xV'!~_,SO2S2zO1!xg$!sz$S!#=`2zO1S2{!~I'|!sJ&!y38!sQ$}!y3&}!y38}!y3G!sn$~!u4'}!y30~!y3TTO2S30O1S3!v/$S32!y6931!y6;~!y6OU!y6-U!y6,33Q33!y6F{!y6&|!y6;!x-$30!wz/TO1Q3!t3$4!s5&!we7!uz%5!we%35!we735!weF!sn%6!we&!sw%!we'36!weTUO2S37O1S38!}r=38!wb:36!wbOV!wb-V!wb-9Q39!wbE31!wb%34!wb4!t4$!}p+UQ37!}p0U!}p'!}30VO2S3:!x7/V!}323:!}{,!u4&!xF5!su'WO2S3;O1S3<!xR&<!xR8<!xRG!sn$=!xR'<!xR0=!xRTXO2S3>O1S3?!}9%@!xU:?!xU;=!xUOY!xU-Y!xU-AQ3A!}9F2!uu&B!}A&!wa$W!wa/3B!w\'!xv7!}&/!uk$C!wV&C!wV8C!wVG!sn$D!wV'C!wV0D!wVTYO2S3EO1S3F!}&>F!wS;D!wSOZ!wS-Z!wS-GQ3G!}&F?!wK/XO1Q3@!w>4!t>$!}4+YQ3E!}40YO!#Rh2!|C,Z!zN%H!wh&H!#:S7!sU,[O2S3IO1S3J!w|G!sP$K!w|'!#XH/3K!w|T\O2S3LO1S3M!u+%N!x#:M!x#;K!x#O]!x#-]!x#-OQ3O!|TI!uu$P!x//[!|T0P!|T8!wB3!ui%Q!w6G!sP$R!w6'Q!w60R!w6T]O2S3SO1S3T!|4>T!w3;R!w3O^!w3-^!w3-UQ3U!|4FM!w'/\O1Q3N!vv2!t<$!|2+]Q3S!|20]O!#P42!{[,^O!#P4:!wE1!sV'_O2S3VO1S3W!xO'IQ3!#<j%!wV+W!wVT`O2S3XO1S3Y!wV>Y!wV;W!wVOa!wV-a!wV-ZQ3Z!{cI!uw$[!w^/_!{c0[!{c6g01A<f`f_O!#9@-3Q1MO1S3\Q2Ff`!tg%2!s2&!sD$!zb$]!v-'!x-&!sE%3\!w|&!sx/!sp%a!sp-aO1Q!sh6a!sh/!yX1b!w]+b!#jP1b!#6m/!t:%c!t:-c!t:9d!t:/g01BfS3^!t?-e!t?+eO2S3_O4S3`!tE-eO3S3aQ3^g01CAS3bp,1Wg01DeS3cg01FEQ1?O1S3d!sg%e!$#}08!#~X'3f!ub%!sh+GfS3g!tQ$O2S3h!{4$_O1S3iO3S3j!sO,ICS3k!#g\$J]S3l!sZ&!xm&e!#Cc2_O1O2S3mO1S3nO2S3oO2O1g01L:S3p!#k^$LWS3qg01M4S3rQ2@!s\$Q3oO!y-%KO1S3s!yS$3S3tO2p,5R_prbQ3eQ3fg01MQS3uQ!t3%v!ye$^Q!t<%wg01N6S3xQ1DQ1IO2S3yQ1lQ1^Q1DO2S3z!sU&1IO2!s?'J!#s~,000S3{!sK'!sY$|Q2Pg01N^S3}!s}%f1O3pB0000i242Ha!|0$4S3~Q!sS$!sd'!s~/124S40g01OBS41Q2Ffh!y2&S42!sW&!s;%O!s5'!sC%3!st'!yg$j!s[&!u$244Q41!#55-iO2S45O1S46Q2DO2S47!sn&46!t/+!s?%8!t/-!sg,kO2S49O1S4:!sN$!t?3;Q41Q1?Q1!ts$<!sj'?!t'+!s?%=!s4']O2S4>!sj1?Q!wn&[O2S4@Q!wc,[!wc,!sm$A!s_1B!w-&!wV&[!wV,!wP&4C!sH&4=!wH1D!vF$!#Ku+mO2S4EO1S4F!v,&G!vF'FO2Q!v;0!s\,oO2S4HO1S4I!v;8Jp-0!s%+!#8Y&!s%,g01P3S4Kg01PSS4Lg01Q?S4Mg01QkS4N!sI%RTS4O!s1%S=S4PQ4Pg01S\S4!$2E$4RO2S4SQ!sV'T;S4T!s1&dS4U!t:$3Q1NO1S4VO2Q!st$Q4PQ!sg$2S4WO3!s;'QO2S4XO3S4YO3g01UMS4ZO2Q2<Q4L!#9n$;!s0$g01V9S4[!s\$!s+,g01VWS4\Q10f5O2S4]f6g01W5S4^!#|k$4f2!sW'!sL$6O2S4_f6Q!sG+S4`O4f1!sL04O2S4af3!sL,O4S4bg01WSS4c!s:$g01X1S4dg01XUS4e!s;'Y@S4fg01Y_S4gQ4gg01Z?S4hg01Z_S4iQ!sQ&Q4fQ!sG$Q!sB$[CS4j!sB;gS4k!ue%\RS4lQ10!}]&mg01]5S4ng01]\S4o!wE$KO2S4pO4g01^?S4qO7S4rg01^_S4s!t27f8O6S4tO7S4ug01_CS4vQ4gO1Q4d!sV7Q!u=9Q!u89Q!u3$Q!u-%1^O2S4wQ4nQ!t|&nO2S4xO4Q!tw%yQ!tr:9O6S4zO7S4{Q!tmw!tb/!}W$|!tb+}!tb;:O6S4~O7S50!tbD!tK@!tE%4O2S51!tV-!$5#%2S52!t['53Q!wc}!$2y&S54!tT-6!s<+5!tT&!v-;;O6S56O7S57!tt,!tF?!ud$g01_eS58!s7$!s+%2g01`HS59!tk-DO2S5:g01`kS5;Q1HO1O3S5<O3g01aIS5=!sS,4VO2S5>Q55O3O3!u+&O8!s$'g01al!te,hO2S5?g01bNf0f2g01c@S5@Q29g01cZS5AO2S5BQ1Y!s9%d:f0f2O2Q5AO3dg01df!tp$^f1O3O4S5Ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#H=$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%A!#9<@!#Eb'f4O2f6O2S5D!#H+&^!s6%Ef8O2S5F!s=,5O2S5Gf:O2S5HQ12f3f!{Q$I!#Hf,4O1f6O2f=O2S5JQ12f5Q1AQ1Af6Q1J!#D%$4Vf7!#IU$!#;@-!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q12fo!$+]$5KQ12Q4IQ2CO2S5LQ12Q2IQ4HO1S5MQ2KO2S5N!s<$Ffo!#H\%S5OQ5M!s8'4IfoQ1?Q1>f;fDfTfjfnO?i2B7__arith!xp$Bi2C7__sat33!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$Ii2J!s7%40!s7$Ji2K4cstr!s4$!ut$1>Q3eO2eQ3vQ3wQ3yQ3{Q3~Q40Q42Q44Q47Q4;Q4<Q4?Q4@Q4BQ4CQ4DQ4GQ!#?zBQ4KQ4Lg01eES5P!#?;$Q4SQ4XO3S5QQ4M!s:'XQ4SO3Q4ZO2S5R!#>b6Q4bQ!#=2%!#5p;u!#6:C!#9RC!#88a!#5</1Q5<O3S5S!#59&PO2S5TO3S5UQ4n!sM'5!sE'VO2S5VO3S5W!#7/'!#8ZW56!ttB2Q4n!tD'!{o$X!#9v'YO!#8&J!ua/SQ!#7E$5>Q52O3O3!t+&3fO2O3!uc$W!#7M3Q5?Q5C!#6B$!#66$!#6,$!#5}$!#5u$!#5m$!#5e$!#5]$!#5U$!#5M$!#5E$!#5=$!#55G5DQ5FQ5H!{`$AQ1Af3!#4,$!$SK%f5!wM$O2Q11f=!#4U%!$BM%!sX&!sL&!#4b+6!sE$3f!sg%7!x6&Z!#4t~!#zz$!#6V&oO2S5[Q5LQ5NQ!#4L1Q1>foQ1?!#4L%ffnO?!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3L$!#3A$!#39,A!#S;$O2Q1WO2eQ10Q2!xm$!#8>0!vT%f2!v`&S5\!#\t422Q1c!sR$3Q!$H]%1f1S5]!$Jt$O3S5^g01g!$SX1f4f3Q5]f2O1f1f0O8S5_!#:Z&lQ1?!#9w$`g01hmS5a!s8$f3O3S5b!xJ$!u=&5bQ2Ff!$ME%AQ5`!#NO-4O2O1S5c!x}&Q12Q5cQ2!#mi&!#ZP&4!#^?+!#SV%4!#\=0!s$%S5d!to05O2S5eQ!tj%5f4O3S5fO2S5g!tm-fQ2Ff5!tm+e!tm/5!tm%h!tm/h!tm55!tm45!tm5S5iQ1v!xJ'cQ3dflO2S5j!xT$g01jKS5kQ1?f6!tz$4S5l!{y+5l!w4%mQ5jO2!$&W&!u\%7O2!uY&7f6O3O2S5n!uV-!s@$8f7O3Q2Ff8!u_'!sb%8!$&p$!uf'8!uf%o!uf/o!uf58!uf48!uf7p!tT39f8!tT%9!tT19!tT19!tT%q!sl%r!tW'q!tW59!tW49!tW3S5s!w=3pO2S5t!|k%!w8%:!ti$4S5u!w8,u!#Bb$vQ5t!w8,!uA+;f:!uA%;!uA1;!uA1;!#gB&S5w!u0&2@Q1rO1!uC5<!uC4<!uC5x!sl-!t2&=!#j0$CO2S5y!sx0=!sx4=!sx1S5z!v;3tO2S5{!v;/>f=f<O4S5|!v;,|f<O2S5}Q5{!v;,!tb-?!tb-~!tb0@!tb4@!tb260g01ki!#4;1Af@f!tZ$O8S6!#gb$!sj%!wX'Af@O3Q2Qf?!t0$!u2%!s\$O4!#m>'1[!sH,!z[+!s8%f?!$$g$AO!#`X'!u=$!{3%62!tA6BfA!tA%@!tA-B!tX$4O3S6!tD1@!tD4@O1f@!tD%B!tD-@O2S64!tE%5!wf3yO2S66!wf/C!tV$4S67!wf+67fAO2S68Q66!wf'!u11DfC!u1%B!u1-DfCfB!u1%9!u10C!u14CO1fC!u1%E!u1-C!vM':!sf0DO1O2S6;!si0DO1fD!si%F!si-DO2S6<O2S6=!ur3}O2S6>!ur/GfFfEO4S6?!ur,?fEO2S6@Q6>!}o-!tV$!t6$S6A!tV0GO1fG!tV%I!tV-GO2S6BO2S6C!sU0HO1fH!sU%J!su%D!sX&HO2S6E!u'2p+01!sl$F!u-/KfJfIO4S6G!u-,GfIO2S6HQ6F!#3w/2QfJO1fJ!tB%L!tB%I!tB&KO2S6Jg01mKS6K!tG3!v#$L!tG/NfMfLO4S6M!tG,MfLO2S6NQ6!s-$OQ3u!#uF3!st+P!tN%QO!v1%^Q1wQ6!$C|$!#LF-!#gG$3\O2S6RQ3zQ43!#g?&B!s@,S!#eW16T!#gG/3\!#gG36U!#kq/!sh0!sF$VQ41Q2Fp+01J!#3_'!sR$!s;+O2Q!#kd0p+01L!#kg7!#kd0p+01!w7$WO1S6!$V=&!tW%X!#hD2!s\0M!#zT'!t-3!#OZ4!#i^-p+01OO2S6YO1S6Z!#ia$6[!tC'Z!#ia;p+01QO2S6\O1S6]!s_&^!w63_!#IB;4KQ4LQ5PQ4X!#PR0!#h['!s%%RO1S6`O1S6aO1S6bO2S6c!#Pu%!#Pr8!#hQ2!#gX%3O2S6df4!#g~,6ef4!sJ'af2!s@/f!#h@$!s7'!#QmC!#`_9!#_j86O6S6g!#_]EQ!#O;+6h!#PY[4r!tW;7O6S6i!t#]yQ4t!sd]!#fjKC!%#&,6jO2S6k!v5+lQ4zO7S6m!#RPO!#RG$1Q!#cD$5:Q5;Q1MO1O3S6nO3S6oQ6n!#RS%<!t:+p!#RT_!#RHO1f4Q1;!#;['3\!z~%qf6O2S6rQ11Q5Gf8!#;|+^f4O2S6sf:!#6w'2Ef4Q6SO2S6t!s-$Q1JO2S6u!#R,W!#Qy;6]!%$BK!s%V7O1S6vO1!s$[S6w!v/%2IQ!#4[$x!#aK$6y!s<$F!#4x$!#aN$!vW$!#RX%ZO2Q6x!sG-6]fZfWf\fefuO<!#T/Xi2L!#`[%1!s7$Li2M!s7&2!s7$M!#TQ/2EfN!x$%!x,+!#<':FO2S6z!#<'${!#<'/{!#<'36RQ6TQ6UQ!#:l-K!#:l6K!#:l9M!#:lILO2S6|O1S6}!#:l/}!#:l?NO2S6~!#:o[PO2S70O1S71!tC/71!#:l?RO2S72O1S73!tF6!#k9B!s%4!#:~$!#:x+!#:u1PQ6bO1S74O1S75O1S76O1S77O2S78!sZ076O2S79!#}e'meS7:!s1%nNS7;!s1&oS7<!#rc&7=!sb'5O2S7>O3S7?!s{14O2S7@!s:&6cQ4YO3!s$'Q!#}x8!#<H6!#<N,9O2S7Af<!#;{+!#<Z-!#}{+!sY-;O2S7B!sY0!s2-!#~2-!sa4:O2S7C!#~d-!sm03!sY6<O2S7Df7!sM-5!sA&8O2S7EO4O4!#>%E!#9UJ!#:[%!t&$FQ6nO3S7G!#9M4!#hze!#xS+!#KG$7HQ5!#f1%!sA,!~%$S7I!tEtLO2S7JQ7HO3g01oMS7KQ51!t5g!t/&GO2S7L!#ie+6wO2S7M!u?m7JQ7I!w]&!#j0-5Q7GO3Q7L!#z>'!#@ywm!wo-FO2S7N!#?X&7O!#C@:>O6O7S7P!#BZ~!yP'mO1S7QO2S7R!tg+S!tg;?!tg%T!tg~!tg%7O2S7U!t_+V!t_;@!t_%W!t_w!$&b/EO2S7!#H~&!t\;AO6!#qSQ1!~&$S7Y!z]65<O3!#ql+7X!$&$7!#qafi2N4__x!sR%Ni2O4__x!sZ%Oi2P4__x!sb%Pi2Q5__x1!#SW$Qi2R!s5$!$$r$Ri2S!s5$!$$s$S!#G>T!s%;!#Ae&7!#Fo$7Z!#Ah,!sC$f<f2O2!#9-$[!#]D'f:f=O2f!w#$\Q12f=!#3d%]!s\+=O!t&$1Af6Q2Ef;!t/&^O2f>O2O2S7!#nt'\f:O2fAO2S7`!#Hf+<O2S7afCO2S7b!s=,;O2S7cf!yL$!#mm&!#ER&;O2f!#ZX'f9!u+%e!tU&;!#tg-<O!$&KH!#IfT!#tm-N!s+$O!s+$P!s+$Q!s+$R!s+$S!#J>?p+01RQ1!#K]%73Q!#H_,!#BN$fQ2K!s9&F!#Bh$!#H\%2QfYO1Q2@Q3IO1Q!$Xa%!#b?$[fZO3f[Q7f!s\-73!t<&?fY!#]#%[fZfYO4f<f>fFfKfOf]fffv!#IK$I!#I<X!#I1$!#H~-i2T1!sI%TQ6OeO3i2U2_H!{4$Ui2V2Y!$1?$Vf1f0O2n200100!$Rm$!s/$0!|>%Ti2W2Y!|+%W!sREX2Y!|g%X!sR?212T!tX'Y2S!tX%Y!t+EZ2S!tX%Z!sRE[2S!tX%[!sR+1!tX9i2\3Hn'!sS$\i2]3Hc!s3%]i2^2!s?&^i2_2i!s2%_i2`2!sJ&`O5Q3^Q3jQ3t!$N|+hQ3i!$-z5!#LU3!$LT'S7g!#I}%!s;%!#LR3fl!$L~87hQ41Q!$L%%S7i!sZ&4:!#L>44EO1S7j!$I>67k!#L58!$Il%S7l!s~'IO2S7m!$JM:qO2S7nO1S7o!t58p!#6FA!#Kj2!$Ij%Q4T!s+$!$I`'!#TVF!%U_%S7q!#T+/7r!s/'s!#EV$tQ4WO3S7uQ4XO3O3S7v!#K6;!$2L~!$2LM!$BnD!$ABO!#=[02!#=V&5Q6nO3O3Q7M!#=[5!$06~!$06B5IQ!$=E27ZO2Q6wO!$=>~!$=>%q!#92+!#~i$S7w!#95&!{b$x!#95,fq!$=8&7yQ7x!s8'7ofq!$=8%=fFfVflfp!$/j_!#8K/!}R$>Q3h!$<18!#45-7gQ7hQ7iQ!~a87lQ!}j>!#jP-!$;f0S7z!#TS7!#iV04!#Sa8\Q10f2O2S7{!sI1!#ijZrQ6g!#gy^!#h_^}!#h__zQ!#k+/!#fn$S7|!#fq~!#fq,Q!#Dr$2O2f4O2Q11Q6sf!%+R&2Q1^f3O2!#fr%f:Q12f3!$:7&!#fRlS7}!$9P0qO2Q!}$%7xQ13Q7rO1S7~O2Q!|q4!|k&p!#dLZ!|i:AQ2Efe!#d6Ef!%E3%S80!#d0-80O1S8!#d3Cfk!#>\&8!#d3+fk!#>\6m!#>\883!$d\1lO2S84O1S8!%2J$S86!sn&85!#d0;fnO2S87O1S88!#=m689!#d3BfpO2S8:O1S8;!tF&!$dw&8;!$b\<rO2S8=O1S8>!tF8?!#?/J!#b7'!#bK$6`O2S8!s:+W!$Ir$8A!#bJKaf2Q4]!#4c-`!$`H0!#`Bk52!#`7$8B!#r^58C!#3_Y7O!#u~~4nQ!$ZT'S8D!ucB5!#_-+7~O!$\b&O7S8E!tnC!#vb-!w-W!$L_,7XQ5VO3S8F!#_?3!wqF!s+/1Q8BO3S8GQ7MO3Q55O3S8HQ4nQ!t&+!#A|u!#W@;!#4]&1!#4]2!#8,'6O2f7!#8,&Q12f4!wO%!#85,7O2S8I!#wp,1Af4!$Kj,5Z!s@-!$KR$2Ef6!#W@$8J!#By%!t4%Af8!$L=%!#C/p!#8s$8>!$>f%2Q2Ffr!#Tg'!s2%8>Q1>Q2IQ!#3\$KfrQ1?f<f>fGfWfiO=!#8uj!s+$T!v1&3hQ3iO!$K^35\Q5^Q5_Q!$HS$5gQ!$Fo/gQ1?!#7V$L!#7C$!$F\&5mQ8LO!$5G$5nQ!$Dd$5rQ!$C>/!sd$pO2S8M!uf$:O1S8NO2Q!$C8&5vQ8M!sl'wQ!$A^$5yQ!$@o/!sl$tO2S8O!#8^-!s8$PO1S8QO2Q!$@u&5}Q8O!sx'~Q60Q61Q!$>E$63Q!$=//!s~$yO2S8R!s~/!s8$SO1O2Q!$=2&68Q8R!s{&69Q!$;m$6;Q!$;2/!su$}O2S8T!su/!s8$!%H_$!$;5&6@Q8T!su'AQ!$:H$6DQ!$9|/gQ1?p!$9|%8V!#xY1!s;$WO1S8XO2Q!$:,&6HQ8V!s~'IQ6Jg0204p+01EfNO2g020TS8Y!#`u$!s='3S8Zg0214S8[Q8!%;p$!sJ/FfOO3S8\Q8[Q8\O1!tq,!&+2&Q2Ep+01G!|w$O2S8]!#ad$8^!u+2GO2S8_O1S8`!$:x'PfOfNO4S8a!}s+8afNO2Q8^O!$A:,!sf$fPO3S8bg021MS8c!s=&HQ1!%wI$!$SH6tO1fR!$SH&Q5]!%X9$!%/y$!u4'f!#4@$S8d!$NR'2fS!%-n$!sL$!s:%3fT!$J[$3!vC$!uu-f3!ur&Q2@!%s?$!$Xe%5c!#`f%!$CM05fV!$CM$!y-%!v$%5fVfU!$Fs$!#6,$QfVO1fV!#3?$6!tB%!wB:P!wB+e!wB&fQ2IQ70O1S8g!t1+7fXfWO4S8h!w3,hfWO2Q8f!#5b%12V!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]pB012`!#ev0!wR$!t#$!w\&!%w3:!$'$/IO2S8iO1fQ!wl/P!wl5p+01J!u^+j!vi%!s;$fR!wr3p+01KfS!wu$p!$'7'!vS2K!ss+kQ2@Q6!|^$l!x%'2@Q6|O1S8m!x17p+01MfU!x4%T!x4,!s>&fT!x71UO1fUO!#fH&!%ea$!$C~'!te2O!te+n!x:&oQ2IQ6Y!t41OfWfVO4S8p!x:,p!yD$8o!#I~1!sa%S8q!#Iu/qO!$/#GT!$/#6TO!$/#8V!$/#IUO2S8rO1S8s!$,b-8s!$/#?WO2S8tO1S8u!$/&YYO2O1S8v!tC0v!$/#?[O2S8wO1S8x!$/#>!#A+6!#I~:>!#J/26c!s8':!s+$!$-#&6aO2S8yO3!#aL%!#J9P!s1%!#J,$f9Q!$'P$S8z!$+n2_f9!$+R6\Q10!#BR${f5Q7AO4S8|!#Jui7F!$&i'!#}m'!#Gl`!$&Y,6vO2S8}Q7N!$$K7!#LA$7X!#b7%S8~Q7U!$$YL!tT?7U!uH$!$&bm8}Q7FO3Q!$+kO!#N,;56O7S90!sg[!$$l;<O6S91!th]!$$4;=O6S92!#LvJ!#~K-8~!#gX-S93!#~4l!s+$N!s+$O!s+$P!#Ls/B012@!~vH12Q1Af8f1O2f!%dB%!s6$6!#:J&f3Q6tO2S94f5!#:6%f6!#:,0f:f;O2S95f3!$^m'3\f9!%#7%96Q11Q7cf?O!#M`,:O2S97fA!tB+7!#^~$!tB$9Q2Ef:!#@_&!#iDI!#MGT!#|'4!#_]/!#M_%x!#{^-8wO1S98Q7~!s9&F!#7G$!#{^+b!#{O&!s?$fcO3Q98!sN-8x!s0$Q1?fb!#<9+[fcfbO4f<!$c1$fffop+01@OC!#NHjO!#{-%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]fQf0fNfMfIfEfAf<f4O=i2a1e!sE$af0O1Q8[Q8bO1g021ip+01HfQ!#I,%l!s5,12fQ!s4$!x7$!sC+IfR!sC%R!s4$O!#E+08j!#?[$99!#<k1JO2S9:O1S9;!#D~'SfRfQO4S9<!#?j'9<!tJ$99O!#I3%!tB$JfSO2g022PS9=!t;-k!t;&>!$Z$$!s|%TfSfRO4S9?O2S9@!t#'?!u-$9>O2S9A!#@n0WO1O2S9BO1S9C!#=_&wQ9B!s>%D!#@tDP!#ck&9EQ!#@w-P!#@w9R!#cq89FQ41Q6!#>h$S9!%Es&6x!#@f?S!$\U9S9H!#@c;8rO1S9!#{`%9J!t%&9I!#@Z48tO1S9K!t-8L!#@KS!#{K$7tQ79O3S9!#@b?5QO3S9N!#@FF!#?|4!s+$7A!$Eb/9Q8{!#@1$]!#?od!zN$jS9O!$=&+6jO1S9PO2S9Q!#=Zf!%+v%[O2Q4nQ!$DSn8}!$B:$7KQ!$;c,!s}d51!#AU%9Q!#|f&4nQ8}!t0J!#?AD!#d}D!#>b<!#?H0!uC?!#cp$!v7+!#>9~!#>9/!#>0Dlf1f!%U$&[f9!#=_'7ef5!#P?&f3Q2Ef9!#W:$9R!$<M$Q!#=`$8IQ12f7!#dJ,97f@!#6|'!#=X$7Q2Ef8!#=X-f9!sl%!#=^~!#=^2!#=X$9K!#81%S!#=H+W!$#t&9TQ2Qf^!$9t'`f_O3S9Uf`!sP-9K!#8f%`f_f^O4S9VQ8u!sD$Q1?f<fGfKfXfbfkf{OB!#=Hli2b1l!xG$bf0O1Q12fS!#;O%Q6KQ9@Q9AQ9CQ!#9U=9EQ9FQ9GQ!#7o79JQ!#7#&!$XMY!#6}5!#PO&7@O3!#Pl28y!#PV,!$W7T7C!$W,I7D!$V{1!#Q1$!#808B!$Vl=!#P~e8}!~i0!#5ze7L!#Qr+J!s}nFQ7L!#OPR!#L|?I!#QCr7FQ7J!#SZ=8}!$6k'I!#SWK!$SsD!$RTD!$Q=,!#OO2!#8>wQ!s+$R!s+$!$N+6!~2P12f7f3O2Q7[Q7\Q7]Q7_Q7`Q7bQ7d!#8`%8!#8y$AQ1Af:Q7^!#NWX!#7}`!$KbAf0Q!#82$8u!#N_$!#8'+2@Q3X!$K0$`O1Q9Uf`Q8u!#81/!#7u'^Q9Vf<fCfKfPfT!#7|%G!#7|l!#7w+i2c1sn200112c01021112b!s'$!sS$ci2d3Hn!#N5$df0O1!sS3a1112!%Q+$c!#qp5EO2S9WQ2IQ6PO1S9XO2Q!%'G&6NQ9WO2O2!t,%U!s+$!$L520!$J/2!s+$W!sLHX!sL?!$L%+!s+$Y!sxHZ!sLH!$Ko2!tF9!#RI%!s+$^!s+$_!s+$`O5Q3oQ10g023QS9YQ10Q2EQ8!yS$f!#l4$!%~`+f0Q3sO2Q1^O3S9Zi2e1z!sn$e!|j&8!$W:%f0!sJ&[O1S9\Q1!&'e+f2!&f}$^O3g023oS9]f2f3O2S9^!#M=&_Q9]f!%HD%!s]'3!s5%!s|$`!sO'aQ9^!sI,4!&g2$^!&g'&g024Of2!v@$3S9bf0!vk00!vk+000i2f1b!uB$fi2g1!%tb$gS9c!uP&9\Q9a!~2-f!s+$gS9df!vP$!&$K6g!%?}%1S9eQ2Ffg!#lp$sQ5@!w-&!s;%Q9eO2S9f!ue'f1Q9fO3S9geQ9g!$8q7hO2S9h!#Su$i!#m}-9iO1S9j!#n$182Q83Q86Q!$6t78<Q8?!#@#&!#?}+!#>W$!#>L&g0253S9k!#:kT!%SF%sO2S9lQ7KQ4w!#JG&6S9m!#8~:!xF&3s!xc&ng025WS9o!xk'pf!{I%BS9q!s/$!#4YRKi2h9heq_ause!%\7$hg0264Q3sQ!wy+!xo,11Q9_Q9aQ9`Q9]!%aR$!t[%Q9bf1!ys=!yn%!yi'r!yi-_!yi7sf0Q!%{H'!yC0hO1Q9jO2S9t!yC+2Q9tO3S9ueS9vQ9u!yF045!y:%wO1S9x!y=-!s7$yO2S9z!%^h0!~X$l!#t32fl!#Z75fn!#t,;!$V0%!sT&7j!#Xu15M!#sWK!$Uk%!sp'oO2S9{!$>::!yz$|O1S9}!t/7!{IBQ!{DXm!{94~!{9C\!{9%:0Q!{4+:1!{4'!{1Y!z|%f3O4Q9]!%I{%!~~$g026ZS:2Q3s!s=&i!~'$7@S:3!zH&!te+2E!#81%S:4!#=R%eQ2L!zB-LQ!&,R%4f0O5i2i4Hm3!%'{$i!s+$TO4O!%g/$T!zs&fO1Q8!tX%7Z!s7/O6Q9ZeQ9ZQ9cQ9df0!#}-'fh!#T<$:5!#6/$!{?%9xQ9zQ41f4!tr&6!$9r$Q1^!s7&!&'L&1Zf6!s9&8!#_j1:9!{V6m!{V4m!{V7o!{V<!$Fb%!sT&88!{V28N!{VL!$F4%!sp'>O2S::!#bB3PO1S:;!s{7!#5bYL!y]/g028<Q3sQ1?Q:5Q9rQ9sf0!&-N$!#4>/iO1Q9yO2S:<!#4>'3Q:<O3S:=eS:>Q:=!#:^7jO2S:?O1O2S:@O1S:A!#4J+!s7%BO2S:CQ41f5!x8&DQ5GQ!xQ/7!zJ&!xN1E!xN6!#4W&S:F!xQ,n!xQ7p!#h78:GQ41!#4e&S:!%eL$^Q5M!xW27!$$C6S:I!xZ99!%2m/9}O2S:J!#52:uO2S:KO1S:L!#52~!#52-!%>V/!#W[$!#5B0!#5?A1!#5?&M!#5?'!#5<_!zc0f_!#5B$1\!&5n$!#59$!s4$Q!#5011\Q!#4~,13Q1QO1S:N!{2,:N!#5-1j2P!#K0$j!s+$T!sy32Efi!$G>$!#6$-Efh!'7U,6Q6vO1S:OO1S:PO2S:QO2!#4z/:6Q!#4>1!$T~4!#3{&S:R!zz,o!zz7q!zz:SQ41!#41&S:T!#3a&N!#4S2!#nr7:U!zz&!%Pz$:PO2!&9@+!s4$!%Q#$:Q!zO2!%Pq-:P!%Pq2!%Pn/!sb0124!$Uj=vO2S:VO1S:W!uF&X!sk'WO2S:Y!|M;xO2S:ZO1S:[!u]8\!xD$!|S3\Q10f1O2S:]!#^U+!|A?6oQ7K!$T5&!%H-6:OO1O3O3Q9l!#ZR+!#Y%?!z300!z3%2E!s3%!yh$!zx$!'3{$8f0fxO!%B4$!#Tn_i2k!%Bp%!{m%ki2l!s7&!#=t$li2m!s7&!u&%m!s+$!}S&O4O5!#>E'!#N_&!%f;%g!u%&!~z&^eQ:^!#>@'2@Q45O1S:_Q3sQ!#97$:AQ:CQ:DQ!#8&1:FQ:GQ:HQ!#6^+1Q7o!}2$TO1S:`O2Q9!&ED&:`O2S:a!y3,9}!s:$!#='2!z91!u%%tO2S:b!#9~%c!sw'bO2!#:--!sR&!z`$d!#:97e!#=4`!$P5-h!#=+'2@Q:?O1S:fQ:`!#=4/jO1Q!#<6$g!#=4'4Q:gO3S:heS:iQ:h!#JL09!#=$$jO1S:k!uO'wQ!s7%lO2S:mQ41!#B:'nQ5E!#=$/8!um8o!w|1RQ:SQ:TQ!#3`'!#A+$!wt$::Q!wi/:;!wiLuO2S:p!tg&q!wi'p!wi8wO2S:r!tz8s!#JCxlQ10!uX%!#</O:`!|3$!#<+n!y[0fK!#<2$:`Q:f!#<2':`!}=$9O1S:t!#;?2:`!#<:2RO1S:u!#<:,u!#<:1n2W!#J@$n!s+$T!~w52@Q9hO1!~u,p,6R_shadQ!%rR'iO2S:vf3O2S:wQ1AQ:vQ:_O2S:xQ3kQ:wO1S:yQ3pQ1^Q3qQ3rQ:_!sU%z!y,&{O2S:|Q9!tE'1A!y{$v!sE&}Q1Zf3!s3&~!#4T'0Q9!$2O$eS;0!sc'^!v0,!so$f!#\p$!sc%;1!#59-!vI&!s_:Q!'I`$!sU3S;2!vp&1^O2S;3Q:~f2O6Q:}f1O6!u-$w!s[$g028bS;4Q:v!u3$!#63A!$-M%7O1S;!#H$%;!$l=&;5!|=28;!|37;7!}{7!}K-:cQ:eQ41Q!#F%%S;!#=&&:L!$l#<wO2S;9O1S;!&Rr7;;!#6<fk!{e/S;<O4O6!y#0!xt$Q:_!v9&=!wa'!xiBQ:f!vI&!xg=;2Q;3Q;=f0!x61x!t0&4!{9%Q3sQ!tg%g029C!$3}$!%wH&Q1>Q1VQ9=Q1Yg02:bS;!'LI$0O2S;?g02;BS;!yO%0!sS%O4S;AQ;AO3Q2>Q;?Q;AQ4K!s/$!sN&g02;b!'W{-Q13Q7qO1S;BO4!sS2Q1eQ1P!s=4g02=?!sj03]!sK7>\!t71!sp8@9!'YY/;C!%17K6!s/4!s%$7QO1S;DO1!s$IS;EO4S;F!uq4i!tW$UO1!v56jQ!vL$2<Q;?!#Cj$!s$/Q5@!wB%O2!wO-g02AV!ub1GO3eO6S;Hg02C<!sB,!x;&3S;!&D|$!%rE$>O2S;J!#k#-!sN$P!#B=&;K!$Du&WQ1kO2S;L!s7$!#pL$Wg02D!#XF$g02FA!sv$O!$?H'W!%aE&g02Gg!sC&O2S;MO2S;NO2S;O!~%'!#7M&!t2$Pf5O2S;QO2f0Q;JQ;Og02IG!#T9&!#jK-87!#jB%;R!#@K/nO1Q;RO2S;S!#@K'8Q;SO3S;TeS;UQ;T!#@K0HO1O2S;VO1S;W!#@K+!s7%XO2S;YQ41f:!~8&ZQ97!#@K/<!#5B/S;[!s/'\!#6?29}!sj&]Q:J!#6//:L!#6/7^!#O2%t!#O2&;_!sZ&!s;%!#O24v!#O28;`!sp$IQ:KO1S;!'G`$S;b!#7g&a!$@G4!#6Q$c!#6Q7d!#W>8!x8%yO2S;e!u`&f!t0'e!#B07{O2S;g!ur8h!#O$1zO2S;iO1S;!#gJ$S;!#E@&;jO2S;l!#8n:|O2S;mO1S;n!uC8o!#~@%!#CG2!#Ny-!$:bO!#fvB4n!$+i-!$Rp83!%RHL!${K%!sx'S;p!$&'G>!$%/&!$PZ&0O!#va%2Q1^f!{z$q!vH+!$#t&>!$8=$2Ff|O!$uE+|O1fHO!#OX$!#E;d!#<Z/Q!}h%;WQ;YQ;ZQ!|d2;]Q;^Q;_Q;`Q;bQ!zX8;fQ;hQ;kQ;o!xVY;p!wP+!v{E!t1$0Q!vZ1f!&y]0;m!#4k$f<O!#F`$!vSrO4!x4&8O2S;reQ;r!#5{/oO1Q!#51$s!#5{'9Q;sO3S;teQ;t!#5x/8:!#5x$u!#y#-;u!#4,$1f;Q3sf2O3Q;[!#]%>:W!#@=$:Y!#5P0[!~\6!#5M%w!#j}3w!#5J6yO!$h\=:ZO1S;!$g0/;v!#5D5iO1S;w!#dP6!#5A=|O2S;!#Be%!t&&x!#5>7!#J4&!tq6@Q8UO1S;y!tq0yO2S;z!$h~=@O2S;{O1S;|!u'6!%;n<!s%-!$OY89Q!&+P$!s:-!%L:$!wP$79!sB+!%o{'7@Q7vO!$i-X8{f5!$>J+S;}!$>~4_f8!$i-57E!s=/!$>~Gy!$;b`5!#`0+7NQ4xO3S;~!$<df4wQ9O!$@JM!%5}<~!sd]SQ56!sd\6lQ!$g>G!$@V?X!#;_1!tXX!x1A4!t1$!&mA'<0Q!$hDL!#<U%!$TE$G!%6%$<!t|'!$?s~!%fa[5E!#vY'2Ef6f7!$|Y$lQ!&h@$!#>8+8O2S<2f!&/W%7cf=O2S<!&F^'^f9O2S<4!$h'$2f9!%G}-!%Ff%8O2fB!#4m'!$@P$8Q!$R4&S<5!#4N1!s+I!$@RT!%dv>@!%Rj';|!%6w+IQ;{O1S<6!%dv1@!#@n&<6!#=R0{!#K?%<7!sP-;|Q1>fI!t5&?f>f?fBfKfTfdfzf~O!#=k$!#=}jl!s+$!#jX/!s+$T!wF,!#9n$nO2S<8!xO%9!$?l'i2o2G!%bO$o!$=^BQ;HQ!#PH$;JQ!#Nu%AQ;PQ:tO2Q1k!#Ni+!sJ$KQ;N!sJ&!tP%oO2Q4I!sQ-!sH%1Q;LQ;M!sQ0sO2S<:Q9}!sT-LQ;Mg02J2!#Wu0!$oj%1!#Pr$KRg02LMS<;!#Rn&2S<<Q12Q!s8+g02MlO2S<!{A$>!#RT+!sH+!'-]%^O3S<!$pT%<>Q<?!tq0xO2S<@Q:[!tq,<>!sQ$<Q<=!sT,;xQ;n!sJ&!{4%f0!sJ,!#Bi,!yV'<7O2S<AO!#Bl&IQ<AO3S<BeQ<B!&3|:AO2S<C!ue%D!#B{-<DO1S<E!$<|141fM!#@:,fM!#@90fO!#@16!#yO2@Q8_O1S<F!#A+-<F!#A+12@Q8iO1S<G!#Cd;p+01H!#Cg2!s;&O!$kR6J!#Cm>!t<%H!#Az-<H!#Cm1!&IJ%!#CeF!%0w-M!%0w&<I!uj0I!#c{2n!#Ci<6~O1S<J!tm0J!$+221!#CON!%]K4!#AB$!#At'6ff4Q6d!%\z^!#Q~D!&#%'!%]L_!#<eD!%+l+!%]v/!%\KpS<KQ!%Z^1p!&:o$Q12Q71!$zB'8g!#8z1P!#8z&8g!s8-7!se%f[fdftp+01O!%Zyk!#8U;!u2$A!zx&@!$:l$<L!#~;$1JO2!#4&2AO1Q<EO2S<M!#4&'JQ<MO3S<NeQ<N!#Op0!$w$$<O!#3s/OO1!#3p4N!#3p-N!#3p1P!#3pH!#5A,H!#<a$P!}80P!#3|49:O1S<Q!#3|?I!#3|6I!#3|9K!#3|;9;!~,/9!%[a26}!#3tWN!#3t'R!ub0R!#3t2e!vb8[Q6_!%9]Q!&A#&!&@t&Q4SQ!%\M$!$gbO_!$gP>A!#O&/!%9>,!#OU,;}!%],m7L!#Nl+4pQ7NO3S<S!#JzI!%]AE!$dtD4|!%ZC$<TQ4ng02NgS<UQ!#LW%l!ug$BO2O3S<V!#Laar!#6@ApQ!%]K'3]O2S<!'#/'!tA\y!#P<H!#SVA9O!vJ&<SQ4p!&=}b!%`KH!$jG'O7S<X!u8aUQ4nQ<T!u,4!s[?<1!s[$V!#PG~!#PG&!$zT&!$hpA!#p2%2Ef5f6O2S<Y!%KZ'8d!#91,!s9$f6Q1VO2Q3rf5!{$%!#GQ$2Q12f8!'X|&<3Q1lf7!#:%$!%9r$f!%OM%1Q;r!sR%!$iQ$!t8&!'+#$!'+w-;!'+6$<!%`=%<5Q3rf;!tB&!#AZ/!s+I!${-[f0Q6yfZQ6x!#Oo/6\!#Oo&[!#8z%QO1Q1>g02OJ!#zK/6]!sD$Q1?f?f@fKf\fefifu!#:w$!$zjj!#P%F!#L6%p!#aw$Q;|O!#Kj$!#P#'p2X!&3|$pi2q2X!#P3$q!$g9B!$hSBi2r3_H!ss%ri2s2G!$$s$s!s_'11!t#9i2t3_H!s3%t!#Qa>!$hg'U!#R/C!$-f@;6Q!$,~I;8Q;;Q!#mgA!#3F?1!#^00!$BlD2f0f0!{c$!#mj$3kQ1AQ:rfAO2O1!$B^f!s+$!#q70!$,^$:{!#32'!}e%Q3q!#Rv+jO2S<\f4O2S<]Q3!$2}$PgS<^O2f0!~-$!sV&<\Q:fO2S<!$/P$Q<^!$Ds$012e!wau!s%%!$<I3!#?{${f1Q6dO4S<`!wwJ!${e$YQ!#=_$55!'<Y&7K!%5o,5O3S<a!xCH!s+$!#7v%Q!#770!#5j%!$I|$<bQ3r!$o$$!#5r$!&,J$<c!$HM&!#5/-f0Q;:fAQ:r!#w8y!tn+:wQ:zO2Q:xO3Q8!$nq$AQ<]Q3rQ:ff4!t|%!yL4;Q!xi,!$;x&tf5O2S<!$F>&!sP%!$aK&<e!sR$S<f!$532!$<:&<\!sP&gQ!$;K+!$;|B!$9}%<h!$6;E1f3O6Q<gf2!$6;$!{L&S<iQ;4Q<\f4Q3sQ!$FY$:kQ:mQ:nQ!$EX1!&?J$!t8$7m!#IC/7o!#Kw;!$[`'!#Kt'fp!#u[6r!#Kn;!$[b%!sT&7!%E:59|O1S<j!#KvH:qQ:sQ:XQ:\!$;_sO4O6!wn&<i!$EY%!w|'3rQ1ZQ:t!w>&kQ!w~,!xW;3rf0Q:8!$AKJ3r!$AK9Q;3Q<hf4O6Q<k!xp+!zj%S<lg02R@!{%$Q3sO3!u9,l!u9&!$cN&!#6+&m!%yU$S<mQ3sQ9qf2!$j]%sQ<mO2!sW+3rQ4I!#kC$n!sP&3!sP,nO2g02R`S<!%En$!|v-!t5%qO2f;O2S<p!$Ga/!}C1<p!}C47o!s]%q!}C0!~9$pQ<q!v>'!#7`$f!~@1<:f=!$]3%Q!tf23rQ:Lf?O2S<r!t_>1AQ:p!sM%s!ti1<r!t_5sQ<r!t_24!tA0;:fA!t_'!%#N&!~X+t!u21f!uw&2@Q8SO1S<ufCO2S<v!tF3f0Q<v!tE1!yo02Ef!$Js$S<w!t10!sg%2E!$R%&<!#~{$S<y!u\%<e!uT0x!zL,!t402<Q;>g02S:S<z!#:L$!s-&O2S<{!#;1$!s-$4KQ10f6!s-&2Q!+ik'!#T{$1!$|P$Sdg02TSS<|f0f1g02UBS<}!$AJ$UlS<~!s1%VVS=!x?%4O2S=1Q!s4&!'dt'=2O3g02W@Q!$|h&=3O3S=4Q!si$Q!sz$Q=1Q=3O3!s4'2!s4$O3S=5g02WjS=6Q!'aB+2XF!t2$^!#_y&Q1AQ2EQ3rg02Y7S=7g02YTS=8g02Z1S=9f1O:Q2;Q;>Q;>!u/%ZR!|:$[:!vB&!uk$[b!tM$8g02\HS=:!t5:Q=7Q=8Q=9Q<|f0Q=4O<Q!sSL5O<O4i2u3lm!'bw$u!'cY$O7i2v7fv_lis!'c%$vi2w8hyp!s8,w!yM&2EQ1Af5f!$OC+AQ<tQ<wO2O3S=;eQ=;!#<l%!sQ%6f2O2S=!$?>$S==!z@9!$o+$!|p12E!$Q>%!sa&>O2Q!#<c2f6!sv2f0!#=4$=?Q!sW$!t0'Q1A!%:P%!t71S=@!sx2!#>c2f7!sO&A!{f$!sV3Q=<!sW0=A!t4$=?!sM+!$4Z-y!$D#2!+O9$!zm$BO!#cz&CQ=BO3S=CeS=DQ=C!#c}/;i!sU%EO1S=!$r$&1wQ=E!s>%GQ41fE!vR&!$qZ%fE!#cz1!#op6S=I!$S'5!$?_&~O2S=JO1S=K!t&&L!su&=K!#d$4<C!$Wo%!t13M!#d$+!'Gs&S=N!#?5'!s>&!#d'7B!$D<8=O!#q+%<CO1S=P!$B-$=Q!tl'PO!%]]>C!%]]:=R!$6&=p!%;p%=S!v&&!#{2&=S!$606p!&+v$!v/8U!#qK&zO1S=V!u4&!$I1&=V!u42<!uV'XO2S=Y!sr1Z!zB$!#K+7!#JtS55!#Ji-<a!#J|$!#Jfe<b!%9{$AQ<cf1!$k{+!#JT0f@Q<^fD!#JSy3qQ==!wU$g02]5S=[Q=<Q3sQ!|}%=FQ=GQ=HQ!{x2=LQ=MQ=NQ=OQ=QQ!y98=TQ=UQ=WQ=Z!$ZIt=\O3O6!#5s%!#5n&!#Is$Q=[!s8$Q!sJ&<yQ=[f6!s8-1AQ<xQ=]O2f0O!wx%TQ3rQ:[fB!s:%!sI$@!s4$4O6i2x2E!#Yv$xi2y2q!s2%y!#Wz$i2z1x!&g,012z000i2{2E!#YT${i2|2q!s2%|!&g_6!sX%!tY$x!t_%!s+${!s2-!s>%{Q<_!u+-:|g02]VQ1^Q:{g02^5Q:z!$a,D!#TbQ!$4C;!#ns'9N!#nRG!#{S%!#nE'a!$>e/=^!$>e36d!sH/f5!sC']!s_1_!%gweQ7KQ!$>8L!$=D;6iO7S=`!$=G\4tO7S=a!#iz_;~!$<df;pQ4z!$<7P!#Yy%1!#5{-!#jeg!%TQIY!%Fo$2E!%I|$O3Q6rQ5FQ12Q<Y!%IG$1Q6s!$;[$2Q1^Q3r!#j~$!#i3E!#hyB!%{I5;:!$:1';c!&ej-w!$$&&;c!$9~0!$vs$=bO1S=c!sP&fAQ;:f=fCfLfTf\!&JBk!#8Z0!#`up!$v7B!ycC9OQ9l!#<UA!$c}%!#8L$d!$uek!#XK2!#V:+1AQ:yQ:|O2Q3kQ:xO1O3S=eeQ=e!#\T-g02^VQ!$t#'2@Q8!+'n%!tz&fO!$e+$!$f7&=!%Nl'!$t`%=fO2S=gQ=f!+MO'2Q=fQ1^!sO+=gQ1!'h1%!$u=/4Ff7!#BA'!#N#$_8Q3rQ;5f8O2S=h!#;m$!#B6%h!#C--!sh%8;f:!#C'7Q41f9!u9&iQ<4!#Gp/!$r{7=j!#Gp28>!sg&kQ::!$V20!sh9l!#_X%s!#GL'm!sZ&!s;%!#_[4u!#GF9n!tN$!+Zf$S=o!sZ&8Q!#G>4:V!#G29p!#G28<@!vr/<@!$V+7z!vr;Q<!&@`$S=!%$8&<uO!$uo;{O2O1S=r!sY&!vj$t!tt1uQ!#F}G!$'GVYQ7K!&_A+!#8iH!&7@%!s['!#8VN!#8%1!#GZ$!%vh&1f2O2f3!vn-!#k:4!#qB$;gQ=rO2O1f=!s8+fE!s7$A!%#f%B!#37c!#x2%i2}3z!+4=%}i2~3H!s3&~!s+$!#xL10Q2=Q2!#Xb%Q2=O2!$sJ%2=f1f0O4g02_i!#zS&3g02aG!$G[0!%]%%6!$Ny&AQ!$uwJG!$uG;=vO2S=w!#Kf$!s}&f2g02bfS=x!,K_&!t8$;EO2S=yO!%=P&!sE'O!sb,=wf3!so/3Q=xf!+\j$!s_1!+_:'!%ed&<8Q;5!&rY&!sb$4Q=x!&T1%<!&3l'!t1$5!t1/6Q=x!'}y%!t115!t1'!sP'7Q=x!&Sf%!sP1!&Sz1!}z%rO2S=zQ8>!&s{&!sj$8Q=xf7!v3'=z!'98&!$?[%Af9Q=x!'|p%!t319O!%R%$dES={!xF1Q4QQ6bQ;AQ;F!#Y1/u!#Y11:!,?j$1O2S=|O!#Y1&?Q=|O3S=}eQ=}g02edS=~g02fOS>0!t&%O2S>!$y1'3!'Ej$>2O2S>3g02fg!&a[%>!$i\$lg02gLQ4QQ1^Q;3Q6bQ>!$?_&>2O2O<S>4!#Z?/:V!tc$>5!$?>->5O1S>6O2Q41fA!#65,!#g7$!#9G,C!#6+6!#9D1;j!sh%;l!#6o/;!$I';Ff{!#qp3{!#9;6}!$K^>;!vI$7!#qx->7!#9=4=JO!'YfL!#Xo'AO2S>8!#9G->8!#YC:C!#9J;2@Q8WO1S>9!tt09!#9O;p+01DO2S>:!u'9!#CWe!$:L$!yC$!#C_A>3!%ee'>;!s/$!#CWe!#88%hQ5@Q24Q;?O1S><Q25Q;?Q;GQ4QO3O2S>=Q5@Q!s?/6b!s?%>O:g02gng02iKS>?!#:9%;AO3g02ihS>@!s9-Q!sG,FO3Q!sB,FO3O4S>A!~40vO1Q>6O2S>!#d,+@Q>BO3S>CeQ>CQ3uQ=b!|Y+=cO!$Hl3D!yK%6<!|V0F!y87!$He1;y!|V&z!|V1|!|V=~!|V4~O!#c68A!|Y<<6!z[/<6!z[28!$U1XD!$H;&>D!|T0D!|T2!sZ/F!&6/&!|\<6PO1S>E!|\0E!#bs2F!u#7!$Q78!&k}%<F!$Q7+`!$Q71G!$Q7'`!s8-<!s0%fRf[fk!u2$!$Q7~!$Q71fv!$>y$!$Q17fwO1!zW$S>F!{'+AQ>FO3S>GeQ>G!#8n0Z!#8n$H!#8n/!$[o$!#bL/HQ=I!zp0!#b^F!y'2E!y'+!$[6/>!$[63]!xq7=WQ=Zg02jES>J!xU'!%z?'Q2D!#NJ$1S>K!#F$&P!vO%Q2DQ3q!#h}&O2Q=X!#fi%!%yJ$jfS>L!sE%Q5@g02kMg02l3O2S>M!#=3%2DO2eS>N!$dN$=YQ1lQ=!|&'Q=6g02lYS>OQ<G!#J4$>PeQ>PQ>JQ8!#;g%8[Q9nO1S>Q!tn&8!,LL$EQ3sQ3qQ8k!um&!uz$!s3%S>R!ty,Q>L!s>%Q>MQ=deS>S!+6`+^Q>RO2Q1lQ>R!sn'=6Q>O!wI0L!|r/S>TeQ>TQ>JQ!+nX&>UQ8[Q:MO!%9u'?!tr&1\Q3q!sN'O2Q1]!tg,S>VQ>L!%gu%>MQ4AeO3S>WQ11Q4>!v`$]!s^&S>X!te'!tA'YeS>ZQ>Y!vJ$g!xE%!x2+6x!x20!&O@%!vB%!&OM&>[!vB1!s>$Q!wr'!v;&!+p1%>[!wz,Q>OQ7f!sj&\eQ>\Q>J!~D&S!#6Y&8[Q:0O1S>]!z#'!sF$T!#zz+!v7$!s<,!#6e$!#6y+!s:'S>^!tu1!sE/Q!z#+3\!z#$_!u30^!u3&^!t+'!u3%!sh%U!t/+`eQ>`!u:$!#?9/VO2!#uX%Q!z:+9K!z:09K!z:-!s3&S>a!u#1!s>$Q!z32a!ti&a!z31!tP1X!tP+S>beQ>bQ>Jfb!ta1fc!t`/fc!t_,!s2&S>c!t^0!s=$!t]3c!t]&c!t]0f!$3Y%>deQ>d!&8jN!s%4!&T=:!%'W%!'uf3!s%877O1O1S>e!#OU'>fO1S>gO1S>hO1S>iO1S>j!#7C$k!s}&>eO2S>l!$\,$!%+t3!#P~47s!#P^,>m!ss%nQ>k!%,@+!&F+$;!s+$<!sW%2S>o!t?'jO2!t:27t!sB'hO2S>pO3S>q!sH:gO2O3S>r!sE38@!u7J!s%e!ul$!s$Y2!+`F%!uK+!&I0%S>sO!&I91!y&<!u~%iO2S>t!uj+!vN<f!vN%u!sE3!%2U37tQ8yO3Q7u!ta'v!$b25!$b4@!#rf%4Q7B!'ze9>O2S>wf9!s5&BO2O4f6!sI0@O2S>xfB!%2N0!'z~==O2S>yf8!s5&A!sz$5!%3L5!s[/?O2S>zf:!sM-7Q7D!%3cI!s=99!+5oJ5!$KJ,!&Z8$l!+6~+9PO1S>{!|4$!'vM,O8!#rMC!td:~!#rHIx!td34m!'u0,C!&_/$>|O!''K$7F!tif!vOJ8G!vO<;D!t\%I!t\N7S!#w+_6k!$h|,xQ7RO3S>!&_4J!$h|Cg02n=S>~!tfU!$-Y%U!$i@$?0Q4nQ7H!tf+!saFH!$ib&EO2S?1O3S?2!$y//!$glb!t5%XQ4|O3S?3Q4nQ?2!#zlJ!u7N=vO!&T|&!&U{g!$n_$!%kY'!sraI!sr0S?4!suaF!tiQ!$~|[!,,l'!#3MC4nQ!$nte!#\fA!+#3'>|!#\f+!%Sf9DO!$ofn>}Q4x!',2iN!x'P!$oig?0!u0hU!$,af<0!wy;E!wy0!#5eV!$qr$!~^+S?5!sVA?!&^B,8GQ6k!#9H+!++P5!s$9!$rou!&],/i305__x13pB0130i31!s5$4!s5$1i32!s5$5!s5$2i33!s5$6!s5$3i34!s5$!t[$34i35!s5$!td$3!,/Z$!&oYL!s%=9p!#N9%3!#N9'fBO2S?6f>!#N%,:!#Uc%f:!#RQ'fB!'-^$!sJ+!sq'Q94Q1AQ?6f?!sD-7a!sh&9Q2E!+,S$!$u`+J!#]`+S?7!#rM'f<Q1VO2f!#`z&AfDQ;EO2!#r8$Q12Q95Q1AfE!#;I%!#rj+FQ=v!$Z@$!tD&F!%>|$?9Q!s%%!#P=$3\!t&&fD!$v\&11Q6BfOO2Q1lf@!#_U%FfGO2fF!sG$!sc+1^!%G|%fB!$vm3A!$vm0G!+|f'2fHf!-;W&!%Hp+DO2fVO!'+4/fDQ2Ef!#^n'?:fF!+/a/GfH!t&$Q?:fIO!+/Q`!s+e!$xNZ!&cW33!st$31!s+$2!s+$3!s+$4!s+$5!sP$!&u4-p+01]!%J['!$L|0]O2S?;O1S?!,o%$Q3qQ2@Q!s9%!$GW$!#ZW+]!#[5&!$[f$!#^n']!wI+!$/Z$Q;CQ1ZQ!sf'1ZQ!s?'!#[6'!sq+?<!#xr/?;!#xr$!sM-!sp%!#iD$>ffQ=xfaO1fbQ?=!uP&?f6f9fBfSfTfUfVfXf\fcfdfgfhfqfuf}p+01Bp+01Tp+01Xp+01\OXpB212B!'P|0!uI'\!uI+?!#ZD1\!#za$f!'Tx'faQ=x!,[t&AQ??fe!z'%ei363H20pB2136i373H19!s3$7i383H18!s3$8i393H17!s3$9i3:3H16!s3$:i3;3H15!s3$;i3<3H14!s3$<i3=3H13!s3$=i3>3H12!s3$>i3?3H11!s3$?i3@3H1!tP%@i3A2H!tO%Ai3B2H!tN%Bi3C2H!tM%Ci3D2H!tL%Di3E2H!tK%Ei3F2H!tJ%Fi3G2H!tI%Gi3H2H!tH%Hi3I2H!tG%Ii3J2H!tF%!#l+$!#l\w!s+$T!x0,:dQ:W!#5S$!#5u'=x!+{M+:df@!wb&!sa$!,@a$Ui3K1YpB013K!$~P'!%#Q9i3L1X!sQ$L!$~$Agi3M3Hin!sS$Mi3N1k!s1$Ni3O1f!s1$OQ!$&&?!$@6$=~Q>1Q>3Q>4!$@Bk!#zIu>=Q>>O:Q>A!$t5/!#xG1!#~l%;r!#xG/!%z:$!#xG@!$tR%Q9{!#ol/!%z2%!#xG7r!#xG3r!$%w6t!#xD<!&_u/<!&_u2!%y~%!#xDNfw!#3^'!$<8/?@!#xA9fy!#x>@!&He%!s_&:[!tq3j!#x6Hfz!sj%;j!#x3';w!$I=-z!#x0&;w!s5';jfzfFfOf_fy!#x#~!#x#2j!#x#>kO1Q:lO2S?!%W3+5Q?AO3S?BeQ?!%W308!$mN$?C!#x#-?C!#x#4iQ=j!#x#0kQ=lQ=mQ=nQ=oQ!$Af:!x5+x!xf+!#~%/?!#~%:fz!xf>=qQ=uQ>J!xM'!#rg+=rQ!#rg-!$As%O2Q=s!#nd0!s@$!#r\'=tQ1lQ=s!#rT0!&#W%S?EeQ?EQ>J!tl,}!tl/!#p>+!sF+~!ue+FQ!#pP-?!$'j&Q1Z!s3'S?G!tj1!s>$!#nq1?GO2Q1lQ?!$i>&!#w]/<L!#wS&?HeQ?HQ>UQ>VQ>WQ>XQ!#v5'2IQ!$2R'!vQ,9X!vQ09X!#v:,!s3&S?I!#rB1X!#v:4?!,l&%?I!vd12IQ6z!tD&S?JeQ?J!#v?+G!#4Q&!#v71H!#v77H!#v75!s:'S?KO!#v75!sE%Q!#v$0?K!ty&K!#v$6!%Pn&S?LeQ?LQ>JQ!%QH%!xW,8l!xE08l!xE-!s3&S?M!t_1!s>$!xE3M!tX&M!xE18m!sj&NeQ?NQ>JfV!tP1fW!tO/fW!tN,!s2&S?O!tM0!s=$!tL3!#L2$Q?O!tL0fX!sh&PeQ?P!#PJY!#uX@>tQ!#tQ5>nQ!#oh,!#s}$>oQ>p!#o|+uQ!#pg+!#pe7>rQ>v!#oLQ!s+$7Df7Q>x!';9$!s8$>wf@!%RI/!#of&7Af6Q7B!#o+;!#nz$!$cS-!#nx37Cf@!sT'z!t51!#nn~!#nnG!#m$+I!#nk~!#nk0!#^w$!#nk:7!'wv&8}!#nc~!#ncK1o!v?%J!t\O!&$O`4|!$i/O!%XSD!#nP\6k!#nP%Q!#kW1!saE7XQ!#nE$RQ4nQ!,,a'!uFE!#jsbJ!#l^l8}!#kgf7O!{wD!#k=g!'l><B!#jco;~Q7N!#jch4p!#jc~!#jc9!'[Qg6k!#jc~hfC!#jcF!#j6CR!#j6/4|!#j6Q!#j2~!'H9&30!s+$1!s+$2!s+$!%2|$!#iH`!#iB6@O2S?S!#hv/!#iB'9!#E\'f@!#g{%!#iB:S!#j+/7c!sh&8Q2Ef;!s`%Q!#i/'<Z!'Ia$2!$[{$;E!#hX$!#Nq'C!#hZ%TQ!s%%!#hZ'!'r'$fA!#hZ-<f!#FN$f>!#P0%CfDO2!,Nm$!sc&64Q12f@!#hS3?!#hS0D!#hS,E!'\_$!#hS/BO2!'mm$!#hS,B!t@$!#L^'U!tJ$E!t3%?8!v9$U!#j6$!#hM~!#hM7!#hA~3p!#h56Q!#h5$6yQ3qQ6!%,~%!#L-'Q!#gf9Q!v\+!#I\%1Z!sc+1ZQ!s<-!sn26xQ!%cD/6^Q1>fZQ;C!%c;-!#gC0WfXf[!%cI%q!%cK%p+01Lp+01PO!%,Z$!#g<,8e!,7c$;!$z}%=y!s<%fYO!#b$+!,va$!,vV$!,vK$!,v@$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#e3~!#e3-<_!uw/<]!up+24O<i3P3HmupB213Pi3Q3Hrb!s3$Qi3R3Ha!s@%Ri3S5!'Cz'3SO4O4Q3`eg02na!#d5,1Wp,2HAp,7R_grant!|w%Q1!-D60>{!$?'&S?W!&}r$!sE,o!s@'X!#kS$Q?X!,z>t!+dg9!%1s+6d!#M7,=^f5Q!%17$S?Y!#LOB!%0#D!%/`D!+SyE!#<n<!&Gr/!#>}?!+nU41!$3{%?WO2!,,:'!s9&XO2S?Z!%bX%S?[!#J]'!#<Jc!&DVR1Q6qf5O2S?\Q!,L@$7O2S?]!s@$sf9O2S?^!#8O14!#{x&2f4!#8N%4Q!z='?X!+->$S?_!#89?!%0,O!s+$Af0Q5K!,wG8foQ1e!,wD%n!%/X_K!|1~1Q!{Z~!{Zg4~Q!-$IR?[Q?ZO!'gO-1Q5T!%7u3!{9~!{92?\Q?]Q!zs$f;!zb&!-#b-?_!}6$!zt%1P!#?xA!zeZ[!ze~!ze%O9Q3aeO!#wc$ii3T3HcspB013!%wpC!sY$Ui3U2W!$2c$U!%w<Bi3V2W!$3F$V!sREW2W!$4%$W!sREX2W!$4d$X!%xhGn!sxEY2W!#JO$Y!%y<B!u~'Z2HR!sX$Z!t+Bt!sLH!%zbI!sL$ji3[2P!#LI$[!#|eD\2P!uR%\!t+Ci3]2Hc!sR$!'eQ$0o").
Qed.

Lemma ac_slot_shad : forall c i st a n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  shad (p_abeg SB c i) <= a -> a + n <= shad (p_abeg SB c i) + ClassSize c / 8 -> disjoint_from W a n.
Proof.
  intros c i st a n Hc Hn H1 H2. pose proof (slot_geo c i st Hc Hn) as (S1 & S2 & S3 & S4 & S5).
  pose proof (abeg_mod8 c i Hc) as M1. pose proof (geo_prb Σ m HA) as (P1 & P2 & P3).
  pose proof (geo_grant Σ m HA (l_PRB L) 0x2000011000 ltac:(unfold startup_grants; left; reflexivity)) as (G1 & _ & G3 & _).
  assert (M2 : ClassSize c mod 8 = 0) by (apply (mod8_of _ 32 ltac:(lia) S5); exists 4; reflexivity).
  assert (E : shad (p_abeg SB c i + ClassSize c) = shad (p_abeg SB c i) + ClassSize c / 8).
  { unfold shad. apply Z.mod_divide in M1, M2; try (clear; lia). destruct M1 as [q1 E1]. destruct M2 as [q2 E2].
    rewrite E1, E2. replace (q1 * 8 + q2 * 8) with ((q1 + q2) * 8) by ring. rewrite !Z.div_mul by lia. lia. }
  apply (R_shad (p_abeg SB c i) (p_abeg SB c i + ClassSize c)); [exact M1 | rewrite Z.add_mod, M1, M2 by lia; reflexivity | | | exact H1 | rewrite E; exact H2 | |].
  - unfold rb in S1. lia.
  - pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold l_ACEIL, rtA_sp0, sp_window_hi, STACK_WIN, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - intros f k Hin. destruct (sep_frame Σ m HA f k Hin) as (X & Y & _).
    pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha. unfold apart, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
  - pose proof (geo_apart Σ m HA 0 5 _ _ ltac:(lia) eq_refl eq_refl) as Ha. cbn [fst snd] in Ha. unfold apart, rb, kUserCap in *.
    assert (c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia. lia.
Qed.

Lemma av_pchunk : forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk_avoid W SB c i st.
Proof.
  intros c i st Hc Hn. unfold pchunk_avoid. pose proof (slot_geo c i st Hc Hn) as (S1 & S2 & S3 & S4 & S5).
  assert (Hfit : forall n, st = CkAlloc n \/ st = CkQuar n -> rz_size n + n <= ClassSize c /\ 0 <= n).
  { intros n Hs. pose proof (geo_wf Σ m HA) as (_ & HR & _). destruct HR as (HR & _).
    pose proof (HR c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10 & _).
    pose proof (proj1 (Forall_forall _ _) W10 _ (nth_error_In _ _ Hn)) as X. destruct Hs as [->| ->]; cbv beta iota in X; lia. }
  pose proof (abeg_mod8 c i Hc) as M1. apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1].
  apply Z.mod_divide in S5; [|lia]. destruct S5 as [s1 E4].
  assert (ES : ClassSize c / 8 = 4 * s1) by (rewrite E4; replace (s1 * 32) with ((4 * s1) * 8) by ring; apply Z.div_mul; lia).
  assert (EA : shad (p_abeg SB c i) = a0 + SHB) by (unfold shad; rewrite E1, Z.div_mul by lia; reflexivity).
  destruct st as [|n|n|].
  - apply (ac_slot_shad c i CkIdle); [exact Hc | exact Hn | lia | lia].
  - destruct (Hfit n (or_introl eq_refl)) as (F1 & F2). destruct (slot_room c n Hc F2 F1) as (R1 & R2). pose proof (rz_facts n) as (R3 & R4).
    pose proof (ushadow_len n F2) as U. rewrite length_app, Nat2Z.inj_add, farun_len, U.
    apply Z.mod_divide in R3; [|lia]. destruct R3 as [r1 E2]. set (u0 := (n + 7) / 8). assert (E3 : ru8 n = u0 * 8) by (unfold ru8, u0; ring).
    assert (ER : rz_size n / 8 = 2 * r1) by (rewrite E2; replace (r1 * 16) with ((2 * r1) * 8) by ring; apply Z.div_mul; lia).
    assert (EU : ru8 n / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
    split; [apply (ac_slot c i (CkAlloc n)); [exact Hc | exact Hn | lia | lia | intros n' E; injection E as <-; unfold p_ubeg; lia]|].
    split; [intros Hr; apply (ac_slot c i (CkAlloc n)); [exact Hc | exact Hn | lia | lia | intros n' E; injection E as <-; unfold p_ubeg; lia]|].
    split; [apply (ac_slot_shad c i (CkAlloc n)); [exact Hc | exact Hn | lia | rewrite ER, EU, ES, EA; lia]|].
    assert (EB : shad (p_abeg SB c i + rz_size n + ru8 n) = a0 + 2 * r1 + u0 + SHB).
    { unfold shad. rewrite E1, E2, E3. replace (a0 * 8 + r1 * 16 + u0 * 8) with ((a0 + 2 * r1 + u0) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
    assert (EC : (ClassSize c - rz_size n - ru8 n) / 8 = 4 * s1 - 2 * r1 - u0).
    { rewrite E4, E2, E3. replace (s1 * 32 - r1 * 16 - u0 * 8) with ((4 * s1 - 2 * r1 - u0) * 8) by ring. apply Z.div_mul. lia. }
    apply (ac_slot_shad c i (CkAlloc n)); [exact Hc | exact Hn | rewrite EB, EA; lia | rewrite EB, EC, ES, EA; lia].
  - destruct (Hfit n (or_intror eq_refl)) as (F1 & F2). destruct (slot_room c n Hc F2 F1) as (R1 & R2). pose proof (rz_facts n) as (R3 & R4).
    rewrite !length_app, !Nat2Z.inj_add, !farun_len, fdrun_len.
    apply Z.mod_divide in R3; [|lia]. destruct R3 as [r1 E2]. set (u0 := (n + 7) / 8). assert (E3 : ru8 n = u0 * 8) by (unfold ru8, u0; ring).
    assert (ER : rz_size n / 8 = 2 * r1) by (rewrite E2; replace (r1 * 16) with ((2 * r1) * 8) by ring; apply Z.div_mul; lia).
    assert (EU : ru8 n / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
    assert (EC : (ClassSize c - rz_size n - ru8 n) / 8 = 4 * s1 - 2 * r1 - u0).
    { rewrite E4, E2, E3. replace (s1 * 32 - r1 * 16 - u0 * 8) with ((4 * s1 - 2 * r1 - u0) * 8) by ring. apply Z.div_mul. lia. }
    split; [apply (ac_slot c i (CkQuar n)); [exact Hc | exact Hn | lia | lia | intros n' E; discriminate E]|].
    split; [intros Hr; apply (ac_slot c i (CkQuar n)); [exact Hc | exact Hn | lia | lia | intros n' E; discriminate E]|].
    apply (ac_slot_shad c i (CkQuar n)); [exact Hc | exact Hn | lia | rewrite ER, EU, EC, ES, EA; lia].
  - apply (ac_slot_shad c i CkBatch); [exact Hc | exact Hn | lia | lia].
Qed.

Lemma ac_map_shad : forall k s a n, nth_error (sec Σ) k = Some s ->
  shad (s_mb s) <= a -> a + n <= shad (s_mb s) + smsz (s_n s) / 8 -> disjoint_from W a n.
Proof.
  ltac2:(KReplay.run1z (kr_t_ArtSS ()) [] "#$t6p%1p%2p%3p%4p'2g011mS10g030;S11g0000S12Q12g00:=S13g00jnQ11O1g00kPQ11g031Zp,2ΣO1f3O3g00lNQ11f2O2!s4$0iS14g01ICS15g0335S16f3O1O!sJ$Q14g008^S17f3!s7%7Q15Q16f4O!t6$1LWS18g034QS19g035mS1:!sD'01ES1;g009XS1<Q!s%$g001cS1=O1O1S1>O1S1?O1S1@O2O2O2g037H!u%$p,1mp,2HAf6f5f2O6g000NS1AQ1AQ14Q!t#$2HS1BQ!t&'!s%7B!s%1!tF$O1S1C!s/%!s$7S1DQ1:f5O1!uy$!s2&Q1;!t7@!s%P!ui$E!t;%F!tD'G!s/'H!tX,I!ti3J!s3/KO!w[$Ag02C<S1Lg005gS1M!xb&Q16!u0%9!uF'1S1NO3!sX%gnS1O!sI+Ng02@9Q!sb+O1S1P!ujLB!s/4!s5+!s8%=!u>1!s$ES1QO4!xY$3!{J&WS1RQ1N!tb$HO1S1SO2g00;7S1TO3!wo$7!u#IB!t^@S1Ug038eS1V!vU+O2Q1N!z`%!w9&!zD'!yA$6!yA-6O1Q!w_+Q1LQ!wU06!wU+6!t:%W!wU$Q!wP%!sD$WQ1PQ!ut0Q1R!s=$SO2Q!ub/UQ!tq%6!tq'W!to'g01CAS1Xp,1Wf6f5O3f0!u$08!u$-8!u$@9!u$+9!u$%Y!u$/!sD$Y!u$9Y!u$=9!u$'Y!vq0!tI2:!tI+:!tI%Z!tI/!sD$Z!tI9Z!tI=:!tI'Z!tG'!vD%:f9!vD%!tS2<!tS+<!s`$!|L%0V:S1[Q1TQ16f=!sw%!tO/!s;$!tS/A!tV'!s@&!sx$!zD%2S1\g00T[!}41]!sz$g00^3S1^!se$\g02D\S1_!x&$g02FAS1`!tQ+O2Q!sO'!{o$IO1S1a!sR'GgS1b!sR-!w>-!vn$>!te+>!tO%c!vz9c!vz=>!vz'c!vz1>f=O3pB1000f0Q!vV+?!vV7@!vV<@!to+@!vV'dQ!vE&!uo'dQ!v;&Q!v6%@!v61dQ!v-&Q!v%%@!v%4!tX-A!tX<A!tX+A!tX'e!tX3e!tX2A!tX1e!tX2A!tX,!wY,B!t6+B!wY%f!wY9f!wY=B!wY'f!wY1BfA!wY/!um-C!um<D!t]+D!um'g!um3g!um2D!um1g!um2D!um2!t9'E!t9+E!t9'h!t93h!t92E!t91h!t92!sE&!v~/F!t4+F!v~%i!v~9i!v~=F!v~'i!v~1FfE!v~/!uN'G!t@+G!s_'!uK1!sL$H!sL+H!ut'j!uc2H!uc1j!uc2H!uc0!t%-I!t%+I!t%'k!t%2I!t%1k!t%2!sE+!vd'J!sy+J!vd%l!vd9l!vd=J!v''l!vd1JfI!vd/!u>-K!tC+K!sb'!u;0K!u;1!sZ$L!sZ+L!sZ'!uP0L!uP3M!sW+M!uP%m!uP9m!uP=M!t8'm!z;3N!t'+N!t'%n!t'9n!t'=N!t''n!vS/NfM!#:h$!t5$P!t5+PO1O1!t29!sF$Q!tU%o!t>=Q!t>'o!uA+!si1R!si%p!si=R!si'p!u#,RfQ!u#%!ss1T!t~%!sp;U!sp'9!s4-g03:CS1qQ16fV!sd$g01OBS1r!s8,!xa&T!s8&!s5,SO2S1s!s4'RQ16fX!sX&O2!zD%!s+%g02_8S1t!tJ&W!ul%uQ1@!ss,u!s1,@O2S1v!s4'8!s\&Y!s\%w!sF&x!t11Q1r!sN&X!sN%y!u00yO2S1zQ!t|0!sT$Z!sT%{!u+811MS1|g01PSS1}O1g010mS1~Q!s3&W5S20Q12!s3%SS21!s3'[CS22g01XUS23!s;'Y@S24g01Y_S25Q25g01Z?S26g01[gS27Q12g01\RS28!xG$TO2S29g022jS2:Q!s<&SO2O4g01^?S2;O7g01alQ!t3&Q26O2S2<g01bNS2=f0f2g01c@S2>g00nNS2?g01cZS2@O2S2Ag01df!t;%f1O3S2BO4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!#@-&SO2S2Cf0i237__arith!sG$3S2Di246__sat4!s9$4i25!s6%5!s6$5i26!s6%6!s6$6fBg027@!tg$2!{N'Sg017?S2Ef0!xr%2FO3i271zpB012!#L;$GO1S2GQ2>Q12Q2EQ2GQ!#S2%4S2HO5!#=Q/!{F$@!|>+qQ1uQ1S!ya$6fW!{c4W!{c%!{X1Y!{X8Q1tQ1y!t'&zQ!{40{!t`&!z}4w!t>0wO2S2I!zq6[!zq$2J!tE8!u1$Z!uN+!u1'ZO1O2S2K!tX-!u4$\!sP&!sm22D!wn%!wd%!wZ%i28!wj%7!s6$8f2Q!vo2u!vk/!#Ya$214S2L!sJ%f0!sA$S2MO1S2N!#5e-f2f1!s`&g023oS2Of2f3!td'S2PQ2Of!#Y[%!sZ'!#YY%!sy$Q!u/'QQ2Of3f4!sa'g024Of2f1f0O3f1n20010!s#$12!s-%0pB0000i291b!y_$9i2:1a!s1$:S2R!zC&2NQ2P!vC+129!s+$:S2Sf0!xv+@Q1|!~{$Q!#3'%Q!~~&Q!~y+253!}d,4Q!~g$Q26Q22!s=97!tK$!~Y%!{[$Tg01oMS2UQ29O4Q2;O7O6S2VQ2<Q!~P%Q2!vx$!~I$d:f0!vF$2@O3dQ2BO4S2W!~9%!~,%!}|'!vu%@!vo&Xg025W!wE'Yf0!~&'Zf2O4Q2O!sQ$!um$O2Q2RQ!u~$2JQ1@Q2Zf3!sJ+2JO2g02R`S2[!~-16f]O1Q2FO3!}v'!s>%7!|4$7!sG'!{[%]!{[%\O!u}%g02PgS2]O!sV%!sY%!sV&@O2Q!s@%8Q2\!vT&^O2O3f!tM1_!tM&Q!th3!t@$a!t@%_!tpAaO1Q2_!td&Q!t_4a!t_4_!#4>&3f4!tA3cO1!ta&g023QS2`!xk$Ef5!u<&a!sX-!tS&f0!sc&e!t~%b!tZ8!#61'c!s>$S2d!t[$b!t[+!uW&!t@+!u,%S2e!t@5Q2Ef6!sE&ff0!ur92f!sH&g!s?%2c!t4-1|g02:bS2hg02S:S2i!{_&!s-%O2S2j!|R%2jO1g01P3S2kQ12f6Q!s-%2!|w$2O1O3O3!|{$!|k%Sdg02TSS2lf0f1g02UBS2m!#49$UlS2n!s1%VVS2o!uJ$=O2S2pQ!s4&!#_`%2S2q!wJ$W!#9y$!u?$rO3S2sQ!si$Q!sz$Q2pQ2rO3!s4'q!s4$O3S2tg02WjS2u!}A-2XF!ss$TQ1;!t5$!vi%g01M4S2vg02Y7S2wg02YTS2xg02Z1S2yf1O:!v$$hQ2h!u4%ZR!{g$[:!vL&!up$[b!tR$xg02\HS2z!t:7Q2vQ2wQ2xQ2yQ2lf0Q2sO<Q!sSLtO<O4i2;3lm!#>J$;!#3]$O7i2<7fv_lis!#>T$<i2=8hyp!s8,=!y\&2EQ17f5!#8>$@!yI%2aQ2eO2O3S2{eQ2{g021M!sS,6f2O2S2|!wO&}!zQ,2d!z0-Ef7!sx&!}#0Ef3!s=,S2~O2S30!{W3|!sz,!|a$!|3$31Q!sP3f6!sO/Q17f7f3!t<&S3!s:$31Q2~!|a3!#4$-3!sa+!s]$f0!|$/rQ16fe!#?:%S33!#=Y+e!#?d6g!#?d7S34Q!#H<'f!~v$3!#3I%36!sf&35O2Q!#H44h!sT%!vh%!s|38!#H4+g!sN%9!tv&:!s|'9O2S3;!#@D5i!sW%<!t}8=!v<$!s%%!#</0g01V9S3>!#GB$VWS3?!vm$O2f1Q!s2%3O2O4S3@!#<R&!#<9?g01_eS3A!wO$A!s7%]\S3BQ!~l'3CQ!s4&!~l+3DO3S3E!s>'B!s>+FO3Q2UQ!su-Q3CQ!s=$3DO3!#=5%Q2<Q!#<b6i2>4__x1!xj$>i2?4__x2!s4$?i2@4__x!y-%@!v=-!z9-0f!tS$G!#sq'7!#>&$f1!yh%112>!s+$?!s+$@!{>$f6f:O3!#=d$!#Ck4!|@&!|;&3H!s-$g02]5S3I!s=$Q33Q34Q36Q38Q3:Q3=Q2Z!so5S3JO3O6Q2gQ3If6!s_$!s8%18Q2}!}H%3I!}0$!sA,7Q2fQ3H!{{$6i2A1H!st$A!yZ&d!yZ%Kf0O6Q16fdO1f4O6i2B2E!vV%Bi2C2q!s2%Cf1f0O2i2D1x!#C~/112D000i2E2E!wC%Ei2F2q!s2%F!s]%!sX9G2M!vT%G!tg%i2H2M!x=%!ty+!wh%5!wX$!#Rp%yO2!#6U$!#x\$XO1O1!}&$!#JA$O2O3S3LeQ3Lp,6R_shad!#E&'7!s0+wO2S3MfXfWf2!#4g%1R!sG$!#KP+!w}$N!s8$!#S0%3O!#6h'2Q2M!#5N/1T!yj-R!#?4%R!#Ki+!s^&T!#6,1!s]4Q1T!#>G+!sU/>!sU%O2Q3Of1O6Q3Nf2O6Q1RQ3M!ys'8b!uY,Q1@!#Lz&!u3$PQ2I!#K{/2J!#4I7Q!#Li-SO2S3RQ2K!#6,2\!#6,9SQ1t!t$'S3T!sZ&2J!#5y-2^!s\3U!#5e+\!zX%V!tJ&W!#5e&V!#7Y2!sT$^!sT%X!tZ8Y!u@&!#FJ&S3Z!#8S+]!#8S$!#O'0_O!#O'6S3[!}P8!s+$8i2I!#O4$8!s6$IO4O6Q3PQ3QQ3RQ3SQ3TQ3UQ3WQ3YQ3ZQ3!#GI$!#LL1!#7#$1O2!#LN+1X1S3\!#LQU9Q2:Q3C!#62%S3]g01_CS3^Q25!#7{AQ29g01]5S3_!sh,O8!#6v:!#6n$!uF$[!zx+4!#XQ$!va,12>!#O@$_O1fOO2!sb$3!vn;!vd%g02J2!$&m0!#m&%A!#s[$KRg02LMS3`!#th&2S3aQ14Q!s8+g02MlO2S3bO2S3c!|u,!sH+Q1;Q1EO!#S8&S3dO2Q1AQ3cQ3d!u@$7Q16f[O1!{%&]O2f0Q3c!sK$aQ3b!sN0!yU$!zV$_!zV%e!sZ&!v%%f0!sZ-!{V'b!sP%!#I[$!{S'f!zY23K!zU6!{D&cO!#YT2c!#@n6eO!#YT:!t'&!tJ'K!tJ08Q!#@~%!tJ52b!tF/2!w'$g!tE0!#@c%!u,8fO!#YP2f!x2%h!}K3h!}K8Q1!#@v9Q!#@N,!|MW3EQ3_g02Ng!s4$F!#V1&;Q1JO1S3iO2!#?v'S3jQ!|e'3j!|6C!#?v$!#?n34Q3GQ2vf2Q!t&$!v0%7!#ZB$S3kQ2vf3!sA&!|a/!#?v0g02OJ!#}]-Q37!v[&fPO4!}%G!{-,bO1!zB$S3l!z}$ei2J2_H!u0$Ji2K2X!uH%Ki2L2X!#>'$L!#>'6!#[]'12A!sF?212AfU!#;Z&!#=s&Y!#=s$xO!vF'17fYfX!#I_$!#;^$fTQ15Q3MO1!#@X$2Q10g012L!#OI$Q10O2g02;!#EE$0!tR$4g02_i!vG'3g02aG!$7_1!#]|$6!#3s$!t_$!$3XO!$$U$3mO1!s$9S3nO2S3of!#o2&!uQ$2g02bfS3pf!#mu%!tE%QO2S3qO!#gD&!sE'O!sb,3of3!so/3Q3pf2!sj$!s_1!#RB$!#tI0^O1Q3XO2f4!z8+4Q3pf3!tR%!sG$O2O2!#yB$3of5!t9/6Q3p!$9f%!t915O!#u$+!sP$7Q3p!$3u%!sP1!$41%!ta$3lf8!tU+8Q3pf7!tU'b!tU/17f9Q3p!$2k%!sv19!sX%r!#Z2&Q3g!#6J09!#6J<f!#6J&3h!#6>2h!#AE'rO2S3s!#6D3!s}%Q3;!#6<0<!t<:37!#6<-37O!#@m6j!yD%t!#6E<i!#6E3iO!#@g5k!#6B7g02jES3uQ3t!sk%2LQ2XO1S3v!#_4/k!tU%wQ!#Wu$1@!uP$!#E/$O!#<@$!#E<&x!#MG%!t+&fS3y!sC%Q2>g02kMg02l3O2S3z!#oU&@O2eS3{!$'y+TQ3!~R$[Q3x!t2'2ug02lYS3|!tb&l!~{%!tC$}eQ3}Q3uQ16fm!v/'!u:,6fnO1!u20!s9'!u6+!s7-S3~!u:,Q3y!sB,Q!ts2~!ts&~!ts,Q3|Q16fo!sr'40eQ40!ti$!u+$pO!#yP'!#l;&Q1SQ1TO3O1S41!w=0q!w=$42!u1'SQ18Q4!#tg%!u,$!s3&S43!u%1!s>$Q3zQ2CeS44!u+/43!u+%43!sn'!u+&!tA$r!tn+S45eQ45!vt&s!u+'!tq,6ft!vt,S!vt&t!sN&!vt+!s7'S46!vt4!sB%Q!tn26!tn&6!tn26fu!sr+7eQ47!#<1,!s%-2kQ1}g01Q?S48g01QkS49!#WD$T;S4:!s1&dS4;!sX$!wl$<g01RTS4=!sD%S=S4>Q!s%1g01S\S4?!#7h%4@!s,%!$5T$3Q!t2$Q!t,$Q4<Q!sp$Q4!t'$BO3!s?4?O2O3O3O3g01UMS4CO!u0&Q48!sr1!tt%;Q1FO1O2S4D!si'A!tF5DQ!t;/!sP+>Q!u,$!t@&Q!t;$!#Ak%!#fs'}O1Q3>Q12!s+1?Q12f5O2f4!#q6&O4f!sJ77O2f7!sJ-!s2-O4f!t&'!s:&f3!s627!sl&6O2O4O4O4!#CHB!#C_:VQ!#LTG3D!#\['g01aI!tZ$T!#]+&!wc$!s3&3mO2S4E!#Cx'O8!#Cw+!#E3V!#]p$F!t9'>O2O3S4FQ3_!sB'!s?%CO2S4G!#ER&QO2S4HO3S4I!#^H&!tTe!t,+3n!ug%_Q3F!t,g4EQ!#vR-!srBg02n=S4J!#HxYQ4G!#aS'!tc@IQ!#R2/!uYD3]!sH+!tk]!vo+S4K!tnBF!tn2O8!s$,!#JvLi2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$PQ!#6K8Y!#8<$f!#9z'@!~l$7!#7r,!#Bm$3!#Dn$7f6!zl$!#?w%7f7!yt$!sC%!sp$9!$$d%!#EY%f4!sw$9!sW+9!sf$f4!sj%[Q1T!#EH$!sV'6f7O2!#DT-f9O!#3?$!#@i/!s+>!#MR1!s+$M!s+$N!s+$O!s+$P!#`O%9Q1:fw!#8;$L!#BI%PQ18Q!s4'3pfLO1fM!s7$6fwO1f<fCfGfOfVfgO=!#N9$!#HB/vO!#U~&vO1O1O2fL!uF+LQ3p!$>B$!sP&O2O2ei2Q3H1!#Y0$Qi2R3H1!xq%Ri2S3H1!y+%Si2T2H9!s2$Ti2U2H!#OA$Ui2V2H!$,D$Vi2W2H!#O_$Wi2X2H!#Oq$Xi2Y2H!#P'$Yi2Z2H!#P=$Zi2[2H!t-%[!#Nh$!s+$!#PI/i2\!#^B$!tJ%\i2]7!s6$!tg&]!#PI&^1Y!s1$^!#Ot&1!#P<9i2_1X!s1$_!#PG'1!sQ3i2`2a!t0%`i2a3Hin!sY$ai2b2k'!s2$bi2c1f!s1$c!#_}A3uQ3X!#Dk13e!#Fs0e!#Fs-!s3%S4M!#@i0!s>$!#D[14M!#@e%M!#D[1!xu$`!#FK+4NeQ4N!#BU%a!#FK6b!#FK4b!#FK2!s7'S4O!#BU3b!#FK64O!tn&O!#FK3c!sr+PeQ4P!vE$K!#D<12b!#D8/!#[a%!t]%!s3&S4Q!tY1!s>$!#D+2Q!tU&Q!#D+035!sj&ReQ4R!v<&g!#Ek6h!#Ek4h!#Ek+3r!v,4h!#E\03sQ1[Q3r!#ET3i!#ET'SeQ4S!#5~,!#\nS!#9F9!#8qB!#>{'4H!#=E%!#8|+S4T!#:M+T!#\xY!#T2$!#u\%!#W:$!#74$0!x:%!sF%k!#Vl$!#Vi%!sF$1O!#]3?Q1PQ3wQ!#Q>$fJ!#\}&!#5j/jO1Q3tO2Q1P!t+%3q!s=&O2O2e!sX$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!uj%X!s+$Y!s+$!#l$$!#4j;!s+$\!s+$]O<i2d1E!s3$d!s+$!#tL$!#^9'e2M!va%e!#^,Bi2f2H!#3~$f!#5C'1!sR;g2G!#=;$gi2h2G!#=U$h!t221!s^5i2G!#s$$i!#5|1!sR6j2G!u2%j!sREk2G!#`e$k!sRC!#7D<!sr'l2H!#7=$l!u~?!#7j$m2H!tr%mi2n2H!tR%ni2o2Hk!s2$oi2p1!su%p!s+$:i2q1s!s1$qi2r1!sM%ro").
Qed.

Lemma av_schunk : forall k s, nth_error (sec Σ) k = Some s -> schunk_avoid W s.
Proof.
  intros k s Hk. unfold schunk_avoid. destruct (map_geo k s Hk) as (Hn & (G1 & G2 & G3 & G4 & G5) & Hf & M2 & Hroom).
  assert (M1 : s_mb s mod 8 = 0) by (apply (mod8_of _ 4096 ltac:(lia) G2); exists 512; reflexivity).
  apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1]. apply Z.mod_divide in M2; [|lia]. destruct M2 as [q E2].
  set (u0 := (s_n s + 7) / 8). assert (E3 : ru8 (s_n s) = u0 * 8) by (unfold ru8, u0; ring).
  assert (Hu0 : 0 <= u0) by (apply Z.div_pos; lia).
  assert (EA : shad (s_mb s) = a0 + SHB) by (unfold shad; rewrite E1, Z.div_mul by lia; reflexivity).
  assert (EM : smsz (s_n s) / 8 = 512 * q) by (rewrite E2; replace (q * 4096) with ((512 * q) * 8) by ring; apply Z.div_mul; lia).
  assert (EU : ru8 (s_n s) / 8 = u0) by (rewrite E3; apply Z.div_mul; lia).
  assert (Eb : shad (s_mb s + 4096 + 2048) = a0 + 768 + SHB).
  { unfold shad. rewrite E1. replace (a0 * 8 + 4096 + 2048) with ((a0 + 768) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
  assert (Ec : shad (s_mb s + 4096 + 2048 + ru8 (s_n s)) = a0 + 768 + u0 + SHB).
  { unfold shad. rewrite E1, E3. replace (a0 * 8 + 4096 + 2048 + u0 * 8) with ((a0 + 768 + u0) * 8) by ring. rewrite Z.div_mul by lia. reflexivity. }
  assert (Ed : (smsz (s_n s) - 4096 - 2048 - ru8 (s_n s)) / 8 = 512 * q - 768 - u0).
  { rewrite E2, E3. replace (q * 4096 - 4096 - 2048 - u0 * 8) with ((512 * q - 768 - u0) * 8) by ring. apply Z.div_mul. lia. }
  unfold s_ubeg in *.
  split; [apply (R_secmap k s); [exact Hk | lia | lia | intros _; unfold s_ubeg; lia]|].
  split; [apply (R_secmap k s); [exact Hk | lia | lia | intros _; unfold s_ubeg; lia]|].
  split; [apply (R_secmap k s); [exact Hk | lia | destruct (s_quar s); lia | intros Hq; rewrite Hq; unfold s_ubeg; lia]|].
  split; [apply (ac_map_shad k s); [exact Hk | lia | rewrite EM, EA; change ((4096 + 2048) / 8) with 768; lia]|].
  split; [apply (ac_map_shad k s); [exact Hk | rewrite Eb, EA; lia |]|].
  - destruct (s_quar s); [rewrite fdrun_len, EU | rewrite (ushadow_len (s_n s) ltac:(lia)), EU]; rewrite Eb, EM, EA; lia.
  - apply (ac_map_shad k s); [exact Hk | rewrite Ec, EA; lia | rewrite Ec, Ed, EM, EA; lia].
Qed.

Lemma av_static_shad : Forall (fun r => disjoint_from W (shad (fst r)) (shad (snd r - 1) + 1 - shad (fst r))) CS_ACC.
Proof.
  apply Forall_forall. intros r Hr.
  assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x6265f8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & _ & _ & G5).
  pose proof (rta_sp0_range Σ m HA) as SPR.
  apply (R_shad 0x10000 SEGTOP_A); [reflexivity | reflexivity | lia | unfold rtA_sp0, l_ACEIL, SEGTOP_A, STACK_WIN in *; lia | | | |].
  - unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
  - (* the bound as the quotient it is (no bare shadow index: a relocation pass would move it as an address) *)
    unfold shad, SEGTOP_A. remember (0x627000 / 8) as q eqn:Eq.
    assert (E : 8 * q = 0x627000) by (subst q; reflexivity).
    assert ((snd r - 1) / 8 < q) by (apply Z.div_lt_upper_bound; lia). lia.
  - intros f k Hin. destruct (sep_frame Σ m HA f k Hin) as (X & Y & _). unfold SEGTOP_A in *. lia.
  - unfold SEGTOP_A in *. lia.
Qed.

Lemma av_fs_cls : forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fs_cls_avoid W (l_FSB L) (Z.of_nat k) (fs_of Σ k).
Proof.
  intros k Hk. pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (F0 & F2 & F4 & HFr & _).
  assert (Hwf : flags_ok (Z.of_nat k) (fss_flags (fs_of Σ k))) by (destruct Hk as [ -> | [ -> | -> ] ]; [exact (proj1 F0) | exact (proj1 F2) | exact (proj1 F4)]).
  destruct Hwf as [Hlen _].
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
  assert (HFB : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0x9000 -> disjoint_from W a n).
  { intros a n H1 H2. apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (sep_frame Σ m HA f k' Hin) as (X & _). left. lia. }
  unfold fs_cls_avoid. split; [apply HFB; destruct Hc as [ -> | [ -> | -> ] ]; lia|]. split.
  - apply HFB; [unfold fl_base, flags_off; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia|].
    rewrite Hlen. unfold fl_base, flags_off, NF. destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia.
  - intros p Hp Hfl.

    assert (Hap : forall f k', In (f, k') (frames Σ) ->
              frame_addr (l_FSB L) (Z.of_nat k) p + fsz (Z.of_nat k) <= f \/ f + fs_size k' <= frame_addr (l_FSB L) (Z.of_nat k) p).
    { intros f k' Hin. destruct (proj1 (Forall_forall _ _) HFr (f, k') Hin) as (Hk' & p' & Hp' & Hf & Hb). cbn [fst snd] in *.
      rewrite fs_size_fsz, Hf.
      assert (Hne : Z.of_nat k <> Z.of_nat k' \/ p <> p').
      { destruct (Z.eq_dec (Z.of_nat k) (Z.of_nat k')) as [E|E]; [right|left; exact E]. intros ->. apply Nat2Z.inj in E. subst k'.
        rewrite (nth_indep_Z _ _ 0 1) in Hb by (apply Nat2Z.inj_lt; rewrite Hlen, Z2Nat.id by lia; lia). congruence. }
      assert (Hc' : Z.of_nat k' = 0 \/ Z.of_nat k' = 2 \/ Z.of_nat k' = 1) by (destruct Hk' as [ -> | [ -> | -> ] ]; cbn; lia).
      exact (frame_apart _ _ _ _ _ Hc Hc' Hp Hp' Hne). }
    pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2.
    split.
    + apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (Hap f k' Hin) as [X|X]; [left; exact X | right; lia].
    + assert (M1 : frame_addr (l_FSB L) (Z.of_nat k) p mod 8 = 0).
      { unfold frame_addr, fsz. apply (mod8_of _ 64 ltac:(lia)); [|exists 8; reflexivity].
        apply Z.mod_divide in G2; [|lia]. apply Z.mod_divide; [lia|]. destruct G2 as [q Hq]. rewrite Hq.
        destruct Hc as [E|[E|E]]; rewrite E; cbn; [exists (q * 64 + 576 + p) | exists (q * 64 + 576 + 2 * 2 ^ 14 + 4 * p) | exists (q * 64 + 576 + 1 * 2 ^ 14 + 2 * p)]; lia. }
      assert (M2 : fsz (Z.of_nat k) mod 8 = 0) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; reflexivity).
      apply Z.mod_divide in M1; [|lia]. destruct M1 as [a0 E1]. apply Z.mod_divide in M2; [|lia]. destruct M2 as [b0 E2].
      apply (R_shadf (frame_addr (l_FSB L) (Z.of_nat k) p) (frame_addr (l_FSB L) (Z.of_nat k) p + fsz (Z.of_nat k)));
        [rewrite E1; apply Z.mod_mul; lia | rewrite E1, E2, <- Z.mul_add_distr_r; apply Z.mod_mul; lia | lia | | lia | | exact Hap].
      * pose proof (rta_sp0 Σ m HA) as ((X1 & X2) & _). unfold l_ACEIL, rtA_sp0, sp_window_hi, STACK_WIN in *. lia.
      * unfold shad. rewrite E1, E2, <- Z.mul_add_distr_r, !Z.div_mul by lia. lia.
Qed.

Lemma av_fs : fs_avoid W Σ.
Proof.
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (G1 & _).
  unfold fs_avoid. split.
  { apply R_fsb; [lia | lia|]. intros f k' Hin. destruct (sep_frame Σ m HA f k' Hin) as (X & _). left. lia. }
  split; [exact (av_fs_cls 0%nat ltac:(lia))|]. split; [exact (av_fs_cls 2%nat ltac:(lia))|]. split; [exact (av_fs_cls 1%nat ltac:(lia))|].
  split; [apply ac_lits; vm_compute; reflexivity|]. split; [apply ac_DTV; lia|]. split; [apply ac_T; lia|].

  pose proof (geo_wf Σ m HA) as (_ & _ & _ & _ & _ & HF & _). destruct HF as (_ & _ & _ & HFr & HND & _).
  apply Forall_forall. intros [f k] Hin. cbn [fst snd].
  destruct (proj1 (Forall_forall _ _) HFr (f, k) Hin) as (Hk & p & Hp & Hf & _). cbn [fst snd] in *.
  assert (Hc : Z.of_nat k = 0 \/ Z.of_nat k = 2 \/ Z.of_nat k = 1) by (destruct Hk as [ -> | [ -> | -> ] ]; cbn; lia).
  pose proof (frame_addr_range (l_FSB L) (Z.of_nat k) p Hc Hp) as (R1 & R2). unfold kFakeStackSize in R2. rewrite fs_size_fsz, Hf.
  assert (Hfz : 8 <= fsz (Z.of_nat k)) by (unfold fsz; destruct Hc as [ -> | [ -> | -> ] ]; cbn; lia).
  apply R_fsb; [lia | lia|]. intros f' k' Hin'.
  destruct (proj1 (Forall_forall _ _) HFr (f', k') Hin') as (Hk' & p' & Hp' & Hf' & _). cbn [fst snd] in *.
  assert (Hc' : Z.of_nat k' = 0 \/ Z.of_nat k' = 2 \/ Z.of_nat k' = 1) by (destruct Hk' as [ -> | [ -> | -> ] ]; cbn; lia).
  rewrite fs_size_fsz, Hf'.
  destruct (Z.eq_dec (Z.of_nat k) (Z.of_nat k')) as [Ek|Ek]; [destruct (Z.eq_dec p p') as [Ep|Ep]|].
  - right. rewrite <- Ek, <- Ep. lia.
  - destruct (frame_apart (l_FSB L) _ _ _ _ Hc Hc' Hp Hp' (or_intror Ep)) as [X|X]; [left | right]; rewrite <- Ek in *; lia.
  - destruct (frame_apart (l_FSB L) _ _ _ _ Hc Hc' Hp Hp' (or_introl Ek)) as [X|X]; [left | right]; lia.
Qed.

Theorem art_avoid_ss_gen : art_avoid_ss W Σ.
Proof.
  split; [exact (av_consts Σ m W HA R_img R_grant)|].
  split; [exact av_reg|]. split; [exact av_pchunk|]. split; [exact av_schunk|].
  split; [exact (av_sec Σ m W HA R_img R_grant)|]. split; [exact (av_quar Σ m W HA R_img R_grant R_prb)|].
  split; [exact (av_dep Σ m W HA R_img R_grant)|]. split; [exact av_fs|]. split; [exact (av_ia W R_img)|].
  exact av_static_shad.
Qed.

End CompSS.

(* ---- a write set in the real stack or in its shadow avoids every other ART component ---- *)

Definition far (L : layoutA) (W : list ivl) : Prop :=
  Forall (fun iv => (l_ACEIL L <= fst iv /\ snd iv <= 2 ^ 47) \/ (shad (l_ACEIL L) <= fst iv /\ snd iv <= K_HIGH_SHADOW_hi)) W.

Lemma far_dsj : forall L W a n, far L W -> 2 * SHB <= l_ACEIL L ->
  a + n <= shad (l_ACEIL L) \/ (K_HIGH_SHADOW_hi <= a /\ a + n <= l_ACEIL L) -> disjoint_from W a n.
Proof.
  intros L W a n HF HS H. induction HF as [|[lo hi] W' Hiv HF' IH]; cbn [disjoint_from]; [exact I|].
  split; [|exact IH]. cbn [fst snd] in Hiv.
  assert (shad (l_ACEIL L) <= l_ACEIL L) by (unfold shad, SHB in *; Z.div_mod_to_equations; lia).
  destruct H as [H|[H1 H2]]; destruct Hiv as [[I1 I2]|[I1 I2]]; [left; lia | left; lia | left; lia | right; lia].
Qed.

Theorem art_avoid_far : forall Σ m W, ART_A Σ m -> far (lay Σ) W -> art_avoid_ss W Σ.
Proof.
  intros Σ m W HA HF.
  assert (HS : 2 * SHB <= l_ACEIL (lay Σ))
    by (pose proof (rta_sp0 Σ m HA) as ((X1 & _) & _); unfold l_ACEIL, rtA_sp0, sp_window_lo, STACK_WIN, SHB in *; lia).
  assert (G : forall b gn a n, grant_ok (lay Σ) b gn -> b <= a -> a + n <= b + gn -> disjoint_from W a n).
  { intros b gn a n (_ & _ & G3 & G4 & _) H1 H2. apply (far_dsj _ _ _ _ HF HS).
    destruct G4 as [G4|G4]; [left; unfold shad, K_LOW_SHADOW_lo, SHB in *; Z.div_mod_to_equations; lia | right; lia]. }
  assert (Sh : forall hi a n, hi <= l_ACEIL (lay Σ) -> a + n <= shad hi -> disjoint_from W a n).
  { intros hi a n H1 H2. apply (far_dsj _ _ _ _ HF HS). left.
    assert (shad hi <= shad (l_ACEIL (lay Σ))) by (unfold shad; apply Z.add_le_mono_r, Z.div_le_mono; lia). lia. }
  apply (art_avoid_ss_gen Σ m W HA).
  - intros a n H1 H2 _. apply (far_dsj _ _ _ _ HF HS). left. unfold shad, SEGTOP_A, SHB in *. Z.div_mod_to_equations. lia.
  - intros b gn a n Hin _ _ H1 H2. exact (G b gn a n (geo_grant Σ m HA b gn Hin) H1 H2).
  - intros lo hi a n _ _ _ Hhi _ H2 _ _. exact (Sh hi a n Hhi H2).
  - intros lo hi a n _ _ _ Hhi _ H2 _. exact (Sh hi a n Hhi H2).
  - intros a n H1 H2 _.
    exact (G (l_PRB (lay Σ)) 0x2000011000 a n (geo_grant Σ m HA _ _ ltac:(unfold startup_grants; left; reflexivity)) H1 H2).
  - intros k0 s0 a n Hk H1 H2 _. destruct (map_geo Σ m HA k0 s0 Hk) as (_ & G0 & _). exact (G _ _ a n G0 H1 H2).
  - intros a n H1 H2 _.
    exact (G (l_FSB (lay Σ)) 0xb09000 a n
             (geo_grant Σ m HA _ _ ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) H1 H2).
Qed.

(* ---- ART after a write that avoids every component but the stack's shadow, for the layout whose l_vsh is the
   new shadow above the ceiling ---- *)

Lemma ART_ss_update : forall W Σ (m m' : mem) v, ART_A Σ m -> munch W m m' -> wmono bsegs m m' -> art_avoid_ss W Σ ->
  l_ACEIL (lay Σ) <= 2 ^ 47 - 8 * Z.of_nat (length v) ->
  bytes_at bsegs m' (shad (l_ACEIL (lay Σ))) (zrun ((2 ^ 47 - 8 * Z.of_nat (length v) - l_ACEIL (lay Σ)) / 8) ++ v) ->
  ART_A (set_vsh Σ v) m'.
Proof.
  intros W Σ m m' v H MU WM (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) HC HB.
  pose proof (ART_wf Σ m H) as Hwf.
  apply ART_intro; [exact Hwf | | | | | | | | | | |].
  - exact (consts_rep_transport W _ m m' (ART_consts Σ m H) MU WM A1).
  - intros c Hc. exact (reg_rep_transport W _ c _ m m' (ART_prim Σ m H c Hc) MU WM (proj1 (A2 c Hc))).
  - intros c Hc. exact (pclass_rep_transport W _ c _ _ m m' (ART_cache Σ m H c Hc) MU WM (proj2 (A2 c Hc))).
  - destruct (ART_chunk Σ m H) as [P S]. split.
    + intros c i st Hc Hn. exact (pchunk_transport W _ c i st m m' (P c i st Hc Hn) MU WM (A3 c i st Hc Hn)).
    + intros k s Hk. exact (schunk_transport W k s m m' (S k s Hk) MU WM (A4 k s Hk)).
  - exact (sec_rep_transport W Σ m m' (ART_sec Σ m H) MU WM A5).
  - exact (quar_rep_transport W Σ m m' (ART_quar Σ m H) MU WM A6).
  - destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & Hdok & _).
    exact (dep_rep_transport W _ _ m m' (ART_dep Σ m H) Hdok MU WM A7).
  - exact (fs_rep_transport W Σ m m' (ART_fs Σ m H) MU WM A8).
  - exact (ia_rep_transport W Σ m m' (ART_ia Σ m H) MU WM A9).
  - destruct (ART_shadow Σ m H) as (_ & S1 & S2 & SA).
    split; [split; [exact HC | exact HB]|]. split; [exact (stk_wmono m m' _ _ S1 WM)|]. split; [exact (stk_wmono m m' _ _ S2 WM)|].
    unfold static_acc in *. apply Forall_forall. intros r Hr. pose proof (proj1 (Forall_forall _ _) SA r Hr) as X.
    pose proof (proj1 (Forall_forall _ _) A10 r Hr) as D. cbv beta in X, D.
    assert (Hlh : fst r < snd r) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
    apply (acc_transport W m m' _ _ X MU ltac:(lia)). replace (fst r + (snd r - fst r) - 1) with (snd r - 1) by lia. exact D.
  - exact (vis_rep_wmono _ m m' (ART_vis Σ m H) WM).
Qed.
