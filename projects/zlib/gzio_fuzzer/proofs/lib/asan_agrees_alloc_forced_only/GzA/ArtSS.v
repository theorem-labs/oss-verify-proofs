(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/RT_sep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 108 of its 337 lines of code are new or changed and 493 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzA/ArtSS.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface R_sizeclass R_cache_defs R_prim_defs R_thread R_m2s
  R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame
  RT_trans RT_facts0 RT_sep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ArtSS () := KReplay.lz_vm "#$]CI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A6RT_sep7geo_prb!s}k8RT_state5l_PRB!s}t3lay!s{t4l_SB!xK<3add!sC=pow!w~G2!ym82eq!yl>6modulo!yp@1!v'otrans9reg_avoid!w-t2pr!t}t<pclass!u$z3l_T!}$r6geo_wf!}#urt!s}w9layout_ok!t%t7regs!u&w7live!t#w6sec!u#xquar!y'xf!w#x9budge!z-o<R_depot_defs8!s1%!z1v3dep!w'ul_DNB!s}wSS!s}u7l_ACEIL!#@[=t!xDx3d_n!t#x5d_tot!vGudep_inv!t#t8rt_coun!u%u6reg_wf!#?R8or00I!zctregst00!uAt4reg!#AQ=of_natC!u_19Datatypes6length!tdt2ca!szk;R_sizeclass8MaxCountI35stdpp4base5NoDup00!u\<3ap!#4|t4r_fl!yX,5Lists7ListDef6Forall!y_v4ck!y^z_stI!y><option00C4!z$&!uf%4List9nth_error!zF=to_natK!t-C1K!vNy1!uP<4bool!vnv7ca_ini!ui=!tG%2!tg=list00K!sFA!uO=3nat!wv92In!ueur_muser!#8StkUserCa!#?uukUMap!#Qh<mul!#4rv9ClassSize!uHur_mfa!#;ttkFaCap!#;t74True!|Mm!vG/7rz!s3$!t&x!wK$ID!t&w6needed!t%w?!yR+_rangeK!wY73and!#X>j3Lib5Frame=disjoint_from!uSnprim!#Eu$rinfo!t$w6RIS_of!t%w2!|~m6Shadow4shad!tyxrb!#5C=ax!sC=div!sC=su!s}44Znat5Nat2Z9is_nonneg!#:$'9micromega9SatDivModCZ_mod!sP&!sW'!tA;>pow_pos!sNC:pow!sJ&!#<4A2I!tk5:ZM!s1';!t#%!wN$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#>-?!sEB1!t5K5!sOK7!v+N!tL76VarMap1t03!sD@2!sD@1I!sD?!wx75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#CX<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!yPF3Op2!x38!sp2!za=!v>%!uvG3!#JgC2!tWE!tzF7!#mj=N!t2G5!yB<8B!uC&!sH6!|O-CZ!sT$Checker_sound!#>472eq01!#K3A1!t:A=!t:0!sR6!|a&4find!~VN3!#O;y2!#<hkRT_sep8slot_geo!#Ghtp_abeg!s~wu!s~n!u~&<live_in_slot!z'9or!#:zL4!|5>3Pol!zu/!#w`53!#4$H1!#Vz<eq_dec!#7=16Specif7sum!#UX%!#Gr7not!s?86eq_ind!|3+!tC&:!s,%_dec;Z_lt_le_dec!vc<!#6UI5!tR88!tR%_!#Ym=divide!#AX<mod_!sJ%!#6tE7!#Oh75False!#}5=<!t/%_mul!ty>!sL'trans!#589x!xT>8mul_comm!t0Dad!vQ?7add_mod!|br9geo_gran!#_J<4prod!#[7>!sF$1!#3Ks5l_PA!#qMwTCX!s}wDTV!s}wF!#sKu>startup!xi%s!t-t8!s~$!#xPm6Layout?K_LOW_SHADOW_lo!t,r@K_HIGH!t-'hi!v7oiface8SEGTOP_A!~G<Amul!#Q#1!tSj9RT_facts07rta_sp0C4ELinuxProcessSemantics?!s<25State<sp_window!w@n!#f$,tA!tb`hi!#FvD4!}Wwsp!#bFk!#Yb%3SHB!#=Y24Zdiv:Zminus_mod!$9G9x00!#PA';setoid_ring<Ring_polynom!v+&!#P@+!sP/!#>j%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL5!sPL4!sPL3!#=l7!#gg$!ui9!sl0>mk_monpol_list!#]#<op!#lC=eq!#^C<7quotrem!xFE3Mon!xnG3P!#E0$!sNEeq!sLE:norm!xg%!u:=div_mul!sG<5max!#A5>div_pos!#BF=ax_spec!#`^Bdiv!#6]x!#Ll+frames!#C0rsep_!t$$!#:3s7fs!#o8o!#E2-apart!wZ6;ZifyClasses;rew_iff_rev!#Jp2Peano2l!siC5mkre!yt4!#fo,6inj_l!$1%t5!uW&!#GC93fs!sC>snd!|@Bo!sG==mod_pos_bou!#`l=:comparison!#I;=!sL/!#Wfi3Lib9LiaTuning9zify_don!#O8F6!zHr4ac_T!$5Rtsec!$-rw3sec!s{t4s_m!$U=t4smsz!uwv!$>il!$X7&map!#_&n;R_glue!$@h$ru8!t}tod8_of".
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
  ltac2:(KReplay.run1z (kr_t_ArtSS ()) [] "#/`fp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2S15Q12f0Q!s?$2HS16Q!s%,4O1O1S17O1S18O1S19O1S1:O2S1;O2S1<g002mp,2Σp,1mp,2HAO3Q11Q!t>$4Dg005[S1=!sI$!ss%>g0070Q!s:0?O2S1@!s^+8FS1AQ1AQ1?g008cS1B!tn%9@S1C!te+DQ13!tu$C!s+'!sB,EO1S1FO1S1GO1S1HO1S1IO2S1JO2!s]$C!s%@!se$KO1S1LO1S1M!s{%NO1!s$'S1OO1S1PO2!tv$>!szF!s%%6!s2:!s%2!t+$Q!t8%RO1S1S!s2%T!s,%U!tX,!s$=S1VO2S1WO2S1Xg009eS1YQ!y0$:?S1ZQ1?Q1BQ!vf&!u_$[O2S1\O2S1]g00:_S1^O3S1_O2S1`O2!wh$@Q1`Q!yn$;=S1ap,1WQ1?f3g00<XS1b!xF$f3O2S1cO4g00=lS1dp,1Wg00?J!xh1ef3O3O!z?$!s~&Q1XQ1_!s/$!t&+7Q!s}'7O2O4Q!su%Q1ef7!sd'XQ1_g00@_!zL3g00B5!t@&!u,%CL!tR1f!s=%DgS1g!sO0F@!s50GY!s50I1!s50JJ!s50Ka!s50M<g00NZS1h!s=&g00Oo!tV1ig00QF!s:1jg00R]!s:1kO4!s{%T6S1lQ1Ag00TRQ!t%+O1Q1DO2Q1\!wx&!sJ&Uk!sJ13!~H-9!yM+2!y&-!ze/!|g&mO1S1nO1S1oO1O2!t0$g00WF!t&/g00X_!s4'2!s$3S1pO2S1q!xR1<!xR+<O2S1r!xU0<!xU'fQ!s^&!wp,p!sn1@!sn+@!yB2@!sk'!sb30Q1<g00Z9S1sf1!sf+1O2S1tO2pB1000i201cpB1120S1u!s^%g00[QS1vQ1lf0!vP$4!v`%lQ1:f0!v=%Yg00[kQ1tg00]DO3!su%!sp%!tM+!#5R'^ZS1wg00_:S1x!t1%_ZS1y!ta-zO2!w%$`nf!ww&1g00bKS1{!sW%b`S1|!s~$zg00c=S1}Q1tO1O3O2g00dSS1~!sE$!tN%1Q12Q1^f0O2S20!uB&wQ1xg00e4S21g00fLS22!v8+2O2O1S23O2!xr'Yg00gbS24Q2!xn%hDS25Q21Q23g00hbS26f0O1!}F$iBS27Q!s~$idO2S28O3O2i211ipB0121Q1zO3O2!wA'!vJ-Yg00k<S29g00k\!|Z,m5O3S2:!uI$Yg00mUS2;Q10O1Q!vZ'0!us$n5S2<!s?$!wP$120!t2%!x?+nUS2=!v3'!x@%f!w'$2f1Q1:!ue&Q!u`&Q!u['f1O3Q28!uV$o4S2>!tY$wf2O1Q!wS&!tV&3O2Q1}Q1c!wW$!x},!u_'1!ue&!uD'Q2;!t9&!wG,0O2O1Q2<!s?$!u?1!|t+2?!|#1D!sd+D!|#2D!|#$1Q1uQ2?f1fGfFO2Q1sfG!sY+G!~I&!yD+g00oKS2!||,HO2S2AO1S2B!vL$Q2Bg010dS2C!sb+Y!uH$Z!sA%2>S2DO2Q1^!#>q+13US2Eg0142S2FfHO1!zH%!w&$2Q!t-%G!z5%S2HQ!t:%1Q1lQ2BQ1AQ2HQ!s^%!t~515PS2I!sj&J!tr&Jg016gS2K!tr5JQ!tm2Q2E!y$$EO1S2L!tg&10Q1}!s{&M!tg%Q!t+%1Q!}F$Q2M!s4&!}&1!|x0!uV&!vj'IO2S2NO1S2O!|q-!z23OQ!|b'!z7$O2!|K&2M!u$&~!sM$1Q21p-0f0g018?S2P!sB$5!v8'Ag018[S2Qf0!#DA%2RQ2FfJ!#3a$YQ10fJg01:7g01;S!t?$1S2S!}W%S2TQ2TQ2Pi222sti231nn0112200040010123!s'$00!tm$2Q2GO3!vl$H!#9`&:O2S2UO!#8w3!vV&!{$+IQ2N!zw0I!#7x&!xS&Q!zN-J!#4R$V!xW&VQ!zF7!sU,KO2S2WO1S2X!xf72FfK!zK3!sT$Y!zK'ZQ2X!zK,X!zK$Z!s^&!zK3Q2I!se&[!tm&[Q!zA7[!tY8!z92!sn$\!z9'[!z90\!z9TLO2S2]O1S2^!v_%_!z<:^!z<;\!z<9Q!z72!y|%M!y|-MQ!yl,`Q2`Q2P!yaCY!ya&ZQ!yV>!x\-!uP%a!xP:LO1Q2_O2S2bQ2a!x;,a!x;$b!sI&!x;8!s~$c!x;&c!x;8c!x;G!sn$d!x;'c!x;0d!x;TMO2S2eO1S2f!#3N=f!x8;d!x8ON!x8-N!x8-gQ2g!x8F^!x8&b!x88!t8$!~f+MQ2e!~f0M!~f'!~76N!#;q$!x_8O!~12!sZ'OO2S2hO1S2i!~='j!yU$!s:$k!y0,k!y0$j!sr&!y08!sY$l!y0&l!y08l!y0G!sn$m!y0'l!y00m!y0TPO2S2nO1S2o!~E%p!y3:o!y3;m!y3OQ!y3-Q!y3-qQ2q!y3Fi!y3&j!y3=!xA'PO1Q2pO2S2r!wx$!uZ$s!wx,s!wx$r!sQ&!wx8!sY$t!wx&t!wx8t!wxG!sn$u!wx't!wx0u!wxTQO2S2vO1S2w!~&>w!wu;u!wuOR!wu-R!wu-xQ2x!wuFo!wu&r!wu6!t6$!~$+QQ2v!~$0Q!~$'!x>'R!}Y:RO2S2y!u~$!v}$@Q!s4%!xV'!~_,SO2S2zO1!xg$!sz$S!#=`2zO1S2{!~I'|!sJ&!y38!sQ$}!y3&}!y38}!y3G!sn$~!u4'}!y30~!y3TTO2S30O1S3!v/$S32!y6931!y6;~!y6OU!y6-U!y6,33Q33!y6F{!y6&|!y6;!x-$30!wz/TO1Q3!t3$4!s5&!we7!uz%5!we%35!we735!weF!sn%6!we&!sw%!we'36!weTUO2S37O1S38!}r=38!wb:36!wbOV!wb-V!wb-9Q39!wbE31!wb%34!wb4!t4$!}p+UQ37!}p0U!}p'!}30VO2S3:!x7/V!}323:!}{,!u4&!xF5!su'WO2S3;O1S3<!xR&<!xR8<!xRG!sn$=!xR'<!xR0=!xRTXO2S3>O1S3?!}9%@!xU:?!xU;=!xUOY!xU-Y!xU-AQ3A!}9F2!uu&B!}A&!wa$W!wa/3B!w\'!xv7!}&/!uk$C!wV&C!wV8C!wVG!sn$D!wV'C!wV0D!wVTYO2S3EO1S3F!}&>F!wS;D!wSOZ!wS-Z!wS-GQ3G!}&F?!wK/XO1Q3@!w>4!t>$!}4+YQ3E!}40YO!#Rh2!|C,Z!zN%H!wh&H!#:S7!sU,[O2S3IO1S3J!w|G!sP$K!w|'!#XH/3K!w|T\O2S3LO1S3M!u+%N!x#:M!x#;K!x#O]!x#-]!x#-OQ3O!|TI!uu$P!x//[!|T0P!|T8!wB3!ui%Q!w6G!sP$R!w6'Q!w60R!w6T]O2S3SO1S3T!|4>T!w3;R!w3O^!w3-^!w3-UQ3U!|4FM!w'/\O1Q3N!vv2!t<$!|2+]Q3S!|20]O!#P42!{[,^O!#P4:!wE1!sV'_O2S3VO1S3W!xO'IQ3!#<j%!wV+W!wVT`O2S3XO1S3Y!wV>Y!wV;W!wVOa!wV-a!wV-ZQ3Z!{cI!uw$[!w^/_!{c0[!{c6g01<nf`f_O!#9@-3Q1MO1S3\Q2Ff`!tg%2!s2&!sD$!zb$]!v-'!x-&!sE%3\!w|&!sx/!sp%a!sp-aO1Q!sh6a!sh/!yX1b!w]+b!#jP1b!#6m/!t:%c!t:-c!t:9d!t:/g01>RS3^!t?-e!t?+eO2S3_O4S3`!tE-eO3S3aQ3^g01>mS3bp,1Wg01@KS3cg01AeQ1?O1S3d!sg%e!$#}08!#~X'3f!ub%!sh+C@S3g!tQ$O2S3h!{4$_O1S3iO3S3j!sO,DWS3k!#g\$EkS3l!sZ&!xm&e!#Cc2_O1O2S3mO1S3nO2S3oO2O1g01GBS3p!#k^$G_S3qg01H<S3rQ2@!s\$Q3oO!y-%KO1S3s!yS$3S3tO2p,5R_prbQ3eQ3fg01HYS3uQ!t3%v!ye$^Q!t<%wg01I>S3x!#Ej-fO2S3yO1S3z!~P$S3{!s['z!x0%1^!s?&|!s4&!#\A0hO2S3}O1S3~!sN$!#tV,000S40Q3xQ2Ffg!x]&S4!#=+'!s;$!t3+!sC%2!t3-Ffi!s[&!s{33g01IoS44Q1DQ1IO2S45Q1l!s_$DO2S46!sm'IO2!s?'J!sl37!sK'!sY$8Q2Pg01JWS49!s}%f1O3pB0000i242Ha!~K$4S4:Q!sS$!sd'!s~/!sF$;Q3xQ1?Q1!uH$<!sN'?!ua+!s?%=!s4']O2S4>!tj1?Q!uS&[O2S4@Q!uH,[!uH,!sm$A!s_1B!tk&!u;&[!u;,!u5'C!sH'=!u,1D!wp$!#8U+mO2S4EO1S4F!xp%4G!tR&4FO2Q!x~0!s\,oO2S4HO1S4I!x~8Jp-0!s%+!#8Y&!s%,g01K;S4Kg01K[S4Lg01LGS4Mg01M3S4N!sI%M\S4O!s1%NES4PQ4Pg01NdS4!$2E$4RO2S4SQ!sV'OCS4T!s1&lS4U!t:$3Q1NO1S4VO2Q!st$Q4PQ!sg$2S4WO3!s;'QO2S4XO3S4YO3g01PUS4ZO2Q2<Q4L!#9n$;!s0$g01QAS4[!s\$!s+,g01Q_S4\Q10f5O2S4]f6g01R=S4^!#|k$4f2!sW'!sL$6O2S4_f6Q!sG+S4`O4f1!sL04O2S4af3!sL,O4S4bg01R[S4c!s:$g01S9S4dg01S]S4e!s;'THS4fg01TgS4gQ4gg01UGS4hg01UgS4iQ!sQ&Q4fQ!sG$Q!sB$VKS4j!sB;oS4k!ue%WZS4lQ10!~2&mg01X=S4ng01XdS4o!wE$KO2S4pO4g01YGS4qO7S4rg01YgS4s!t27f8O6S4tO7S4ug01ZKS4vQ4gO1Q4d!sV7Q!u=9Q!u89Q!u3$Q!u-%1^O2S4wQ4nQ!t|&nO2S4xO4Q!tw%yQ!tr:9O6S4zO7S4{Q!tmw!tb/!}W$|!tb+}!tb;:O6S4~O7S50!tbD!tK@!tE%4O2S51!tV-!$5#%2S52!t['53Q!wc}!$2y&S54!tT-6!s<+5!tT&!v-;;O6S56O7S57!tt,!tF?!ud$g01ZmS58!s7$!s+%2g01[PS59!tk-DO2S5:g01\3S5;Q1HO1O3S5<O3g01\QS5=!sS,4VO2S5>Q55O3O3!u+&O8!s$'g01]4!te,hO2S5?g01]Vf0f2g01^HS5@Q29g01^bS5AO2S5BQ1Y!s9%_Bf0f2O2Q5AO3dg01_n!tp$^f1O3O4S5Ci254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#H=$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__p!sz%>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%A!#9<@!#Eb'f4O2f6O2S5D!#H+&^!s6%Ef8O2S5F!s=,5O2S5Gf:O2S5HQ12f3f!{Q$I!#Hf,4O1f6O2f=O2S5JQ12f5Q1AQ1Af6Q1J!#D%$4Vf7!#IU$!#;@-!s+8128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q12fo!$+]$5KQ12Q2@Q4HO1S5LQ2CO2S5MQ12Q4IQ2KO2S5N!sJ$Ffo!#H\%S5O!sC$!s8%5LfoQ1?Q1>f;fDfTfjfnO?i2B7__arith!xp$Bi2C7__sat33!s7$Ci2D!s7&4!s7$Di2E!s7&5!s7$Ei2F!s7&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$Ii2J!s7%40!s7$Ji2K4cstr!s4$!ut$1>Q3eO2eQ3vQ3wQ3{Q40Q41Q43Q45Q47Q4:Q4;Q4<Q4?Q4@Q4BQ4CQ4DQ4GQ!#?zBQ4KQ4Lg01`MS5P!#?;$Q4SQ4XO3S5QQ4M!s:'XQ4SO3Q4ZO2S5R!#>b6Q4bQ!#=2%!#5p;u!#6:C!#9RC!#88a!#5</1Q5<O3S5S!#59&PO2S5TO3S5UQ4n!sM'5!sE'VO2S5VO3S5W!#7/'!#8ZW56!ttB2Q4n!tD'!{o$X!#9v'YO!#8&J!ua/SQ!#7E$5>Q52O3O3!t+&3fO2O3!uc$W!#7M3Q5?Q5C!#6B$!#66$!#6,$!#5}$!#5u$!#5m$!#5e$!#5]$!#5U$!#5M$!#5E$!#5=$!#55G5DQ5FQ5H!{`$AQ1Af3!#4,$!$SK%f5!wM$O2Q11f=!#4U%!$BM%!sX&!sL&!#4b+6!sE$3f!sg%7!x6&Z!#4t~!#zz$!#6V&oO2S5[Q5MQ5NQ!#4L1Q1>foQ1?!#4L%ffnO?!#4A$!#46$!#4'$!#3x$!#3m$!#3b$!#3W$!#3L$!#3A$!#39,A!#S;$O2Q1WO2eQ10Q2!xm$!#8>0!vT%f2!v`&S5\!#\t422Q1c!sR$3Q!$H]%1a9S5]!$Jt$O3S5^g01bQp,!$SX-f4f3Q5]f2O1f1f0O8S5_!#:Z&lQ1?!#9w$`g01ciS5a!s8$f3O3S5b!xJ$!u=&5bQ2Ff!$ME%AQ5`!#TO-4O2O1S5c!x}&Q12Q5cQ2!#mi&!#ZP&4!#^?+!#T'%4!#\=0!s$%S5d!to05O2S5eQ!tj%5f4O3S5fO2S5g!tm-fQ2Ff5!tm+e!tm/5!tm%h!tm/h!tm55!tm45!tm5S5iQ1v!xJ'cQ3dflO2S5j!xT$g01eAS5kQ1?f6!tz$4S5l!{y+5l!w4%mQ5jO2!$&W&!u\%7O2!uY&7f6O3O2S5n!uV-!s@$8f7O3Q2Ff8!u_'!sb%8!$&p$!uf'8!uf%o!uf/o!uf58!uf48!uf7p!tT39f8!tT%9!tT19!tT19!tT%q!sl%r!tW'q!tW59!tW49!tW3S5s!w=3pO2S5t!|k%!w8%:!ti$4S5u!w8,u!#Bb$vQ5t!w8,!uA+;f:!uA%;!uA1;!uA1;!#gB&S5w!u0&2@Q1rO1!uC5<!uC4<!uC5x!sl-!t2&=!#j0$CO2S5y!sx0=!sx4=!sx1S5z!v;3tO2S5{!v;/>f=f<O4S5|!v;,|f<O2S5}Q5{!v;,!tb-?!tb-~!tb0@!tb4@!tb260g01fY!#4;1Af@f!tZ$O8S6!#gb$!sj%!wX'Af@O3Q2Qf?!t0$!u2%!s\$O4!#m>'1[!sH,!z[+!s8%f?!$$g$AO!#a,'!u=$!{3%62!tA6BfA!tA%@!tA-B!tX$4O3S6!tD1@!tD4@O1f@!tD%B!tD-@O2S64!tE%5!wf3yO2S66!wf/C!tV$4S67!wf+67fAO2S68Q66!wf'!u11DfC!u1%B!u1-DfCfB!u1%9!u10C!u14CO1fC!u1%E!u1-CO2S6!#:$$6;!si0DO1O2S6<!sl0DO1fD!sl%F!sl-DO2S6=O2S6>!uu3}O2S6?!uu/GfFfEO4S6@!uu,@fEO2S6AQ6?!}r-!tV$!t6$S6B!tV0GO1fG!tV%I!tV-GO2S6!uI$D!sU0HO1fH!sU%J!su%E!sX&HO2S6F!u'2p+01BO2S6G!u-/KfJfIO4S6H!u-,HfIO2S6IQ6G!#3z/2QfJO1fJ!tB%L!tB%J!tB&KO2S6Kg01h5S6L!tG3!v#$M!tG/NfMfLO4S6N!tG,NfLO2S6OQ6MO2S6PQ3u!#uI3!st+!#bd$6RO!v1%^Q1wQ6!$?0$!#l-/p+01FO2S6SO1S6T!#w[%!sX$6T!#e{2!s\0H!#x3'!#Ch0!#ku$p+01G!#3;'!sh$!s;+O2Q!#km0p+01I!#kp7!#N:04Q1D!#aI$6UQ46!sl$!#i?$B!s@,V!#gW16W!#iG/3\!#iG36X!#kV/!sh0!sF$Y!#O]5!#ia/p+01OO2S6ZO1S6[!vd0[!#ia;p+01QO2S6\O1S6]!vj6!#I<;4KQ4LQ5PQ4X!#PL0!#hU'!s%%RO1S6^O1S6_O1S6`O2S6a!#Po%!#Pl8!#hK2!#gR%3O2S6bf4!#gx,6cf4!sJ'af2!s@/d!#h:$!s7'!#QgC!#`Y9!#_d86O6S6e!#_WEQ!#O5+6f!#PS[4r!tW;7O6S6g!t#]yQ4t!sd]!#fdKC!$~|,6hO2S6i!v5+jQ4zO7S6k!#RJO!#RA$1Q!#c>$5:Q5;Q1MO1O3S6lO3S6mQ6l!#RM%<!t:+n!#RN_!#RBO1f4Q1;!#;U'3\!z~%of6O2S6pQ11Q5Gf8!#;v+^f4O2S6qf:!#6n'2Ef4!~j$S6r!s-$Q1JO2S6s!#R#W!#Qs;2@Q!~^%t!%$DK!s%V7O1S6uO1!s$[S6v!v7%6]!#aE$6w!u3$F!#4r$!#aH$!vW$!#RR%ZO!sR%!sG+6tfZfWf\fefuO<!#T%Xi2L!#`U%1!s7$Li2M!s7&2!s7$M!#TK/2EfN!x$%!x,+!#;z/6S!#;k$x!#;k/x!#;k8GO2S6yO1S6z!#8,/z!#;k?IO2S6{O1S6|!#;q?H!#;q6H!#;q9J!#;qD6UQ6WQ6XQ!#:ZHPO2S6}O1S6~!uS0~!#:Z?RO2S70O1S71!#:ZN!s%;!#:r$!#:l+!#:i1PQ6`O1S72O1S73O1S74O1S75O2S76!sZ074O2S77!#}S'hOS78!s1%i8S79!s1&YS7:!#rQ&7;!sb'3O2S7<O3S7=!s{12O2S7>!s:&6aQ4YO3!s$'Q!#}f8!#<<6!#<B,9O2S7?f<!#;o+!#<N-!#}i+!sY-;O2S7@!sY0!s2-!#}x-!sa4:O2S7A!#~R-!sm03!sY6<O2S7Bf7!sM-5!sA&8O2S7CO4O4!#=uE!#9IJ!#:O%!t&$DQ6lO3S7E!#9A4!#hhe!#xA+!#K2$7FQ5!#ew%!sA,K!sA%G!tEtLO2S7HQ7FO3g01j7S7IQ51!t5g!t/&GO2S7J!#iS+6vO2S7K!u?m7HQ7G!w]&!#iv-5Q7EO3Q7J!#z+'!#@mwm!wo-FO2S7L!#?L&7M!#C4:>O6O7S7N!#BN~!yP'mO1S7OO2S7P!tg+Q!tg;?!tg%R!tg~!tg%7O2S7S!t_+T!t_;@!t_%U!t_w!$&P/EO2S7VO!$&K@AO6!#qAQ1!~&$S7W!z]65<O3!#qZ+7V!$%n7!#qOfi2N4__x!sR%Ni2O4__x!sZ%Oi2P4__x!sb%Pi2Q5__x1!#QE$Qi2R!s5$!$$`$Ri2S!s5$!$$a$S!#G2T!s%;!#AY&7!#Fc$7X!#A\,!sC$f<f2O2!#9-$Y!#]2'f:f=O2f!w#$ZQ12f=!#3d%[!s\+=O!t&$1Af6Q2Ef;!t/&\O2f>O2O2S7]!#Hg+:O2fAO2S7^!#HZ+<O2S7_fCO2S7`!s=,;O2S7af!yL$b!s='!#EF%;O2fG!u0+9!u+%c!tU&;!#tU-<O!$&9H!#IZT!#t[-N!s+$O!s+$P!s+$Q!s+$R!s+$S!#J2?p+01RQ1!#KQ%2@Q!#BC$dQ!#HS&71Q2K!sD&F!#Bh$!#HP%2QfYO1Q2@Q3IO1Q!$XO%!#b,$[fZO3f[!sd$!s\+7d!t<&?fY!#\j%[fZfYO4f<f>fFfKfOf]fffv!#I?$I!#I0X!#H}$!#Hr-i2T1!sI%TQ6PeO3i2U2_H!{4$Ui2V2Y!$1,$Vf1f0O2n200100!$R[$!s/$0!|>%Ti2W2Y!|+%W!sREX2Y!|g%X!sR?212T!tX'Y2S!tX%Y!t+EZ2S!tX%Z!sRE[2S!tX%[!sR+1!tX9i2\3Hn'!sS$\i2]3Hc!s3%]i2^2!s?&^i2_2i!s2%_i2`2!sJ&`O5Q3^Q3jQ3t!$Nj+hQ3i!$-hA!#JaC!$H-%S7e!#J?%4I!$Hd<qO2S7fO1S7g!$Hd67h!#4oA!#J;2!$H%%Q4T!s+$!$Gw'!#RkF!%Sv%S7i!#RA/7j!s/'k!#D#$lQ4WO3S7mQ4XO3O3S7n!#I_;!$0c~!$0cM!$A,D!$?YO!#<+02!#<#&5Q6lO3O3Q7K!#<+5!$-M~!$-MB5IQ!$;\27XO2Q6vO!$;U~!$;U%q!#7[/!{T$!#}0$S7pQ12Q7g!#7^,fq!$;O&7q!s@$!s8%7ofq!$;O%=fFfVflfp!$-%_!#6t/!}R$>Q3h!$:HD!~^A7eQ!}j>!#hm-!$9}0S7r!#R|7!#gs04!#R28\Q10f2O2S7s!sI1!#h/ZrQ6e!#f>^!#f|^}!#f|_zQ!#iI/!#e3$S7t!#e6~!#e6,!#CC%2O2f4O2Q11Q6qf!%&i&2Q1^f3O2!#e7%f:Q12f3!$8N&!#dolS7u!$7g0qO2Q!|x+13Q7jO1S7vO2Q!|q4!|k&p!#biZ!|i:AQ2Efe!#bS>3y!#9S$w!#bS-7wO1S7x!#bV2fgO2S7yO1S7!#bS/7!#bS<fiO2S7{O1S7!#bP<fh!#bM2fh!#bJ5fj!#bGofpO2S7}O1S7!#bD$S80!uG'!#bG<frO2S81O1S82!#>x683!#>rJ!#`K'!#`_$6^O2S84!s:'W!$Gt$85!#`^Kaf2Q4]!#4N-`!$^J0!#^Vk52!#^K$86!#pf58!#3JZ7M!#t-~4nQ!$XV'S88!ucB5!#]B+7vO!$Zd&O7S89!tnC!#tj-!w-W!$Ja,7VQ5VO3S8:!#]S3!wqF!s+/1Q86O3S8;Q7KO3Q55O3S8<Q4nQ!t&+!#Agu!#UT;!#4H&1!#4H2!#7p'6O2f7!#7p&Q12f4!wO%!#7x,7O2S8=!#ux,1Af4!$Il,5Z!s@-!$IT$2Ef6!#UT$8>!#Bd%!t4%Af8!$J?%!#Brp!#vR'!#38$?!$<p%2Q2Ffr!#S''!s2%8?Q1>Q82frQ1?f<f>fGfWfiO=!#8`j!s+$T!v1&3hQ3iO!$I`35\Q5^Q5_Q!$FU$5gQ!$Dq/gQ1?flO2S8@!#5j-!s8$!$:c$!$Do&5mQ8@O!$3W$5nQ!$Bw$5rQ!$AQ/!su$pO2S8B!#6r$!$AC&5vQ8B!sd'wQ!$?i$5yQ!$>z/!sd$tO2S8C!t[/!s8$DO1S8EO2Q!$?$&5}Q8C!sx'~Q60Q61Q!$<P$63Q!$;:/!s~$yO2S8F!s~/!s8$GO1S8HO2Q!$;@&68Q8F!s~&69Q!$9x$6<Q!$9=/!sx$}O2S8I!sx/!s8$JO1S8KO2Q!$9C&6AQ8I!sx'BQ!$8V$6EQ!$82/gQ1?p!$82%8L!#u_1!s;$!%^;$!$88&6IQ8L!s{'JQ6Kg01j^p+01EfNO2g01k>S8N!#_=$!s='3S8Og01k^S8PQ8O!sw$!sJ/FfOO3S8QQ8PQ8QO1!tn,!&&@&Q2Ep+01G!}'$O2S8R!#`+$8SQ2IQ6yO1S8T!$8t'PfOfNO4S8U!}p+8UfNO2Q8SO!$?9,!sy$fPO3S8Vg01l7S8W!s=&HQ1!%uH$!$QG6tO1fR!$QG&Q5]!%V8$!%,x$!t}'f!#4=$S8X!$LQ'2fS!%+m$!sL$!s:%3fT!$HZ$3!v4$!uf-f3!uc&Q2@!%q>$!$Vd%5c!#^o%!$AL05fV!$AL$!%Lf$!v$%5fVfU!$Dr$!#6&$QfVO1fV!#34$6!tB%!w3:P!w3+Y!w3&Z!#|$$!t%%7fXfWO4S8[!w',[fWO2Q8Z!#5W%12V!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]pB012`!#d#0!wJ$!t#$!wT&!%u&:2Q6{O1fQ!wU/P!wU5p+01J!uG+\!vR%!s;$fR!w[3p+01KfS!w^$!s2$!wa3!s;$!ss+]!$%R1KO2S8^O1S8!%hd%2!sG2LO2S8`O1S8a!x87p+01MfU!x;%T!x;,!s>&fT!x>1UO1fUO!#d`&!%cg$!$B%'!u'2O!u'+b!xA&c!$<w$!t/+OfWfVO4S8d!xD,d!yF$8c!$,=2ZO1O2S8e!#Ih-8eO!$,=+6}O1S8f!#IY-8f!#G817d!$+o?Q!$+o6QO!$+o8S!$+osYO2S8gO1S8h!u<0h!$+o?[O2S8iO1S8j!$+o>!#@`6!#IZ:<!#Ic26a!s8'!#Ci$!$'o&6_O2S8kO3!#`k%!#ImP!s1%!#Ia$f9Q!$%@$S8l!$&^2_f9!$&B6\Q10!#B-$mf5Q7?O4S8n!#JQi7D!$$Y'!#{]'!#GH`!$$I,6uO2S8oQ7L!#~;7!#Ku$7V!#aV%S8pQ7S!#~IL!tT?7S!uH$!$$Rm8oQ7DO3Q!$&[O!#Ma;56O7S8q!sg[!#~\;<O6S8r!th]!#}|;=O6S8s!#LRJ!#|;-8p!#fw-S8t!#{|l!s+$N!s+$O!s+$P!#LO/B012@!~vH12Q1Af8f1O2f!%ax%!s6$6!#:@&f3Q6rO2S8uf5!#9u%f6!#9]0f:f;O2S8vf3!$\K'3\f9!$|m%8wQ11Q7af?O!#M<,:O2S8xfA!tB+7!#^E$!tB$9Q2Ef:!#@>&!#hcI!#L{T!#ys4!#^|/!#M;+iO1S8y!#yN'8jQ7!s1&!#8w$[!#yN,b!#y?&!s?$fcO3Q8j!sN-8y!s0$Q1?fb!#;n+[fcfbO4f<!$`g$fffop+01@OC!#M|jO!#xv%!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]fQf0fNfMfIfEfAf<f4O=i2a1e!sE$af0O1Q8PQ8VO1g01lSp+01HfQ!#HU%l!s5,12fQp!$Wk%!sC-IfR!sC%R!s4$O!#Dc08\!#?3%z!#;N1JO2S8{O1S8|!#De'SfRfQO4S8}!#?G+}!tY%zO!#Hj%!tB$JfSO2g01m:S8~!t;-]!t;%90Q2IQ8^O1S9!#Fn+TfSfRO4S92O2S9!#A\&92!u6$90O2S94!#@S/8^O1O2S95O1S9!%CQ'wQ95!s>%7Q3xQ8!&&j$S98!#>>&a!$F\?NO2S99O1S9:!s_&;O2S9<!{[/S9=!#@t+M!#@G%S9>Q!#@w-M!#@w9O!#@w7S9?!#@z^UO2O1S9@!u%&A!tC&9@!#@z?WO2S9BO1S9C!#cM69D!#@zS!#{A$7lQ77O3S9E!#A9>5QO3S9F!#@uF!#@S4!s+$7?!$D%/9Q8m!#@`$]!#@Fd!z}$TS9G!$;I+6hO1S9HO2S9I!#>1f!%''%[O2Q4nQ!$Brn8o!$@Y$7IQ!$:&,!s}d51!#B+%9I!#|\&4nQ8o!t0J!#?pD!#e0D!#?9<!#?w0!uC?!#c{$!v7+!#>h~!#>h/!#>_Dlf1!#>L$2Q1[f9!#>6'7cf5!#PF&f3Q2Ef9!#WH$9J!$:l$Q!#>7$8=Q12f7!#dU,8xf!$n^+!#>/$7Q2Ef8!#>/-f9!sl%!#>5~!#>52!#>/'!#4/$K!#8h%L!#>#+W!$#r&9MQ2Qf^!$8C'`f_O3S9Nf`!sP-9K!#9=%`f_f^O4S9OQ9C!sD$Q1?f<fGfKfXfbfkf{OB!#>#li2b1l!xO$bf0O1Q12fS!#<-%Q6LQ93Q94Q96Q97Q98Q9=Q9>Q!#8:O9AQ!#7/&!$VtY!#7,5!#Q-&7>O3!#QK28k!#Q5,!$U^T7A!$UTI7B!$UJ1!#Qh$!#888@!$U;=!#Q]e8o!~q0!#6&e7J!#RQ+H!s}nDQ7J!#P/R!#M[?G!#Qzr7DQ7H!#T9=8o!$6i'G!#T6K!$RBD!$P{D!$Od,!#P-2!#8FwQ!s+$R!s+$!$LS6!~2P12f7f3O2Q7YQ7ZQ7[Q7]Q7^Q7`Q7b!#8h%8!#9%$AQ1Af:Q7\!#O6X!#8,`!$J1Af0Q!#82$9C!#O>$!#8'+2@Q3X!$IW$`O1Q9Nf`Q9C!#81/!#7u'^Q9Of<fCfKfPfT!#7|%G!#7|l!#7w+i2c1sn200112c01021112b!s'$!sS$ci2d3Hn!#Nl$df0O1!sS3a1112!%OA$c!#qt5EO2S9PQ2IQ6QO1S9QO2Q!%%Y&6OQ9PO2O2!t,%U!s+$!$J\20!$HV2!s+$W!sLHX!sL?!$JP+!s+$Y!sxHZ!sLH!$J>2!tF9!#S$%!s+$^!s+$_!s+$`O5Q3o!$ii$n;S9RQ10Q2EQ7xQ2Fff!#la$!%|u+f0Q3sO2Q1^O3S9Si2e1z!sn$e!|j&8P!sR%f0!sJ&TO1S9UQ1!&%z+f2!&e:$!%vU$nYS9Vf2f3O2S9W!#ME&XQ9Vf!%FY%!s]'3!s5%!s|$Y!sO'ZQ9W!sI,4!&eG$^!&e@&g01o9f2!v@$3S9[f0!vk00!vk+000i2f1b!uB$fi2g1!%p\$gS9\!uP&9UQ9Z!~2-f!s+$gS9]f!vP$!%vI-7!&F'%S9!%sM,3sQ5@!v}&!%sw%9^O2S9_!u\'f1Q9_O3S9`eQ9`!$8f0}!#T7$a!#m|-9aO1S9b!#n#$!$7w%!sD&7|!$8R<kO2S9cO1S9!#n3<!$8''!#T7'fj!#T45fl!%0fE!#Bf380Q83!#A>&!#A<+!#?n$Q!%m1+o]S9e!#<&T!%Rr%sO2S9fQ7IQ4w!#Kf&6S9g!#:=:!y]&3s!yz&hg020AS9i!z&'jf!|`%BS9k!s/$!#5pRKi2h9heq_ause!%[c$!t3$^Q3sQ!yA+!z-,11Q9XQ9ZQ9YQ9V!%`~$!w#&9[f1!{2=!{,%!{$'l!{$-X!{$7mf0!$>5+!zc0hO1Q9bO2S9n!zc+2Q9nO3S9oeS9pQ9o!zf07{!zf%qO1S9r!zi-!s7$!wY$t!$@T1jO2S9uO1S9v!#Yj%w!s^&9v!{'58AO1S9x!#Y[7y!zz&k!#\6'z!z},k!z}7m!#\09{!{$B3xQ!$WP%!|~'g!$@1<!ul$|O1S9}!|~7!{nBQ!{iXm!{^4~!{^C\!{^%:0Q!{Y+:1!{Y'!{VY!{I%f3O4Q9V!%It%hO1O2g021DS:2Q3s!s=&iO1g021jS:3!zm&!te+2E!#9m%S:4!#?6%eQ2L!zg-LQ!&,K%4f0O5i2i4Hm3!%'z$i!s+$TO4O!%g$$T!{@&fO1Q7x!tX$2D!s7/O6Q9SeQ9SQ9\Q9]f0!#~y'fh!#V$$:5!#7t$!{d%9rQ9tQ9wQ9yQ9zQ9{Q3xf6!t~&6Q5!%DF%!s7&!&'Z'Zf8!u'&!z80:8!z8E!$Fh%!sp&82!z828E!y|7!#4aYL!x7/g022fQ3sQ1?Q:5Q9lQ9mf0!&+y$!#3=/iO1Q!~K$:!#Yo'f3Q:9O3S::eS:;Q::!#3=/9uO1O2S:<O1S:!&,O'wQ!s7%>O2S:?Q3xQ!#:P%S:@!#3%&d!#3%44EO1S:A!#3%6:B!#3%%!#:V&S:C!#3%+l!#3%6n!#3%8:DQ3xf7!xE&EQ8=Q!xK/9!xK8F!xKE!#3&%S:!&-K&9}!#3`<uO2S:HO1S:!&-K7:J!#3cw!%=-/!#Wp$!#3s0!#3pA1!#3p&K!#3p'!#3m_!zb0f_!#3s$1\!&4@$!#3j$!s4$Q!#3a11\Q!#3W,13Q1QO1S:!#3_,:!#3_2j2P!#KE$j!s+$T!sy32Efi!$Gf$!#4Y-Efh!'6#,6Q6uO1S:MO1S:NO2S:OO2!#3S;:6Q!~r2!#]z54Q1DQ:NO2!&6F+!s4$!%L,$:O!#B|2!%Kw,:N!%Kw2!%Kt/!sb0!sC$!$Tn;vO2S:PO1S:Q!#4N-:Q!z~=xO2S:RO1S:S!#4b61!#;c5\Q10f1O2S:T!#]=+!zl?6mQ7I!$S0&!%E16:MO1O3O3Q9f!#Y:+!#Wi?!x^00!x^%2E!s3%!x;$!yK$!'0x$8f0fxO!%?7$!#SV_i2k!%?s%!z@%ki2l!s7&!#:x$li2m!s7&!u&%m!s+$!{~&O4O5!#;I'!#MG&!%c8%g!u%&!}M&UeQ:U!#;D'7|Q3sQ!#7Y$:=Q:?!zW<!zK%!#Cc$7}O1S:V!{W$TO1S:W!y#,VO2S:X!s4'WO2S:Y!#:],?!s:$!zq3!z5-:GQ:JQ3x!u4&tO2S:Z!u7&!sz%ZO2!#74-!sO&!z_$[!#7?5!#;c`!$O5-h!#;['9vQ:W!#;[/jO1Q!#:i$\!#;['4Q:\O3S:]eS:^Q:]!#;[0c!#;[$_O1S:`!uD'wQ!s7%aO2S:bQ:CQ:DQ:EQ!#9S73xQ7oQ!wC-7oO2S:cQ!w8/2@Q9|O1S:d!w@C3x!#?D&S:!$w}&8E!~>2!~]&!#:&2f!wx,uO2S:g!#<%%h!w{'g!w{8wO2S:i!#<<7j!#GaxlQ10!vQ%!#:tO:W!|M$!#:qn!yp0fK!#:w$:W!#M-$!#:w$:WQ9d!#9|2:W!#:w2RO1S:k!#:w,k!#:w1n2W!#GV$n!s+$T!#315~!#3&+p,6R_shadQ!%o\'iO2S:lf3O2S:mQ1AQ:lQ7|O2S:nQ3kQ:mO1S:oQ3pQ1^Q3qQ3rQ7|!sU%p!xx&qO2S:rQ!#\r$1ZQ1A!ye$l!sE&sQ1Zf3!s3&t!#4a'0Q9!#]y$eS:u!sc'^!v',!so$f!#[e$!sc&v!#5F-!vD&!s_:Q!'Fj$!sU3S:w!vk&1^O2S:xQ:tf2O6Q:sf1O6!u-$m!s[$g023LS:yQ:l!u3$!#6H/:@Q:B!}y<3xQ:V!u%&zQ:X!|+08?!{z8{!#E+5:eQ:fQ:hQ:j!#5@fk!zT/S:|O4O6!w{0!wp$!#9-$O2S:}!v]'!weBQ9v!uI&!wc=:wQ:xQ:}f0!w21n!t0&y!z5%!w-$!tg$g023!'\c1Q1>Q1VQ8~Q1Yg025FS:!&`B%O2S;0g025fS;!#Y}&!sS$O4S;2Q;2O3Q2>Q;0Q;2Q4K!s/$!sN&g026!'T=/Q13Q7iO1S;3O4!sS2Q1eQ1P!s=4g027!'Tm/Q3]!sK794!t71!sp8:K!'U_/;4!%-~K6!s/4!s%$7OO1S;5O1!s$IS;6O4S;7!uq4i!tW$UO1!v56jQ!vL$2<Q;0!#Bs$!s$/Q5@!wB%O!wO/g02;b!ub18O3eO6S;9g02=B!sB,!x;&3S;:Q11!%lK&>O2S;;!#hp-!sN$P!#AF&;!%t_'WQ1kO2S;!'OY$!#n=$Wg02>!#dV$g02@;!sv$O!$=p'W!%]Q&g02A[!sC&O2S;!tD$?O2S;!#R%&!#6I'!t2$Af5O2S;BO2f0Q;;Q;@g02C5!#QH&!&gv6nO2S;C!#hH%;D!#?c/nO1Q;DO2S;E!#?c'8Q;EO3S;FeS;GQ;F!#?c/4HO1O2S;HO1S;I!#?c+!s7%JO2S;K!#4P%2!s~$LQ:X!#W-0?!#>F6;M!#T0%q!#T0&;N!sZ&!s;%!#T04s!#T08;OQ3xf<!#3l$;PQ7_!#T0/>!#5v/S;Q!s/'R!#6c22@Q:!uL$S!sr&!$k[$^Q;S!#?y1!#c<,wO2S;UO1S;V!#7/6;W!#ZZ9H!vM&!#F~&8H!#M5<{O2S;Y!%u]7S;Z!#B-+zO2S;!#FW$S;\!u3'[!#B-7|O2S;]!u%8^!#|/%!#B42!#N$-!$8YO!#c%B4n!$&X-!$Q>83!%N^L!$yM%!sx'S;_!$#rG>!#~v&!$O$&0O!#tP%2Q1^f!{l$`!vH+!#}c&>!$64%Ff|!$Lt'!s2$fHO!#N_$!#D$d!#<X/Q!}Z%;IQ;KQ;LQ;MQ;NQ;OQ;PQ!{:2;TQ!z>8;XQ;ZQ;\Q;^!xVY;_!wP+!v{E!t1$0Q!vZ1f!&ua8!zT$a!#4i$f<O!#Ea$!v_rO4!x@&8O2S;beQ;b!#5y/oO1Q!#5/$c!#5y'9Q;cO3S;deQ;d!#oO0!#w7$;!$f5/;!$f5'7o!#XR$:c!#M20!#vp=r!#vp3r!#5d6t!#vp83xf=Q3sf4O3Q;Q!#[w;!#5E%RO1S;f!#BF%!#35$fO2S;g!#5E:zO2S;hO1S;!#NJ6!$M-;;aO1S;j!#[V-;j!#5G<~O2S;kO1S;!'LU$S;mO2S;n!vL3!#4y$}O2S;o!u;0o!#5J6p+01@O2S;p!u16!%9|<!s%-!$Mq87Q!&${$!s:-!%JH$!x4$77!sB+!%lZ'7>Q7nO!$guX8mf5!$<Z+S;q!$=64_f8!$gu57C!s=/!$=6Gy!$9r`5!#_X+7LQ4xO3S;r!$:tf4wQ9G!$>ZM!%4H<~!sd]QQ56!sd\6jQ!$f,G!$>f?V!#<$1!tXX!x1A4!t1$!&if';sQ!$g3L!#<v%!$R]$;!%4L$;t!#Y>&!$>'~!%c@Z5E!#tS'2Ef6f7!${>$lQ!&de$!#>Y+8O2S;uf!&+&%7af=O2S;v!$f^+9O2!$fo$2f9!%F0-!%Dq%8O2fB!#4]'!$>]$8Q!$PI&S;w!#4K1!s+I!$>_T!%aR>@!%Pu-!$]9,@O2S;xO1S;y!%5N+IQ!s9%z!%ai1@!#AK&;z!#>//;x!#Kf&{!sP-;yQ1>fI!tL&?f>f?fBfKfTfdfzf~O!#><$!#>Njl!s+$!#j</!s+$T!w],!#9W$nO2S;|!xc%}!$>8'i2o2G!%_B$o!$<&BQ;9Q!#P{$;;Q!#OP%AQ;A!#zV$1k!#OD+!sJ$<Q;?!sJ&!tP%oO2Q5L!sQ-!sH%1Q;=Q;>!sQ0sO2S;~Q:!t#/=Q;>g02C`!#XP0!$nm%1!#QM$E:g02F5S<0!#SI&2S<!zt$!s8+g02GNO2S<2O2S<3!#S/+!sH+!''>%^O3S<!%Nq%<3Q<4!tq0xO2S<5Q;f!tq,<!tY$<1Q<2!sT,;]Q2@!#>z$<6!sR&!{S%f0!sR,!#CB,!y^+{O2S<7O!#CE&IQ<7O3S<8eQ<8!&Eg:AO2S<9!um%:!#CT-<:O1S<;O!%&f&8MO1S<<!#@[-<<O!$i8>DO2S<=O1S<>!#C~;p+01CO!%&}5CO!$i+8E!$;yD3xfO!#AN,fO!#AM0fQ!#P:$<?O2S<@!sm0!#D[16|!#B>-6|!#B>18_!#D<N!v8-MO2S<AO1S<B!vn0B!vn2!&F+%!vW5!%0^-N!%0^&<C!t|/<C!t|3Y!#D/N!%\94!#Az$!#BT'6df4Q6b!%[h^!#S#D!%|@'!%\:_!#=ED!%+;+!%\d/!%[9pS<DQ!%YL1p!&8-$Q12Q8f!$ya'6~!#9F1P!#9F&6~!s8-8f!s0$f[fdftp+01O!%Ygk!#8y;!u2$A!z8&@!#~;$6!%L`'!#4C1AO1Q<;O2S<!#_]+JQ<EO3S<FeQ<!#_Z0!%Ck$S<G!#44/GO!%7q+!|P-CO2S<HO1S<I!|P0!%p43@!$R+$<J!#41?D!#416D!#419F!#41GP!#41-P!#411R!#3?6!#Q`48{O1S<K!~50K!~53a!#43N99O1S<L!vR0L!#3|2~!vJ:8b!tX/8b!tX2!#4C-Q!#4C'M!#6l%N!#4#3Q1!s%=!%9q2!&?'&!&>x&Q4SQ!%\=$!$g?O_!$g,>?!#PO/!%9R,!#Pz,;q!%\um7J!#P9+4pQ7LO3S<O!#LGI8!$dQf4|!%Z3$<PQ4ng02HIS<QQ!#M|%l!ug$3O2O3S<R!#N-ar!#7,ApQ!%];'3]O2S<!#8H&!tA]y!#QaH!#T{A9G!vJ&<OQ4p!&<%b!%`;H!$i|'O7S<T!u8aUQ4nQ<P!u,4!s[?;t!s[$R!#Ql~!#Ql&!$z9&!$hMA!#qj%2Ef5f6O2S<U!%KF'8!&5t46Q1VO2Q3rf5!{$%2Q11Q;uQ12f8!'Vn&;vQ1lf7!#:n$!%:-$f:!sR+b!sR%!$i-$!t8&!'%q$!'&i-;!'&$$<!tN$2Q;wQ3rf;!tB&!#5F/!s+I!$zk[f0Q6wfZQ6]!#Q$/6\!#Q$%<W!#:\%QO1Q1>g02Hl!#|7/6t!#7^$1?f?f@fKf\fefifup+01H!$zGk!#Q:FAQ;pQ;yO!#Li$!#Q-'p2X!&1v$pi2q2X!#Q:$q!$fdB!$g~Bi2r3_H!ss%ri2s2G!$&U$s!s_'11!t#9i2t3_H!s3%t!#Rh>!$h:'U!#S6C!$/DL:zQ!$-lC!#oKA!#3<?1!#_K0!$CWD2f0f0!{Y$!#oN$3kQ1AQ:ifAO2O1!$CIf!s+$!#rs0!$/@$:q!#3$'!}[%Q3q!#S}+jO2S<Xf4O2S<!#Lp$g02JCS<ZO2f0!}|$!sV&<XQ9vO2S<!#yC$Q<Z!$E^$012e!wau!s%%!$<r3!#?q$sf1Q6bO4S<\!wwJ!${8$WQ!#=U$55!':A&7I!%5J,5O3S<]!xCH!s+$!#7l%Q!#7,0!#5`%!$Jg$<^Q3r!$nS$!#5h$!&+s$<_!$I8&!#4}-f0Q;VfAQ:i!#xty!tn+:mQ:pO2Q:nO3Q8W!s<&<YQ3rQ9vf4!t|%!yL4;B!xi,!$<V%9df5O2S<`!#H5%!sP%!$_:&<a!sR$S<b!$6m2!$<p&<X!sP&cQ!$<%+!$<ZB5!sZ&d!$7uEvf3O6Q<cf2!$7u$!{L&S<eQ:yQ<Xf4Q3sQ!$GG$:`Q:bQ3xQ!$g&%S<f!#I6%9x!#MP4;CO1S<!&>R7<h!#w^%!$g&&S<i!sb&!s;%!#wa4o!$-G8<jQ3x!$`]%Q;b!#M=/:!#LI7!$->07!#uZ%:c!#KS/:d!#M,K:!#PQ/:!&A_5;UO1S<k!#M,9!$M+%!sf'!$,P2<5!tX7!$?1rO4O6!y^&<e!$Gr%!zG'3rQ1ZQ9!v0%S<lQ!yn,!zG;3r!zG%6!{\'!zD<!s\1!$Cx9Q:xQ<df4O6Q<l!zg+!|a%S<mg02KV!|x$Q3sO3!u@,m!u@&!$dZ&!#7{&m!%{2$S<nQ3sQ9kf2!$jC%sQ<nO2!sW+3rQ5Lf9O2S<o!sP&3!sP,oO2g02L6S<p!u7$!~m-!t5%qO2f;O2S<q!$J1/!#3:0<q!ud%!#3:,7o!s]%r!v\'!#9Z+qQ<r!v>'!#9W$f!#470;~f=O!$^@$Q!tf23rQ;Sf?O2S<s!t_>1AQ:g!sM%t!ti1<s!t_5tQ<s!t_24!tA1VfA!t_'!%$p&!#4O'u!u20<b!uw&2@Q8GO1S<vfCO2S<w!tF3f0Q<w!tE1!yo02Ef1!t1&x!t10!sg%2E!$m;&<y!s-&z!u\%<a!uT0y!zL,!t402<Q:~g02LPS<{!#<C$!s-&O2S<|!#=$$!s-$4KQ10f6!s-&2Q!+iJ'!#Vh$10O1g02M:g02MiS<}f0f1g02NXS<~!$D{$OBS=0!s1&lS=!$C6$4O2S=2Q!s4&!'dS'=3O3g02PVQ!$|s&=4O3S=5Q!si$Q!sz$Q=2Q=!y6$!s4%3!s4$O3S=6g02Q@S=7Q!'`y+2Q!%&c$^!#bS&Q1AQ2EQ3rg02RMS=8g02RjS=9g02SGS=:f1O:Q2;Q:~Q:!u:&Sh!|:$TP!vB&!uk$U8!tM$9g02U^S=;!t5:Q=8Q=9Q=:Q<}f0Q=5O<Q!sSL6O<O4i2u3lm!'bV$u!'c8$O7i2v7fv_lis!'b`$vi2w8hyp!s8,w!yM&2EQ1Af5f1!#4G'AQ<uQ<xO2O3S=<eQ=<!#>c%!sQ%6f2O2S==!wH&>!z@9!$n}$!|p12E!$Sk%!sa&?O2Q!#>Z2f6!sv2f0!#?'$=@Q!sW$!t0'Q1A!%;r%!t71S=A!sx2!#@Z2f7!sO&B!{f$!sV3Q==!sW0=B!t4$=@!sM+!$8%-y!$GX18G!xp%O2S=CO!#fW&CQ=CO3S=DeS=EQ=D!#fZ/;h!sU%FO1S=!$qR&1wQ=!&r@$=H!#cw%;YO1S=!&Wb%=!'<O%Q=!#fT58J!$C`8=K!#@#%|!#@#&=L!#@#+|!#@#6~!#@#8=MQ3xfG!x7&NQ6C!#@&/I!#5%%!sZ1O!$GE5<9O1S=!#g6$S=Q!uK'!#g:1Q<!sx9R!$u@9!$a^$S=S!sh&9!$m@28T!v>8TQ!$8Q&!#iB$2S=U!ti&V!ti'U!$8W:H!zE&!s{3!#H/$!#L@7!#L0S55!#K}-<]!#L8$!#Kze<^!%:b$AQ<_f1!$mz+!#Kh0f@Q<ZfD!#Kgy3qQ=!$Mr$g02VKS=XQ==Q3sQ!|B%=GQ=HQ=JQ=KQ=LQ=MQ=NQ!yk2=QQ!y'8=SQ=TQ=VQ=W!$]?t=YO3O6!#58%!#53&!$mM%=X!s8$Q!sJ&<zQ=Xf6!s8-1AQ<yQ=!#Sw$!wx%TQ3rQ;ffB!s:%!sI$5!s4$4O6i2x2E!#[2$xi2y2q!s2%y!#Y6$i2z1x!&f;012z000i2{2E!#Zh${i2|2q!s2%|!&fm6!sX%!tY$x!t_%!s+${!s2-!s>%{Q<[!u+-:rg02V!$xg$qg02WKQ:p!$bwP!#UvE!$6r;!#o}'9F!#o\G!#}J%!#oO'a!$A</=[!$A<36b!sH/f5!sC']!s_1\!%hfeQ7IQ!$@gL!$?s;6gO7S=]!$?v\4tO7S=^!#k+_;r!$?;f;_Q4z!$>fP!#[5%1!#5{-!#kog!%U8IY!%G_$2E!%Jc$O3Q6pQ5FQ12Q<U!%J-$1Q6q!$>2$2Q1^Q3r!#l0$!#j=E!#j'B!%|g5;V!$<L'<k!&fO-w!$%y&<k!$<A0U!#?h$_O1S=`!sP&fAQ;Vf=fCfLfTf\!&K<k!#8Z0!#b1p!$wtB!ycC9GQ9f!#<UA!$fs%!#8L$a!$wJk!#Wo2!#UW+1AQ:oQ:rO2Q3kQ:nO1O3S=beQ=b!#]h-g02W!th%!#`A$xf6!#HP'cO!$gu$!$i$&=!$WF'!$vM%=cO2S=dQ=c!+LF'2Q=cQ1^!sO+=dQ1!'g$%!$w&/:Af7!#AH'!sx$xQ<!%Ep/<!%Ep2!$fp%!#\44!#^`,Q!#F-'o!#F-6q!#F-7g02XN!tc$Vf:O2S=e!#=4$!#CY%e!#CY-!u4%8?f<!#CV7Q3xf;!v]&fQ7a!#Fv/=!#D/7g!#Fv58DO1S=h!so&!#aU&=hO!$g=3:PO1S=j!t$8k!#`C9!%4b$S=l!sp&:SO!#`F4hO1S=m!#G-7n!#G-'fyO2S=!$XY/=!$XY7f{O2S=!$XV6Q!#F}G!$+QVWQ7I!&`;+!#8iH!&8^%!s['!#8VN!#8%1!#GZ$!%wW&1f2O2f3!uq-!#lN4!#rV$=pQ=IO2O1f=!s8+fE!s7$A!%%S%B!#37c!#y<%i2}3z!+39%}i2~3H!s3&~!s+$!#yV10Q2=Q2>!#X#$Q2=O2!$v@%2=f1f0O4g02Y?!#{]&3g02ZW!$Iv0!%]h%6!$QS&AQ!$xmJG!$x=;=qO2S=r!#Kf$!s}&f2g02\0S=s!,J[&!t8$;6O2S=tO!%?F&!sE'O!sb,=rf3!so/3Q=sf!+[f$!s_1!+^6'!%fK&;|Q<g!&s>&!sb$4Q=s!&U-%;}O!'j2'=r!$U1,1Af6Q=s!'|u%!t115!t1'!sP'7Q=s!&Tc%!sP1!&Tw1!}$%rO2S=uQ8?!&t`&!sj$8Q=sf7!v3'=u!'8F&!$AR%Af9Q=s!'{l%!t319O!%R^$]IS=v!xF1Q4QQ6`Q;2Q;7!#XN/u!#XN1:!,F3$1O2S=wO!#XN&?Q=wO3S=xeQ=xg02^bS=yg02_MS=z!t&%O2S={!$|#&3!'Dx$=|O2S=}g02_e!&bU%=!$UK$lg02`JQ4QQ1^Q:xQ6`Q=|!tg&=|O2O<S=~!#Y\/:P!tc$>0!$A8->0O1S>!$A;%;V!#:;-;V!#611<v!#:;<x!#:;3x!#:;6z!$k#;!$J|%6:!#9E/E!#6L6!#9B1<6!#7B-<6!#974;kO1!so8!$@U9<9O1S>!%Tx/>2!#964<HO!'ol:!#Xa'BO2S>3!to/>3!#Y5:D!#<]8!#CAe!$;@$!y,$!#CIA=}!%dw'>!#70$!#CAe!#7z%hQ5@Q24Q;!z2$5Q25Q;0Q;8Q4QO3O2S>6Q5@Q!s?/6`!s?%7O:g02`lg02bCS>!$,&$0Q;2O3g02b`S>9!s9-Q!sG,7O3Q!sB,7O3O4S>:!}v0vO1Q>!|#$;!}d+@Q>;O3S><eQ><Q3uQ=_!|C+=`!|;&!&[;%;g!y-0;i!|3=y!|34y!|37{!$IxGF!yk-fF!yj1fH!y_7!$Ix1;y!zU/;y!#bO2<!|AP=O1S>=!|A0=!|A56S!|A<!$IV-E!$IV&>>!|I0>!tr28!$LX7!$Rg8!'JA%6z!&MJ+T!$Rg1G!#Ol&8T!s8-6z!s0$fRf[fk!#dD$!$Rg~!$Rg0fv!$Rd=fwO1!zN$S>?!zz+AQ>?O3S>@eQ>@!#8O0R!#8O$A!#8O/!&t:$3x!#8,&!sA&<!%lN2=I!{?=z!{?4z!{?7|!{?E!#cW$!zh/!#cW@!yO2F!yO+B!yO0BO!$P[<H!sZ+!#9z$S>DO2S>E!tr/g02c=S>F!z0'Q8PQ9hO1S>G!#G1%>C!ww%Q3sQ3qQ!sr&O2Q>D!#gr%!sm&^S>H!sE%Q5@g02dEg02dkO2S>IQ=aeS>J!$gj$>EQ1lQ>D!so'=7g02eQS>K!u50I!&@1&!u2%LeQ>LQ>FQ8!%yj%!%~4&Q2D!#Q]$1S>M!s9&9!,7v'DQ3qQ9!}R'Q1Z!s3'S>N!u6,Q>H!s>%Q>I!#@8%2DO2eS>O!+7&+^Q>!%]v%>N!sv'=7Q>KQ2IQ8`!~_&S>PeQ>PQ>FQ!+nm&>QQ8PQ:KO!%>+'?!tm&1\Q3q!sN'O2Q1]!tb,S>RQ>H!%i_%>IQ4AeO3S>SQ11Q4>!tt$]!s^&S>T!tX&!tA+UeS>VQ>U!vP$!%';%!xB+6t!xB06!$%f$S>W!v@%!s6+X!v@1!s>$Q!x5'!v1&X!v1&X!x=,Q>KQ7!$0E%>YeQ>YQ>Ff\!tS1f]!tR/f!%8l&Q1Z!s2&S>Z!tM0!s=$!tL3Z!tL&Z!tL0f!#ZK%>[eQ>[Q>F!#5L%V!~,'8PQ:0O1S>\!yZ'!sF$W!#}$+!w_$!s<,!~<%Q!$]c'!s:'S>]!vB1!sE/!yc,3\!yc$^!u20]!u2&]!t+'!yc&!sh$X!t/+_eQ>_!u:$@Q8g!y|&Q!{Q+!$`o0!,6I$>`!{e0>`!{e-!s3&S>a!u/1!s>$Q!{V2a!tq&a!{V18y!sj&beQ>b!&:dN!s%4!&V?:!%/A%!'v/3!s%875O1O1S>c!#Ph'>dO1S>eO1S>fO1S>gO1S>!#||$>i!s}&>cO2S>j!$^J$!%0^3!#R947k!#Qq,>!'SW$>lQ>i!%1&+!#ws$9!s+$:!sW%2S>m!t?'hO2!t:27l!sB'fO2S>nO3S>o!sH:eO2O3S>p!sE384!u7J!s%e>kO1!s$Z2!+`U%!uK+!&K&%S>qO!&K31!y&<!u~%gO2S>r!uj+!vN<d!vN%s!sE3!%6?37lQ8kO3Q7m!ta't!$dO5!&LjE!#t#&B!%mI%AO2O4f4Q7@!'{B9>O2S>uf9!s5&B!sV$6!$dq7!sc5=O2!$eQ-S>v!#tg+!sG$@O2S>wfB!sv0!'{[6?O2S>xf:!#uY,7Q7B!%7_I!s=99~!#r/Ix!$N',!$fR$m!+7M+9HO1S>y!|F$7D!#rJ,!#srC!td:g!tdI!%9E%!td-9f!+93,C!&aC$>z!~?%{!'xn0!tl~!tl%8;!tl=6Q1nO!'/j$!&Mv,!taE7Q!#xY_6i!$k[,xQ7PO3S>|!#xgI!$k[Cg02foS>}!tfU!$0-%S!$kw$>~Q4nQ7F!tf+!saFF!$lA&6O2S?0O3S?1!$|S/O!$mif7VQ4|O3S?2Q4nQ?!&U2g!u72=qO!&W8&!&X7g!$q>$!%nk'!sraG!sr0S?3!suaD!tiQ!%&H[!,-='!#5;C4nQ!$qSe!#^QA!+#n'>z!#^Q+!%X39DO!$rEn>|Q4x!'/}iL!x'P!$rHg>~!u0hS!$/6gs!wy;E!wy0!#5eV!$tQ$!~^+S?4!sVA!#4=$!%G}'6i!#9H+!+,35!s$9!$uNu!&_A/i305__x13pB0130i31!s5$4!s5$1i32!s5$5!s5$2i33!s5$6!s5$3i34!s5$!t[$34i35!s5$!td$3!,0'$!&quL!s%=:!#UP%f9!#Pn'fBO2f<!#NB,9j!sJ&4!#Rw'!sJ$?O2S?5!sM4Q8uQ!s=-7_!t0+2E!+-/$!$x8+>!#_M+S?6!#ss'f<Q1VO2f!#^[&AfDQ;6!te&!#b$$vQ1AfE!#;B%!+f#'fFQ=!$['%!tD&F!%Be$?8Q!s%%!#PQ$3\!t&&fD!$y4&11Q6CfOO2Q1lf@!#aB%FfGO2fF!sG$!sc+1^!%K|%fB!$yE3A!$yE0G!+}0'2fHf!-;y&!%Lp+DO2f!uw$!'-x+fDQ2Ef!#ef'?9fF!+0=/GfH!t&$Q?9fIO!+0,`!s+e!$z~Z!&ed33!st$31!s+$2!s+$3!s+$4!s+$5!sP$!&wI-p+01]!%N[+!%B-/]O2S?:O1S?;!#h?$!#Y%']!#Y_&3qQ2@Q!sK%!#k>$Q!$\Q$!#`u']!wI+!$01$Q;4Q1ZQ!sT'1ZQ!s?'!#Ys'!t++?;!#z@/?!,q`%!sM-!sp%!#f}$>ffQ=sfaO1fbQ?<!uP&?f6f<fEfSfTfUfVfXf\fcfdfgfhfqfuf}p+01Bp+01Tp+01Xp+01\OXpB212B!'SG0!uI'\!uI+>!#Z=1\!#|/$fa!y~+aQ=s!,\>&AQ?>fe!z'%ei363H20pB2136i373H19!s3$7i383H18!s3$8i393H17!s3$9i3:3H16!s3$:i3;3H15!s3$;i3<3H14!s3$<i3=3H13!s3$=i3>3H12!s3$>i3?3H11!s3$?i3@3H1!tP%@i3A2H!tO%Ai3B2H!tN%Bi3C2H!tM%Ci3D2H!tL%Di3E2H!tK%Ei3F2H!tJ%Fi3G2H!tI%Gi3H2H!tH%Hi3I2H!tG%Ii3J2H!tF%!#mq$!#nIw!s+$T!x0,:[Q=j!#5S$!#5u'=s!+{o+:[f@!wb&!sa$!,A'$Ui3K1YpB013K!%%2'!%&39i3L1X!sQ$L!%$bAgi3M3Hin!sS$Mi3N1k!s1$Ni3O1f!s1$OQ!$'P?!$A\$=yQ={Q=}Q=~!$Ahk!#|,u>6Q>7O:Q>:!$vo/<fQ<hQ<iQ<j!#xs2!$u9$Q8x!#xl/!#x$7!#xl1!$u8%!s[&:d!#pO1!%|~%!#xlF!$u0%!sb&<k!#s^1!%|d%!#x_<fx!#3-'?!tb/??!#r39fz!sW+@!tt7!#xn4f!,af%;i!#xk'=m!$IV-z!#xh&=m!s5';ifzfFfOf_fy!#x_~!#x_2j!#x_>kO1Q:aO2S?AO!#?Z&5Q?AO3S?BeQ?B!%LB0AO1O2S?C!#x_-?C!#x_&!&Y]%!xq'A!x#25L!#x_<n!#x_3n!#x_6p!#x_EfQ=g!#x_0iQ!$C=7=lQ!$BU$!xv+y!xv+D!yO0D!yO;{!sW+!$3?$S?FO2S?G!tl0>FQ!yn&!#s0+?EQ!#s0-!se&O2Q?F!#mU0!s@$!#qT'?GQ1lQ?F!#qL/!t],|!#x%/?HeQ?HQ>FQ8K!#oC1;lQ!#o/-!%wH%O2Q;m!tM1!s@$!#n|';nQ1lQ;m!#nt0;!,jl%?IeQ?IQ>QQ>RQ>SQ>TQ!#v%'<>!uw2<J!uw0<J!uI'1Z!s3'S?J!t[1!s>$!#tX1?JO2!v2$J!v216T!sj&KeQ?KQ>F!%Qx&!#u~'Q!tO/!%_+%O2Q<?!#ut0Q!tB/<@Q1lQ<?!t:0!%R]%S?LeQ?L!#ul+!+jZ&Q!#ud1K!#ud7K!#ud5!s:'S?M!#ud6!sE%Q!#uU0?M!v/&M!#uU6L!sx+NeQ?N!#uU%<A!#uU39:!y80!'N4%O2Q9;!tY1!s@$!y8+9<Q1lQ9;!y812@Q6Z!#}^&?OeQ?O!#O]Y!#u,@>rQ!#s~5>lQ!#o=,!#sR$>mQ>n!#oQ+sQ!#p<+!#p:7>pQ>t!#nyV7Bf7Q>w!'<`9!'M@$!s1$>xf;!#mg-!#na3!#nE$!si+!#n-0>u!#m|/@!sp1!#n%~!#\G'!#n%1>{O3Q8o!#mq~!#mqK;5!#k~T!t\b!#ma77FO3Q7H!tTO!&'D`4|!$iMO!%Y{D!#mA\6i!#mA$?P!#jH1!saE7VQ!#m6$QQ4nQ!,,%'!uFE!#idbH!#kOl8o!#jXf7M!}@D!#j-g!'mz<B!#iTo;rQ7L!#iTh4p!#iT~!#iT8?P!u0g6i!#iT~hfC!#iTF!#i#CQ!#i#/4|!#i#Q!#h{~!'I>&30!s+$1!s+$2!s+$!%2_$!#h9`!#h3'8!#C='f@!#e|$!#h3?@!+nC$S?R!#h38!s=,7a!t0+2Ef;!#i5$Q!#gx'<V!'J_$2!$\:$;6!tK&!%4Z+!#gK$SQ!s%%!#gK'!'s`$fA!#gK-=fKO2Q1lf>!#P-%CfDO2f!-u:$!sc%64Q12f@!#gD3?!#gD0D!#gD,E!']e$!#gD/BO!'m:$!#gD-B!t@$!#ML'T!tJ$E!t3%?7Q1AQ?T!#i#$!#g>~!#g>7!#g2~3p!#f~6Q!#f~$6w!#I|+!+0j'>WQ3qQ!%su%Q>XQ<N!#J6+!sL+6]Q!%d80ZQ6!-h1&>fZQ;4!%d7-!#eg0WfXf[!%dE%q!%dG%p+01Lp+01PO!%,L$!#e`,8Y!+30$;!$ed%=t!s<%fYO!#`L+!,uO$!,uD$!,u9$!,u-$3:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$!#cW~!#cW-<[!uw/<Y!up+24O<i3P3HmupB213Pi3Q3Hrb!s3$Qi3R3Ha!s@%Ri3S5!'C<'3SO4O4Q3`eg02gS!#bY,1Wp,2HAp,7R_gran!w6$1AQ1!-B|0>y!$=b&S?U!'#c$!sE,o!s@'V!#iw$Q?V!,y+t!+e>9!%1e+6b!#L<,=[f5Q!%1%$S?W!#KaB!%/qD!%/RD!+TeE!#<B<!&J;/!#>Q?!+o+41!$2@%?UO2!,+:'!s9&VO2S?X!%c^%S?Y!#J1'!#;vc!&FwR1Q6of5O2S?ZQ!,K4$7O2S?[!s@$qf9O2S?\!#8&14!#zD&2!#;8$1Af4Q!z='?V!+/N$S?]!#7l?!%/wO!s+$Af0Q5K!,v58foQ1e!,v2%n!%/J_K!|1~1Q!{Z~!{Zg4~Q!-#7R?YQ?XO!'h$-1Q5T!%7g3!{9~!{92?ZQ?[Q!zs$f;!zb&!,~P-?]!}6$!zt%1P!#?SA!zeZ[!ze~!ze%O9Q3aeO!#v/$ii3T3HcspB013!%xvC!sY$Ui3U2W!$1$$U!%xBBi3V2W!$1c$V!sREW2W!$2F$W!sREX2W!$3%$X!%ynGn!sxEY2W!#I{$Y!%zBB!u~'Z2HR!sX$Z!t+Bt!sLH!%{hI!sL$ji3[2P!#Ku$[!#{1D\2P!uR%\!t+Ci3]2Hc!sR$!'f&$0o").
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
  ltac2:(KReplay.run1z (kr_t_ArtSS ()) [] "#$sxp%1p%2p%3p%4p'2g00nUS10g02hgS11g0000S12Q12g009eS13g00gbQ11O1g00hDQ11g02j@p,2ΣO1f3O3g00iBQ11f2O2!s4$0iS14g01DWS15g02kUS16f3O1O!sJ$Q14g008FS17f3!s7%7Q15Q16f4O!t6$1G_S18g02lkS19g02nAS1:!sD'01ES1;g009@S1<Q!s%$g001cS1=O1O1S1>O1S1?O1S1@O2O2O2g02oV!u%$p,1mp,2HAf6f5f2O6g000NS1AQ1AQ14Q!t#$2HS1BQ!t&'!s%7B!s%1!tF$O1S1C!s/%!s$7S1DQ1:f5O1!uy$!s2&Q1;!t7@!s%P!ui$E!t;%F!tD'G!s/'H!tX,I!ti3J!s3/KO!w[$Ag02=BS1Lg005[S1M!xb&Q16!u0%9!uF'1S1NO3!sX%`lS1O!sI+Ng02:KQ!sb+O1S1P!ujLB!s/4!s5+!s8%=!u>1!s$ES1QO4!xY$3!{J%:?S1RQ1N!tb$HO1S1SO!s>$_S1TO3!wo$7!u#IB!t^@S1Ug030mS1V!vU+O2Q1N!z`%!w9&!zD'!yA$6!yA-6O1Q!w_+Q1LQ!wU06!wU+6!t:%W!wU$Q!wP%!sD$WQ1PQ!ut0Q1R!s=$SO2Q!ub/UQ!tq%6!tq'W!to'g01>mS1Xp,1Wf6f5O3f0!u$08!u$-8!u$@9!u$+9!u$%Y!u$/!sD$Y!u$9Y!u$=9!u$'Y!vq0!tI2:!tI+:!tI%Z!tI/!sD$Z!tI9Z!tI=:!tI'Z!tG'!vD%:f9!vD%!tS2<!tS+<!s`$!|L%0T6S1[Q1TQ16f=!sw%!tO/!s;$!tS/A!tV'!s@&!sx$!zD%2S1\g00R]!}41]!sz$g00[QS1^!se$\g02>\S1_!x&$g02@;S1`!tQ+O2Q!sO'!{o$IO1S1a!sR'A[S1b!sR-!w>-!vn$>!te+>!tO%c!vz9c!vz=>!vz'c!vz1>f=O3pB1000f0Q!vV+?!vV7@!vV<@!to+@!vV'dQ!vE&!uo'dQ!v;&Q!v6%@!v61dQ!v-&Q!v%%@!v%4!tX-A!tX<A!tX+A!tX'e!tX3e!tX2A!tX1e!tX2A!tX,!wY,B!t6+B!wY%f!wY9f!wY=B!wY'f!wY1BfA!wY/!um-C!um<D!t]+D!um'g!um3g!um2D!um1g!um2D!um2!t9'E!t9+E!t9'h!t93h!t92E!t91h!t92!sE&!v~/F!t4+F!v~%i!v~9i!v~=F!v~'i!v~1FfE!v~/!uN'G!t@+G!s_'!uK1!sL$H!sL+H!ut'j!uc2H!uc1j!uc2H!uc0!t%-I!t%+I!t%'k!t%2I!t%1k!t%2!sE+!vd'J!sy+J!vd%l!vd9l!vd=J!v''l!vd1JfI!vd/!u>-K!tC+K!sb'!u;0K!u;1!sZ$L!sZ+L!sZ'!uP0L!uP3M!sW+M!uP%m!uP9m!uP=M!t8'm!z;3N!t'+N!t'%n!t'9n!t'=N!t''n!vS/NfM!#:h$!t5$P!t5+PO1O1!t29!sF$Q!tU%o!t>=Q!t>'o!uA+!si1R!si%p!si=R!si'p!u#,RfQ!u#%!ss1T!t~%!sp;U!sp'9!s4-g032ES1qQ16fV!sd$g01I>S1r!s8,!xa&T!s8&!s5,SO2S1s!s4'RQ16fX!sX&O2!zD%!s+%g02XNS1t!tJ&W!ul%uQ1@!ss,u!s1,@O2S1v!s4'8!s\&Y!s\%w!sF&x!t11Q1r!sN&X!sN%y!u00yO2S1zQ!t|0!sT$Z!sT%{!u+80n5S1|g01K[S1}O1g00mUS1~Q!s3%1R=S20Q12!s3%[S21!s3'VKS22g01S]S23!s;'THS24g01TgS25Q25g01UGS26g01VoS27Q12g01WZS28!xG$TO2S29g01mTS2:Q!s<&SO2O4g01YGS2;O7g01]4Q!t3&Q26O2S2<g01]VS2=f0f2g01^HS2>g00k<S2?g01^bS2@O2S2Ag01_n!t;%f1O3S2BO4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2!#@-&SO2S2Cf0i237__arith!sG$3S2Di246__sat4!s9$4i25!s6%5!s6$5i26!s6%6!s6$6fBg021j!tg$2!{N'Sg013US2Ef0!xr%2FO3i271zpB012!#L;$GO1S2GQ2>Q12Q2EQ2GQ!#S2%4S2HO5!#=Q/!{F$@!|>+qQ1uQ1S!ya$6fW!{c4W!{c%!{X1Y!{X8Q1tQ1y!t'&zQ!{40{!t`&!z}4w!t>0w!t:3!zn$[!zn$2I!tB8!u-$Z!uK+!u-'Z!u-%v!u-0\!sM&!sj22D!wh%!w^%!wT%i28!wd%7!s6$8f2Q!vi2u!ve/!#Y[$1k^S2J!sJ%f0!sA$S2KO1S2L!#5_-f2f1!s`&g01nYS2Mf2f3!td'S2NQ2Mf!#YU%!sZ'!#YS%!sy$O!u/'OQ2Mf3f4!sa'g01o9f2f1f0O3f1n20010!s#$12!s-%0pB0000i291b!yY$9i2:1a!s1$:S2P!z=&2LQ2N!vC+129!s+$:S2Qf0!xp+@Q1|!~u$Q!~}&Q!~x&Q!~s,o]!}^,4Q!~a$Q26Q22!s=97!tK$!~S%!{U$Rg01j7S2SQ29O4Q2;O7O6S2TQ2<Q!~J%Q2!vx$!~C$_Bf0!vF$2@O3dQ2BO4S2U!~3%!~#%!}v'!vu%@!vo&Vg020A!wE'Wf0!}|'Xf2O4Q2M!sQ$!um$O2Q2PQ!u~$2IQ1@Q2Xf3!sJ+2IO2g02L6S2Y!~$16f]O1Q2FO3!}p'!s>%7!|-$7!sG'!{X%]!{X%ZO!u}%g02JCS2[O!sV%!sY%!sV&@O2Q!s@%8Q2Z!vT&\O2O3f!tM1_!tM&Q!th3!t@$a!t@%]!tpAaO1Q2]!td&Q!t_4a!t_4]!#48&3f4!tA3c!tA%^!tA$g01n;S2_!xn$Ef5!u?&`!s[-!tV&f0!sf&e!sf%a!t]8!#6-'b!s>$S2c!t^$a!t^+!uZ&!t@+!u0%S2d!t@5Q2Ef6!sE&ef0!uu92e!sH&f!s?%2b!t4-1|g025FS2gg02LPS2h!{b&!s-%O2S2i!|U%2i!|E$K;S2jQ12f6Q!s-%2!|z$2O1O3O3!|~$!|n$2M:g02MiS2kf0f1g02NXS2lQ12g02OBS2m!s1&lS2!#;:$=O2S2oQ!s4&!#_]%2S2pO3g02PV!s=$!u?$qO3S2rQ!si$Q!sz$Q2oQ2qO3!s4'p!s4$O3S2sg02Q@S2t!}D-2Q\!ss$TQ1;!t5$!vi%g01H<S2ug02RMS2vg02RjS2wg02SGS2xf1O:!v$$gQ2g!u4%Sh!{j$TP!vL&!up$U8!tR$wg02U^S2y!t:7Q2uQ2vQ2wQ2xQ2kf0Q2rO<Q!sSLsO<O4i2;3lm!#>G$;!#3`$O7i2<7fv_lis!#>Q$<i2=8hyp!s8,=!y\&2EQ17f5!#8A$@!yI%2`Q2dO2O3S2zeQ2zg01l7!sS,6f2O2S2!#;{$S2|!zQ,2c!z0-Ef7!sx&!}&0Ef3!s=,S2}O2S2~!{W3{!sz,!|a$!|3$30Q!sP3f6!sO/Q17f7f3!t<&S3!vX$30Q2}!|a3!#4'-!sM%17f7!s]$f0!|$/rQ16fe!#?7%S3!#=Y,e!#?a6g!#?a7S33Q!#H9'f!~v$34!uv%35!sf&34O2S36Q!#H44h!sW%!vk%!t#38!#H4+g!sN%9!ty&:!t#'9O2S3;!#@G5i!sW%<!u$8=!v?$!s%%!#<50g01QAS3>!#?:$Q_S3?!vp$O2f1Q!s2%3O2O4S3@!#<X&!#<??g01ZmS3A!wR$A!s7%XdS3BQ!~o'3CQ!s4&!~o+3DO3S3E!s>'B!s>+FO3Q2SQ!su-Q3CQ!s=$3DO3!#=;%Q2<Q!#<h6i2>4__x1!xm$>i2?4__x2!s4$?i2@4__x!y1%@!v=-!z<-0f!tS$G!#sq'7!#>0$f1!yk%112>!s+$?!s+$@!{A$f6f:O3!#=j$!#Cq4!|C&!|>&3H!s-$g02VKS3I!s=$Q32Q33Q35Q38Q3:Q3=Q2X!so5S3JO3O6Q2fQ3If6!s_$!s8%18Q2|!}K%3I!}3$!sA,7Q2eQ3H!{~$6i2A1H!st$A!yZ&d!yZ%Kf0O6Q16fdO1f4O6i2B2E!vV%Bi2C2q!s2%Cf1f0O2i2D1x!#D+/112D000i2E2E!wC%Ei2F2q!s2%F!s]%!sX9G2M!vT%G!tg%i2H2M!x=%!ty+!wh%5!wX$!#Rp%yO2!#6X$!#x\$XO1O1!}&$!#JA$O2O3S3LeQ3Lp,6R_shad!#E0'7!s0+wO2S3MfXfWf2!#4j%1R!sG$!#KP+!w}$N!s8$!#S0%3O!#6k'2Q2K!#5Q/1T!yj-R!#?7%R!#Ki+!s^&T!#601!s]4Q1T!#>J+!sU/>!sU%O2Q3Of1O6Q3Nf2O6Q1RQ3M!ys'3L!uY,Q1@!#5^%!#Mo&S3P!#5^+Y!#5^6[!#5^9Q!sp$!#90%3R!sZ'{O!#L{1!yr$\!yr%S!#5O7TQ1t!#Fa$O2S3U!sb&2I!sp/2\!s\3VQ1rQ3S!u<&W!#5y&SO!#O?6^!tN%X!u@8Y!v2&!#Fd&S3Z!v2,]!#OE6_O!#OE6S3[!}d8!s+$8i2I!#ON$8!s6$IO4O6Q3PQ3QQ3RQ3TQ3UQ3VQ3WQ3YQ3ZQ3[!xL$!#Lf1!#7;$1O2!#Lh,S9S3\!#LkU9Q2:Q3C!#6F%S3]g01ZKS3^Q25!#87AQ29g01X=S3_!sh,O8!#72:!#7&$!uF$[!{4+4!#Xe$!va,12>!#OZ$_O1fOO2!sb$3!vn;!vd%g02C`!$'%0!#m>%A!#so$E:g02F5S3`!#t|&2S3aQ14Q!s8+g02GNO2S3bO2S3c!}1,!sH+Q1;Q1EO!#SR&S3dO2Q1AQ3cQ3d!u@$7!|9'!zu%]O2f0Q3c!sK$aQ3b!sN0!yU$!zV$_!zV%e!sZ&!v%%f0!sZ-!zX$bO!#X|2b!}a7d!}a8Q1rQ2^!#3D%!|[%^!{92!#Kt'!s^1tQ3K!s^/3K!s^08Q!#A1%!t>6a!t~/!#MP$!tz-!#@h%!s^516ffO!#YX2f!}97h!}98Q1!#@x9Q!#@P,!|;W3EQ3_g02HI!s4$F!#V9&;Q1JO1S3fO2!#?x'S3gQ!|S'3g!{|C!#?x$!#?p34Q3GQ2uf2Q!t&$!v,%7!#ZJ$S3hQ2uf3!sA&!|O/!#?x0g02Hl!#}_-Q37!v[&fPO4!|oG!zt,b!zt+bO!#qc$3i!zt$ei2J2_H!u9$Ji2K2X!uQ%Ki2L2X!#>6$L!#>66!#[n'12A!sF?212AfU!#;e&!#=~&Y!#=~$xO!vO'17fYfX!#Im$!#;i$fTQ15Q3MO1!#@c$2Q10g00o4!#OW$Q10O2g025f!s3%!tR$4g02Y?!vP'3g02ZW!$7j1!#^5$6!#3j$!t_$!$3cO!$$`$3j!vd$!s$6S3kO2S3lf!#o=&!uQ$2g02\0S3mf!#n$%!tE%QO2S3nO!#gO&!sE'O!sb,3lf3!so/3Q3mf2!sj$!s_1!#RP$!#tT0^O1Q3XO2f4!zA+4Q3mf3!tR%!sG$O2O2!#yM$3lf5!t9/6Q3m!$9q%!t915O!#u3+!sP$7Q3m!$4$%!sP1!$4<%!ta$3if8!tU+8Q3mf7!tU'b!tU/17f9Q3m!$2v%!sv19!s:%2Q33Q1r!#4p&Q!#Nm/RQ!#Na7Q1tQ39!sV&;!#5_0<!#5_937!#5_-37O!#@+6!xx$S3o!#5k<i!#5k3i!#5k6k!#5k7g02c=S3pQ3o!sk%2JQ2VO1S3q!#^e/k!tU%rQ!#WK$1@!uP$r!sx&!v5$!s3%S3s!#Lr%!t+&^S3t!sC%Q2>g02dEg02d!{+$u!#o$&@O2eS3v!$'L+TQ3s!w`%3s!t2'2tg02eQS3w!tb&l!~C%!tC$xeQ3xQ3pQ16fm!v/'!u:,6fnO1!u20!s9'!u6+!s7-S3y!u:,Q3t!sB,Q!ts2y!ts&y!ts,Q3wQ16fo!sr+zeQ3z!ti$!u+$pO!#x{'!#kl&Q1SQ1TO3O1S3{!w=0q!w=%|!u1'S!w=$|!x{&!w=$!s3%S3}!u%1!s>$Q3uQ2CeS3~!u+0}!u+&}!sn'!u+&!tA$r!tn+S40eQ40!vt&s!u+'!tq,6ft!vt,S!vt&t!sN&!vt+!s7'S41!vt4!sB%Q!tn14!z|$[Q41!tn26fu!sr+2eQ42!#;Z,!s%-2jQ1}g01LGS43g01M3S44!#Vo$OCS45!s1&lS4!#8E$@O2S47g01M\S48!sD%NES49Q!s%1g01NdS4!$<F$1S4;!s,%<O!uN$Q!t2$Q!t,$Q47Q!sp$Q4;O2S4=O3!s?4:O2O3O3O3g01PUS4>O!u0&Q4!sr2!tt%;Q1FO1O2S4?!si'<!tF5?Q!t;/!sP+9Q!u,$!t@&Q!t;$!#A<%!#fI'}O1Q3>Q12!s+1?Q12f5O2f4!#pg&O4f!sJ77O2f7!sJ-!s2-O4f!t&'!s:&f3!s627!sl&6O2O4O4O4!#BqB!#C0:TQ!#KkG3D!#\-'g01\Q!tZ$R!#\W&?!vx$!s3%3jO2S4@!#CI'O8!#CH+!#D\V!#]C$F!t9'>O2O3S4AQ3_!sB'!s?%CO2S4B!#D{&QO2S4CO3S4D!#]s&!tTe!t,+3k!ug%_Q3F!t,g4@Q!#v'-!srBg02foS4E!#HIYQ4B!#`~'!tc@DQ!#QI/!uYD3]!sH+!tk]!vo+S4F!tnBA!tn2O8!s$,!#JGLi2M4__x4!s4$Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$!#|c&!#6K2W!#8<$f2!#<,'!~l$7!#7r,!#B5$3!#D6$7f6!zl$!#?w%7f7!yt$!sC%!sp$9!$$=%!#Dy%f4!sw$9!sW+9!sf$f4!sj%[Q1T!#Dh$!sV'6f7O2!#Ct-f9O!#3?$!#@i/!s+>!#L{1!s+$M!s+$N!s+$O!s+$P!#_z%9Q1:fw!#8;$!$-S$Q1PQ18Q!s4'3mfLO1fM!s7$6fwO1f<fCfGfOfVfgO=!#Mb$!#Gb/vO!#MG&vO1O1O2fL!uF+LQ3m!$=m$!sP&O2O2ei2Q3H1!#XG$Qi2R3H1!xq%Ri2S3H1!y+%Si2T2H9!s2$Ti2U2H!#Nj$Ui2V2H!$+u$Vi2W2H!#O0$Wi2X2H!#OB$Xi2Y2H!#OT$Yi2Z2H!#Of$Zi2[2H!t-%[!#N0$!s+$!#Or/i2\!#]Y$!tJ%\i2]7!s6$!tg&]!#Oi&^1Y!s1$^!#O<&1!#O\9i2_1X!s1$_!#Og'1!sQ3i2`2a!t0%`i2a3Hin!sY$ai2b2k'!s2$bi2c1f!s1$c!#_<A3pQ3X!#Dk13e!#Fs0e!#Fs-!#|^%4H!#B\1e!#D[44H!#@e%H!#D[1!xu$`!#FK+4IeQ4I!#BU%a!#FK6b!#FK4b!#FK2!s7'S4J!#BU3b!#FK64J!tn&J!#FK3c!sr+KeQ4K!vE$K!#D<12a!#D8/!#[+%!t]%!s3&S4L!tY1!s>$!#D+2L!tU&L!#D+034!sj&MeQ4M!v<&g!#Ek6h!#Ek4h!#Ek2!s7'S4N!v<4h!#Ek7N!te&N!#Ek3i!sr+OeQ4O!#6=,!#\VS!#9]9!#90B!#?:'4C!#=\%!#9;+S4P!#:d+P!#\`Y!#Si$!#uF%!#Vq$!#7K$0!vr%!sF%h!#VK$!#VH%!sF$1O!#\s?Q1PQ3rQ!#QU$fJ!#\e&!#6%/jO1Q3oO2Q1P!t+%3n!s=&O2O2e!sX$Q!s+$R!s+$S!s+$T!s+$!u^%V!s+$W!s+$!#kJ$Y!s+$Z!s+$!#5%;!s+$\!s+$]O<i2d1E!s3$d!s+$!#t6$!#]p'e2M!va%e!#]dBi2f2H!#4=$f!#5Z'1!sR;g2G!#=R$gi2h2G!#=l$h!t221!s^5i2G!#rj$i!#6;1!sR6j2G!u2%j!sREk2G!#`D$k!sRC!#7[<!sr'l2H!#7T$l!u~?!#8%$m2H!tr%mi2n2H!tR%ni2o2Hk!s2$oi2p1!su%p!s+$:i2q1s!s1$qi2r1!sM%ro").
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
  assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x623cf8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
  pose proof (geo_grant Σ m HA (l_FSB L) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & _ & _ & G5).
  pose proof (rta_sp0_range Σ m HA) as SPR.
  apply (R_shad 0x10000 SEGTOP_A); [reflexivity | reflexivity | lia | unfold rtA_sp0, l_ACEIL, SEGTOP_A, STACK_WIN in *; lia | | | |].
  - unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia.
  - (* the bound as the quotient it is (no bare shadow index: a relocation pass would move it as an address) *)
    unfold shad, SEGTOP_A. remember (0x624000 / 8) as q eqn:Eq.
    assert (E : 8 * q = 0x624000) by (subst q; reflexivity).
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

Lemma ART_ss_update : forall W Σ (m m' : mem) v, ART_A Σ m -> munch W m m' -> wmono asegs m m' -> art_avoid_ss W Σ ->
  l_ACEIL (lay Σ) <= 2 ^ 47 - 8 * Z.of_nat (length v) ->
  bytes_at asegs m' (shad (l_ACEIL (lay Σ))) (zrun ((2 ^ 47 - 8 * Z.of_nat (length v) - l_ACEIL (lay Σ)) / 8) ++ v) ->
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
