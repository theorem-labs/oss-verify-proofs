(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/RT_freeSA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 296 lines of code is new or changed and 4 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA RT_freeS RT_drain_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeSA () := KReplay.lz_vm "#$$:C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B7RT_geo0:geo_of_ART!t/y6!t/$k!t'ufkit6fk_prbI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!s]+7Numbers7BinNums1Z01!u$q8RT_state5l_PRB!t'z3lay!uh>e!sB<3add!v,@2!sD=8positive!sKI1!sKG3!v?z7l_ACEIL!t,uiface8SEGTOP_A!u5z4l_SB!x3=pow!tGq6Layout@K_HIGH_SHADOW_hi!uU{s_mb!t&|msz!},{s_n!#4272or00!wYx?K_LOW!wX'lo!#3W{_T!#5_|DNB!t'}SS!t'r;R_glue_defs3ru8!}>=div!tIpA6Shadow3SHB!t#x4shad!{$9eq00I!#8h>!#<Q<6modu!zYs6RT_sep9geo_gran!#=\,!}/21!uG29Datatypes4prod00K!sFA1C4!uO&5Lists4List2In!s]=list02!{9}PA!|>~TCX!~H~TV!t'}FSB!wZB1K!{B;!#Cmz>startup!zb%s!t4z8!t+$!#H,s<RT_drain_kit6dk_map!|[<3nat!#3%-!sE26option00!|\79nth_errorK!sfC1I!yVzsecst!#=<r!#>Y,ecC!z;73not!tBq!#M'-map!|~{apart!x],!x<%7ListDef6Forall00C!yE<fst!sC=sndK!z#@2!sEA1!vqy8fk_aceil!#9c;!#8Dz9layou!~Au!t/+7regs_wf!t,z6sec!t+}5f!u1$!#?g;of_na!z,=6length!vx{SEC_MA!#<Dz8sec_nresI!#;B@!#50z5pg_dn!t'~u!#4qz2aw!#7975proj!#C|7=!#5,$_f!s,$!sH7<!#:h'_!#DP3!#\~,1!#JS<mul!sC<Bdiv_le_lower_bound!sR<>pow_pos_nonneg!#IL74True!#I0=:pow!sf&!uc+9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!x;$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|s=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#N3>!sF$1!t@A=!t@0C!y7<4find!yt@2!yVF8!w-I3!wxE2!#F^C2!skE5!sIE3!}eCdiv!}e1K!w6@!}e03!v,D5Psatz!uB8!s{;2!s{K6!s{N1!xi@3!#8L78eq_ind_r!#5l;7mod_mul!yPF7!yPI1!#7D75Fals!#7E>8mul_comm!#;gp!#YQ%7mod8_of!#S:9x01!v^86!v^%!#=JtfreeA:shad_add8'!wf=add_mod!#Izx<fk_!tS$mono!u\z7!t/$l!t,~ad_hi!#3ND7!#q[<1N02!wI=div_pos!#Ha<divid!#t7<:mod_!sJ%!#bn9x!|#>!tM$mo!#AS<=mod_pos!#Az$!#:J;:comparison!#:P=!sL/2K!#BF<!#QKo3Lib9LiaTuning9zify_done!#4CE6!#6iJ4!y7>3Pol!#wj>1Z03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Lemma ss_stk_wmono : forall (m m' : mem) lo hi, stk bsegs m lo hi -> wmono bsegs m m' -> img_hull_hi <= lo -> stk bsegs m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM Hi. split; [lia|]. split; [lia|]. intros x Hx.
  pose proof (proj1 (H x Hx)) as X. pose proof (WM (wa x) X) as X'. split; [exact X'|].
  unfold mrd. unfold wview in X'. destruct (m' (wa x)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. apply X'. rewrite find_segment_above; [reflexivity| rewrite wa_unsigned by lia; lia|].
  rewrite wa_unsigned by lia. apply (forallb_mono_top bsegs img_hull_hi); [lia | exact asegs_top].
Qed.

Lemma map_upd' : forall {X Y} (f : X -> Y) (l : list X) i x, map f (upd l i x) = upd (map f l) i (f x).
Proof. intros X Y f l. induction l as [|y l IH]; intros [|i] x; cbn; [reflexivity | reflexivity | reflexivity | f_equal; apply IH]. Qed.

Lemma upd_nth_id : forall {X} (l : list X) i x, nth_error l i = Some x -> upd l i x = l.
Proof. intros X l. induction l as [|y l IH]; intros [|i] x H; cbn in *; try discriminate; [injection H as ->; reflexivity | f_equal; exact (IH i x H)]. Qed.

Lemma sec_rep_fs : forall Σ k s D' (m : mem), nth_error (sec Σ) k = Some s -> sec_rep Σ m -> sec_rep (free_s Σ k s D') m.
Proof.
  intros Σ k s D' m Hk H. unfold sec_rep, free_s in *. cbn [sec sec_nres lay] in *. rewrite upd_length.
  rewrite map_upd'. rewrite (upd_nth_id (map (fun s0 => Z_to_bv 64 (s_mb s0)) (sec Σ)) k (Z_to_bv 64 (s_mb s))) by (rewrite nth_error_map, Hk; reflexivity).
  exact H.
Qed.

Section SegAS.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hq : s_quar s = false.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation MB := (s_mb s).
#[local] Notation MSZ := (smsz (s_n s)).
#[local] Notation n := (s_n s).
#[local] Notation M := (s_mb s + 6128).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).
#[local] Notation TZ := [(l_T (lay Σ) + 2824, l_T (lay Σ) + 2840)].

Let HG : geo_ok Σ := geo_of_ART Σ m HA.

Lemma ss_geo :
  0 < PRB /\ SEGTOP_A <= PRB /\ K_HIGH_SHADOW_hi <= PRB /\ PRB + 0x2000011000 <= l_ACEIL L /\ PRB <= SB /\ SB + 2 ^ 37 + 4096 <= PRB + 0x2000011000
  /\ 0 < MB /\ MB + MSZ <= l_ACEIL L /\ (MB + MSZ <= 0x10000 \/ SEGTOP_A <= MB)
  /\ (MB + MSZ <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= MB) /\ (MB + MSZ <= PRB \/ PRB + 0x2000011000 <= MB)
  /\ (MB + MSZ <= T \/ T + 4096 <= MB) /\ (MB + MSZ <= DNB \/ DNB + 0x100000 <= MB) /\ (MB + MSZ <= SSB \/ SSB + 0x800000 <= MB)
  /\ 64513 <= n /\ 6144 + ru8 n <= MSZ /\ n <= ru8 n /\ 8 <= ru8 n /\ 0 <= ru8 n / 8
  /\ SHB <= shad MB /\ shad MB <= shad (M + 16) /\ shad (M + 16) + ru8 n / 8 <= shad (MB + MSZ) /\ shad (MB + MSZ) <= 2 ^ 44 + SHB
  /\ 0 < T /\ T + 4096 <= l_ACEIL L /\ 0 < DNB /\ SEGTOP_A <= DNB /\ DNB + 2 ^ 20 <= l_ACEIL L /\ 0 < SSB /\ SEGTOP_A <= SSB
  /\ SSB + 2 ^ 23 <= l_ACEIL L /\ 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47 /\ M mod 16 = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_freeSA ()) [] "#'i4p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,2Σp,1mp,2HAO3g001QS1!s>%O1g002n!s2$f0O2g004KS11g004fS12g005BS13g005`g007=S14!s`&O1S15O2S16Q!sW$8XS17g0094S18Q15g009QS19g009oS1:Q!s%Cg00:TS1;!s:-;Q!s^F!s%;g00;9S1<!ty%=O1S1>O1S1?O1!s$%S1@O1S1A!s4'BO1S1CO1S1D!s7%E!sP,F!s1'!s$?S1GO2S1Hg00;^Q!vH0IO2S1JQ11Q!vC$==S1KQ!v^%L!s<%!vQ%>]!s^1MO2S1N!sE$8!s%$Mg00@9S1OQ19!u^$!uV&P!s6$!vO%;Q!ue%Q!sA%RO1S1SO2S1TO2!sM$!u`$UO2Q1HO2S1VO2S1WO2S1XO2S1YO2!ta$6Q1Y!s/'1Q!tv'g00@VS1Z!u4&[!s<$!uP%N!s+$V!s+$2Q!yM$B<S1\p,1sO1O2S1]!ub'8Q!s='g00CXS1^g00E4S1_!sS&1S1`O2S1aQ!vZ%b!y|%FOS1c!sh$a!u@$EO1S1dO2S1e!s<$K!s~+O2O2S1f!t?$!sX&g00FiS1gO2!s6$Z!sR2h!sR/!uU$!s1$H!sM2i!sy2HN!wy1j!s^&8Q1jQ1UO2S1k!si2l!si2Ii!si1m!si,m!u]$FO1S1nO2S1o!sq2p!sq2KF!sq1q!sq,q!yI'!s%%!{9&S1rO1S1sO2S1t!t'2u!wu'9!}BC;!s%1!zS&v!t1'wO!|?:xQ!x`+2S1y!y5-9!t>@!tD+!t8&z!s,%{!t27|g00LcQ!yq/}O2Q!yv%~!tA'!sD&Q1}O2S20!up->O1S2!s?'2!s?'3g00NAS23Q1}Q21O2S24O2S25!|5+N^S26g00P7S27!vx,1S28O2S29!sp&28Q2!~=+!sK&!uu4;!s%7!~\+2:O1S2;O1S2<O1S2=!uq&2>!u~-2?O2S2@!t%$?O1S2AO2S2BO1S2CO2S2D!wC,2CQ!uC%E!ti$aO1S2FO2S2G!u&'F!t|$OQ!#3~%!ts$2;!t6%HO1S2IO2S2JQ26O2S2KO2S2L!~v+Q1jO2S2M!t?'k!~B%2N!sH-mO2S2O!sH'K!s7&P!y7-m!tN4!u|$QO1S2RO1S2SO2S2TO2!t+&U!t+-qO2S2V!t+-!s7$W!t+-q!t+,!vr%XO2S2Y!st+Z!v$'K!s7&[!sc'I!s`-=O1S2\O2S2]O2S2^g00QQS2_g00QkS2`g00RIS2aQ2@Q!wV%bQ13O3S2cO2S2dO2S2eO2S2fO2!s$]S2gf0!#7v,JQ1XQ!s:%!s1$1!#8+$W!s:&!s1$1!#7v$V!s:&NQ1Vg00RiS2h!#?90Q15Q1Gg00THS2iQ!uR$TbQ2`Q2`O2S2jg00UBS2k!s9%!sU%O4S2lQ2lO3g00UbS2mQ2jQ2lg00V9S2n!s4$!sX&g00VY!#5'-Q1sO4S2oQ!sN1!#6m%4S2pQ!sh4X6!sh1dO4S2q!sN5YS!sN1!sv$r!sN5[0!#6e/2s!#4_H!#@b-!s/'2HO1!s$GS2tO4S2u!um4mQ1nO4S2v!s@4q!vI&wg00\MS2xQ2jO1S2yO3S2zO3S2{O3S2|O3S2}O3S2~O3S30O3S31!wa$\mS32!wa%O2O3Q!wn-]G!ux033O3eO6g00^mS34!sB,!x_&3!yh$6Q11Q2_!tn$a!s@$UO2!{X%35!zZ'!#:n'HQ!#=B$[O2S36!s<-dO2Q1LO2S37O2S38O2S39O2S3:!zm&6Q3:Q11Q35Q39!s:%!s1%!t1%38!{e+38!sN$6Q37!sN&6Q37g00`M!#G=$Rp,1kp,1sp,2HkO!tt%!#@V$b!s+$!#?I$!#>{$!#>Z$l!#@:$aoS3;!wQ&!{}$bNS3<!wI%3=g00c0S3>Q2jQ33f2!w6$cNS3?!x2/f1f0O4!wB$!#={&f2!#=i&f2f1O2!#=J/pB1000i202gnpB1120i211b!s1$1i221j!s1$2S3@!ty$!#5e$`O2S3AQ3;g00d0S3BQ2_Q3<Q3BO1Q3>Q3Bg00eOS3C!xC&f1O3Q3?Q3Bf0O2O3S3Dg00fjS3E!sa$;f2p,1kO3O1S3F!#B3,\f2O1!#?y+!s5$Q1^Q1_!s?$1S3G!uH8!uN'32s'!u8$3i242k!s2%4S3HO2S3IO2S3JO2S3KO2S3!y7$MO2S3NO2S3O!#FU%]Q3O!xm&!s1$!x8%3N!s:&!s1$!xF%3M!s:&!s1$!xT%3L!s:&!s1$!xb%3K!s:&!s1$!xp%3J!s:&!s1$11Q3@Q3I!yy&!s1$11Q3AQ3H!s:&AQ3Hg00g!w%%fs!z57y!z;8g00h`S3P!#>|,!#6e+3Q!t7$!sC12sQ2tO4S3R!se%j=S3S!z5$j!sQ2g00j^!zI&!~v$Tg00k;!s8/UO4i251gpB0125Q3!~'$!#<J$~Q11Q20Q3;Q3BQ3DQ3F!tY3!xq&3GO4!xX/!xR%!xL'WO2S3XO2S3YO2S3ZO2S3!~s$\O2S3]O2S3^O2S3_!xQ&yQ3_!wE&!s1$!xe&^!xe,^!xe']!xe,]!xe'\!xe,\!v\$QQ3[!wm&!s1$11Q3RQ3Z!s:&!s1$11Q3VQ3Y!s:&!s1$!uz%3!#<[&!s1$!v0&!#<[%!s1$fZg00kXS3`Q!s%1g00l7S3a!|$%bO1S3cO1S3d!s7%e!#8J$Q32Q3=Q!#3Q&Q3eO3O2O4Q1pf[!so$eO1S3f!#8^$!sT4f!sT'ug00lV!#=t$+01[!vk%2[Q2^!s1-!u-&!s1%!#>J3jQ1Ug00n5S3gQ2_!#8|$Q2p!#92+pQ31O3Q!sE,o!sE30O3Q2i!sE'p!sE22~O3Q!#:3%pO2O3O3!sd0!#9~$Q!#9y0jQ1U!#9y$!#EL$!#9y+j!#9y-h!sB$!~]%c!#Eq&!#P=,jO2O2!sA-d!sA&K!sA&O2S3iO2S3jO2S3k!vI&MQ3k!y5$hQ3j!y5&!s1$!t;%3i!sN&!s1%!vq4!xQ%!vl/v!ug,v!vl6!sE10!sE0p!sE2!vl%!sE+q!sE3}!sE0r!sE3|!sE0u!sE3{!x80v!sE3z!x8,v!x8'!s$'!u8-!x@8mQ1n!x@&O!x@1m!x@/!#Sp$7Q1o!#Hu$3m!xK-o!xK0m!x-%n!sD-dO2Q2PO2S3oO2S3pO2S3qO2S3r!wy&OQ3r!xI$lQ3q!xI&!s1$11Q3mQ3p!s:&!s1$11Q3nQ3o!s:&!s1%!x]4!}Z%!x]/w!v+,w!x]6!sE1!x]4!sE0!x]5!sE1!x]4!sE1!x]4!sE1{!sE0v!sE3z!x|0w!sE3y!x|,w!x|3!uY0!x~8qQ1s!x~&V!x~1q!x~/s!x~'t!x~&t!x~-t!x~0q!x~%u!sD-!x~$WO2S3vO2S3wO2S3xO2S3y!x~&VQ3y!xV$sQ3x!xV&!s1$11Q3tQ3w!s:&!s1$11Q3uQ3v!s:&uQ3vp+02OQ!#et'!#=4$nO!#H80z!s=$100S3{!sO/11OS3|!s8&g012mS3}!s^'2S3~O2S40!t<&zQ40!tP$!si+3~!sA&!s8/11Q!sy+Q!st+!sO&!s?6!v|$g014Jg014jQ3BQ!#Dc'O2!te$5JO2S4!sQ%c!wn%g016iS42!sl+!x_$!x0$!s;-9Q1DO1O3S43O2S44!tk$EQ2_g018IS45!#F-%!t>'Q2x!s8$O3O1Q43!#??$S46!s^$S!ti$B!tT$!y$%xQ1_f0!#Et'!s2$!#O<3r!#NN,47!#8]$1!zI2\!s`%^!sv'1S48!zY%3P!sD'48!#C$&!s>4!#B{%Q!#Bp0f1!sz+!tL$Q3TQ3UO4!#BT,!#UE&i261s!s>$6S49!wF-3S4!#M+$;!#Bp&!#I_4!sU,f3!#IZ'1O2O3S4;Q4;Q!#IX'5f4!vx$!tm%4!tm+4!tm$1\f3!s9+3!vP$!#Cg2000i272s2pB1127i282s1!s2$8i292k!s>%9i2:2k!s>%:!w~,!~m&!#T@'18iQ27!ve&O1!z$$:F!#_@&!v{'O2!tX%g01;c!v5+!vJ%!vG/O2S4<O2S4=O2S4>O2S4?Q2gf1Q41Q4?Q11Q44Q4>!{o%!s1%11Q46Q4=!s:&!s1$11Q4:Q4<!s:&:Q4<g01==Q4:!u;&3Bf0!tH/Q49f1O1!v=';1x!up$;S4@!s:%Q4@Q4:!s2%g01=XQ3BQ!xU1f1p,1sg01>:!x@0!#Jq1O6Q49!#HX&!s%%y!{a%!s;&47O2S4AO2S4B!{M6!#I;'O3S4C!sG$!#K3$RQ3VO2O2S4DO2S4E!ut&!|{%yQ4AQ!s:$!u:%!#Hs$!s:%11Q4CQ4D!sW&!sz$!#L]$!#7u+!tE+UO2S4F!#7~$4!#bw$!#M&$hQ1fO2S4HO2S4IO2S4J!sz%!~`'K!#I{$4J!t?$GQ4IQ!s:$!s1%!so%4H!s:%!s1%!s}'!s:&!s1%Dg01>[S4LQ17Q21g01?6S4MQ21Q23!z5$_!#fL,vO1S4NO2S4O!#gU$4PO2S4QO2!uS,4Q!sA$!uJ$g01?SQ!sS$!sf$<!{9$@?S4RQ1PQ1SO2S4S!#Tp&!sr$T!x+$3!sB$!s?'T!#SH0S4U!sK'!sY$Vg01@gS4Wg01ACS4X!t&%f!{|%!zA$<2Ha!|0$<S4YQ4VQ4W!si'!t'/!sF$ZQ!tl%2\O2S4[Q!ta+2\!ta+2]!ta3\!s|&!tL%2\!tL,!tF']!tF0!sh0!sF$^!tF'!x]$_!tF-I!tF,J!tF3`!tF1I!tF5a!tF1J!tF3bg01AgS4c!zV3d!vA'!#Wp'S4e!s:'U!#9Y%3Q4FO2S4f!te1gQ2xg01BXS4hO1Q45Q4h!xk$CDS4iQ2`!s3%bS4j!s3'D@S4kg01DdS4l!s;'EOS4mg01EnS4nQ4ng01FNS4og01FnS4p!#66$GYS4qQ2`Q13O2S4rg01H<S4sQ!s<%!zi%tO4g01HcS4uO7g01ICQ!t6&Q4oO2S4vg01IeS4wf0f2Q32g01JWS4xg01K7S4yO2S4zQ2_Q!s9%Wf0f2O2Q4yO3dg01LC!tP%f1O3S4{O4S4|i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?!xT'!t~$}f0i2@7__arith!sG$@S4~i2A7__sat10!s:$Ai2B!s7&1!s7$Bi2C!s7&2!s7$Ci2D!s7&3!s7$Di2E!s7&4!s7$Ei2F!s7&5!s7$Fi2G!s7&6!s7$GQ4SQ4UQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4dQ4g!w8$xQ!xf2LbS50Q2`f1O2S51Q!xf,M@S52!wQ,mQ!xW$Q4oQ4k!s=9pQ2`!xI&1xO2S53g01MdS54g01NKS55!sA$<O2S56O4Q4uO7S57g01NnS58Q4nO1!t'@g01OPS59!t6$t!t9'!#4o$O2S5:O3Q!t;$P3S5;Q2`Q56!sL&4NO2O3!tC&O8Q4vQ4|!xm%!xa%!xX%i2H4__x1!}[$H!t,$7Q1xf0O2S5<Q17Q!#7'$!tC+Q18f1!t+%!}v/Hf0!#7I'p+0!~<%212@!y2%!y#%!xt%!xi%!x^%!xS%!xH%O5!tJ$!t7%Q4PO2!xZGg01PVS5=!#8+$!~k,O!s1+!{+$5>!s?'P!#4h0!yB-!s%%nQ4hg01QGg01R3S5?Q2`Q3aO2S5@g01R\S5Ag01SHS5B!w8$@Q!sJ&dO2S5CO3g01T1S5DO2O2!z@'O3!zB-T]S5E!sb$!s+/!zT$3O2S5Ff3Q!#4K%O4S5Gf3!sD&2O2S5HO4f1!sF,!{$'Q!z{W5:Q54Q!z[+Q!zS'!srX3!sr$!{Z%>O2S5I!s}g4rQ4s!s}'zO2!|V+JQ!|QGQ4t!te$!|R'56!{|-O8!|$=!{x%i2I4__x2!s4$Ii2J4__x!#Fc$J!yK,!zv,f0!z6&xf3!#;t&!xC%KQ17Q21!|^%f3!#kU2!|Z/!s+$I!s+$J!|f-!#;^+4Pf9p+02Lp+02mO6!|ySi2K!#6T%7!s7$Ki2L1H!s1$Lg01U;S5L!vN$MQ4P!|e%2`!#B9'f0!#B8+i2M1z!v,$Mg01UY!sV%!#7KN!#7H0!{>'!#7>,V:S5M!yNVtg01V^S5NQ4r!x`'6!x\;!uS'!#S6$S5Og01WES5P!w^%f!#;&$@S5Q!w+MO3Q4Qg01Wb!v1$PO2O6!#QZ$2!#E~,!$-p&5R!tI&SO2S5TeQ5T!sQ&5S!#X`%2Q5Sg01XD!#AX-!w2N4c!t<,!#F9'}O2S5VQ!#5w'5RO2S5W!#A}/5X!wnC!}zG!#:]%UO2S5Y!~y'4vQ!#@w%4zQ4{O4!wb6!#HM%!s_$Z!wQ'!wNM!s+$Kf?g01YaS5[!}n'!wH$1UQ4M!{8&!#Qt%M!~'$AO1S5\Q32!{o&5\!sJ%2O4O5!#MZ5!vu%]!#Yf$!wZM5UQ5XQ!#Fs-!so%^Q4e!w[-]O2S5_!w[1!u<%!w^25!wYJ!#>m11|O2S5aO3S5bQ5N!sE'!sK12?O2S5cO3!s6'AO2S5dO3S5e!x>/!#6L;!w=-8f0!tC&f!$6n$f0!t-&g!s~&hO3!#?A+!$7W+5i!xnYi2N!#5J%8!s7$N!tX+!|\-!t_$jQ2BO3g01Z;S5k!ux$j!u0,27!#]%$8Q28Q23Q1|!wx&lO2S5m!yZ'g01ZWS5n!t'/f1!ye&13O2S5oO4Q2Bf0!#7f%L!t/'CQ5mO3Q!#7%$18Q27Q5jO1Q24!#7-/Ef0!zo+!z-S5=!u-,p!~h'!us$q!z3-l!#OK15rQ5^Q!z6be!yu$b!yFR5hQ5f!y#'Q!xr0!xlH!xa%i2O!xr&9!s7$Oi2P!s7%2!#3\$P!v{'BQ5jO3Q!xm%2B!w=/!wY%!xs$24!#3;,!xI%2EO2Q5j!xD/7Q18Q5j!#6i%sO1S5tQ5n!s9%!xU&2a!sK$]!s/$!w`'uO2!#<k0f0!#8r%v!tB&!y:&3!tn-a!|Z%!sc,13!tq+5oQ5]f1O6Q2a!{;$1O2g01\9!zd/!#=VP!yf&pQ!y3+!#;i%!w]N!wR%!wG%O4O6f2O4O6!w7,5t!}E$\ZQ5sQ1a!{TX!#;>&wQ!#;3$25!{A1x!u:02!s%+!{M3!#Hz$Hf1Q5FO4S5y!#HN`!#6_$a!#F^&:!#OA'zO!#Gu-;!s>+{!#Gz2!t-GbQ!sv+!#7x&5{!#P+E!}<%!#Fz$!#Fr68Q1|f1O2!#K_$|!s:'8f!#6I$!$5t$8f!#Fm2!#Fa5`Q1}!zC+p+02:!#>H%@!y]Yi2Q!~7&!#W3$Qi2R!s7&!#QO$RO3Q17Q5tQ2F!{k$^=!#H-,!ywSwQ!yW6!#5x<!#Lv]!#VF+}!#LnIr!#OI/S5~!x^C!xL$2Q13f0O2S60!#8]$f1O2S61!#UJ2!wy,38!#UJ/!wsN!wh%!w]%i2S!wn&!#[j$SO2Q29g01_\!~YX!w`8!#UC/Q5AQ!#Ty%!#Tv$cO2S62!s:1bO2Q5@O3O3Q5D!#U,6Q!#U$:4O2S63!#U$-f2!s2-!#Txj!#RE%!#Syg!#3'+zO3S64!#47,=O2S65!t3g65!#]Q$a;S66Q!#_/+PO2S67g01a^S68Q2=O1O3S69!tBJ!{}K!uL%!s}+!#Ub$!#5`Ni2T4__x!#y'$TQ!ym/17!#U9%!#5g$f1f2O2S6:f3O2S6;Q17f4Q2]O2Q!#Ul$18f4f5O2S6<!#l@3!#Ut@!s+$Tf0Q1}Q1I!$=Z$!}G%fBfLp+020p+039O8!}P-!}JT!}?%i2U!}P&!#7@$UO2Q2Lg01b<!#<M$!}S1!}G/!}_/!#65~!#656t!#5U06=!yX,!#5`H!x;$0O2S6>Q!#5V4}fC!#5M/!vuT!vj%i2V!v{&!#io$V!vkf4~!t`_!tU%O4Q25!{=&3EQ5vO1S6?!#y<-!$Lg&!#ve$b]S6@f2!{P%A!#B;%6BQ6@!{l%!s],3!#>\$3O3S6C!sO'DQ6CQ6@f3f4!{m'g01c=f2f1f0O3S6Ef1n20010!s#$12!s-%0!#sq,1i2W1!#vd$W!u0&6?Q6B!x$-!$%8$W!#:^,!#Y?3!z}Y!#XsA!#]^V5YQ!#]YO1U!vs&FQ!#]T2!xw_i2X!z_&!#LF$XfGO4Q6@!t>$!#w?'g01ca!#5_&!t]%!#B2'Mf0!#Zb$6GO3S6!#6K$MQ2cf0!wj$H!#L<%4Mf!#xH$!sk,2aQ!#Um%!#L<-!xJ+11Q6BQ6DQ6A!yv,4!#7#$!sU$1000Q6Ef0!yQC!yL4D!yL98Q4Mf2!tt&?O2Q2A!yUH!yO~!yO5d!yOQ2A!yO&I!yOpQ!#_W2!vZ$3!vZ-!#_f$A!#_f-!v~'9Q1@O1S6JO!s3$2>O1S6K!#rx2!w3S!#^tc9Q!#AV%YO3Q5cO3Q5N!s<'!sH1!#@c$6JO2!#^t'6K!s3$5d!#N?'!#^sLQ6G!vR'!vC&0!t'$!s{$!vb+!#::$f=O1!x,eO4!#NG%L!#?A+0O6i2Y2Eq!to$Yi2Z1!s1%Zf1f0O2!|t0112;000i2[2G!#;o$[!sv&2cQ4L!$zp&7!$f3N;!$f90!$sp5!s$7S6L!${o$6M!tAR!tJ5!s%JC!tdE!s$AS6N!u&&!$^[$!$}s4!$\p-cQ!$|i$6!ws,O2O2S6P!sE'!$}C'!udP!upAw!u=E!s$5S6Q!#GF$6N!tz2R!tz$!$f<+Q!$|F%!${G$!$_]$!$]c&!#p/$11Q!$x9$!$wn$!$v<$!$uv$!$u@$!$Vg%!vU$!$tw'6L!$tw$6S!s=$U!s+$V!sC-qO2S6TQ2fO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6!t$$gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6!tp$nO2S6oO2S6p!#5RI!#rO'!$t{&6q!#fT%2@!$%P+!s?$r!s4'!tp$s!#K7-S6t!#Hyp!#N\,5}!#HLBS6uQ2`Q60!#W4%1O2S6v!#HO-S6wf0Q15p+03_!#HU/!#5>S!s+$Xi2\!#@t%!#{_$\i2]!s7&!#MX$]Q4LQ6MQ6p!wMN6qQ!vgs!#Lb@!#9^$LO2!#Lj1x!wD+6x!#LjI6L!#Lj$y!s3&1!$1m4!wE$W!wEg!w:%!w/-OQ6o!w/kg01d;S6z!#j~'6{Q3EQ5OO1S6|!#<Q&|!#<F$Q21Q5lO2Q5u!#<B%!{u$}g01d\S6~!#jF%32g01eCg01eiO2S70Q4}eS71O3S7!%,t+!#kS$12Q5u!#y:%S73g01fOS74g01fkS75!te+76eS77Q76Q6z!#i-'78Q!tr,}!tr,24O2Q5R!tr-79Q6~!#T?%!tW%:Q11Q5W!tO$R!tO+;Q74Q75!t0,<eS7=Q7<!tE$!#z'/7>!tK-!#MG'!tQ+3!sU1O2Q5]!t_/?!t_$!sI,!te&@!te$_!te$]!te+A!te'!tP1BeS7CQ7BQ6z!#5%'7DQ3EQ6IO!#QC'@!td'AQ23!sN'O2Q2b!t^/EQ6~!sC%Q7!#3b%!sO$eO3S7FQ11Q6sQ12Q2b!sf&S7G!td&!tI+HeS7IQ7H!vK01UO2S7J!td$F!td+!vP21U!vP01U!tp$4F!tp/K!vP01UQ70Q5Z!tn$LQ11Q4fQ12Q4F!sd&S7M!vT3!tY%NeS7OQ7N!#3jWg01hOS7P!#K@U!$#B1GO2S7QO3S7RQ54!#4M&QO2S7S!#G%'!#5#EN!#5#27T!#aGO7T!#`qD!u#$!#A_$8f0!u2&UQ!#@<+f0O2S7VO2Q6v!s8&!wI$!$/X/!#5s1Qp+03nO!#iH$@Q6Oei2^3H!$FE%^i2_3H!$Fc%_i2`3H!$G%%`i2a3H!$GG%ai2b2H!#zW$bi2c2H!#:1$ci2d2H!#:N$di2e2H!#TP$ei2f2H!#\=$fi2g2H!#I?$gi2h2H!tI%hi2i2H!tH%ii2j2H!tG%ji2k2H!tF%k!s+$L!s+$!#7~i1JQ6n!#</o!#wP?!$AB+7X!#<G_!z~%5z!z>+Y!yr,Y!#gcH!t|&17Q7Uf!%&\'f1!z$&Zf!#v#7f0Q1I!yc&[!y^'!wXpNQ6m!wX~hO1Q!wCb56!wC2[!wC,[!wCIS7\!wF+f0!wE&!#bw$!w:5S7]f0Q1M!w=&S!w=xVQ6l!w=~!w=g!$7p0!#qb$67Q68Q1RO1!#ui$Y!$#D/zQ7Q!#X''S7^!wn,^!|3S!$8%&!%RM$UO2Q7Z!|C'!|F&!s@+18f2!|U&_!|S;5Q1Mp+03R!x<x]Q6k!x<l6uQ!#LM$!#=j%p+03=!#H4v1bQ6j!zCs!#775!$/Q`!#y}%!$-~&S7`!ym,`!$-A]!~f%S7a!#=]$bQ6;!yQ5!s+$J!#7+%`!wY09!$-#/!#LgjPQ6i!y`m{Q6}Q72Q73Q!#Jx$78Q79Q7:Q7;Q!#Ik$7>Q7?Q7@Q7AQ!#H8$7DQ7EQ7FQ7GQ!#Fj$7JQ7KQ7LQ7MQ!#E-+!x[Z!#E/V!xr%!#E+%dO2S7c!#Dn&6xO7S7d!$#y_!$01%!yy,e!yy,d!#~\P!y{-cQ17Q7a!%$@$6y!#~4%!#E9&!#v%$7f!%4/'6Lf2!$U35!zI65!zI3D!#E=$!#Cy$@Q6Pe!s0$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!sV%!$fd$g!s+$!$f-$!$Ae$j!s+$!#D=u6RQ6h!{T~!{T~!{T~!{T&!#M9+7TO7S7g!{IC!zt/g!ztd6QO2Q7V!zt/7f!s<&W!zdX@!zd2R!zd~!zdo1iQ6g!zd~!zd~!zdb7`!#DQG{Q7Q!#D6%!#TP&O7S7h!zoOh!zo^7b!z\$_f0!#\s$!zn,f4O2S7i!#6q%4Q1G!$E3$!z~X<!z~11i!z~~!z~plQ6f!z~~!z~u!#U';!s+$63!$A?15FO4S7j!{K~!{K$!#L['!{K/k!#?_e!$AN'S7l!{x,k!{xQ!s+$!$?51!|%'!#M7$UO2!|0&!#pe$!|&$m!sL$!|0-U!|0I!s+$T!|6&j!|938!|9%!$mv%Q1l!|9~!|9ppQ6e!|9~!|9~!|9+!{o~!{o&!#HV%nO2S7n!{z6o!#8GC!{M-o!{Msn!{M+!{C5n!{CVm!{C22I!{C2p!{C~!{CpuQ6d!{C~!{C~!{C~!{C:sO2S7p!{C6q!{COq!{Css!{C>s!{CVq!{C3H!{C2u!{C~!{CpyQ6c!$&y~!$&yD5!#tA,7!#suF!%5>$1x!$&:6!%5%,\!#a2w~Q6b!#hO~!#hOkaQ56!}>&!#lq+r!|r,r!#h%V|f0O!$Q6$5|!#gW8`Q1}p+02@!#gWv20Q6a!wDl7\Q!#nq$}!yN0<!u0x2Q6`!|v~!|vF!$Z$,6=!|vG6>Q!$Z'$!|v6}fF!|mw25Q6_!#4=~!#4=E~!#4=+!$]GJ!$l%$!$]D424f>!vEx9Q6^!{nt28Q26f!}oyDQ6]!#pAu!s%%!$ml1C!s/%g01i3!s-&\!s-%j=!%G<&62O3!$mwM!#S=%f2Q5F!#SB$!$n<95O2S7sf4!#So,5!s29O!$n>C!#RxY54Q5a!#d2&!#Sla54Q4t!sr3!tOG!$|5'>O1O2S7!sk'O8O8!tc`5z!%5E,6Q7t!$U++!ub`t!u,-Q!%F4'!szC!%FS,7[!$o:T!#F7$i2l4__x5!s4$lQ!{D2!%2@,f6!#E{0!$;7$f!$~2%5O2!$|R$2!s2$!#WT%!&NH$!$oV$!#F_1!#FkC!s+$lf0Q5l!$~m-Q2CQ28f2fCfF!#|S$9!#38uGQ6\!#38{!#3;;Q6!$ynT!~{'6!~h06O2f6!~M/f2!sF&7s!s?21!so23Q63!#3#F!|7A!$m]$RO2S7u!#~I/!|7`64Q5NQ7u!}'s2QO2S7v!#4fi!%Q8+v!~&57`!}`[!}X%i2m4__x6!s4$mQ!yr517f5!$q3,6:f6!}P+6!}P+6!#z^%<!~53!}QM!s+$mf0Q5t!}W1FQ24Q2CfAfB!}Z':!}ZvLQ6[!#L{~!#L{e6!$5~+!$6I-2HO1O3S7wQ5z!$69,!$T_+7x!#M6Qf0Q18Q2J!$/D$y!$;1%!s:&!#V^0!#MG-26Q2Ff?!#BSwMQ6Z!#]Ol!$5u&jp+020!#FUwNQ6Y!#Sc~!#Sck6!#o<+!#Sc+z!yS,z!#ScTf!$wT$!$Ez0!#ml%!#Sq8I!wR%1h!ySxOQ6X!ySump+01c!ySw6SQ6W!#e}~!#e}p!zUT!$Uo_7nO3S7{Q54Q!$7i0!#F_C}!#<yfz!#<q26xO8S7|!#<rJ!|6'!$U~,nO2S7}!$83,6v!%7D%6Lf3!#<?9!|M05!zL&ep+022!$031S!#f>~!#f>m2UQ6V!{\`!%~{%SO2!%~x,!&%{+2!&%{1!%~u0S!%~u2!%~r0!&%Z1!#7E~!#7E$!{I%!z-5!|4I!#>_/!$N&'!sv-!#7|R7}!#7u/2T!#7uA!zN$]!#7uri2n!$pb%!#Nf$ni2o!s7%3!$\`$o!y`$VQ6U!#8?tqp+01R!#8?wTQ2!$0n~!$0nt!$0k=!#\O,G!%K+P!#8f`pO3S7~!#8f~!#8f=!#OU4!#8a$!$Ay^!#8l$sO2S80!#8l07mQ7m!#8o%4!#N0Nf0Q1m!#xE$p+01Tp+01a!#9',!$g1$@Q6T!#9'~!#9'nZQ2e!#9'fX!#9'/X!#9'+Y!#9'>X!#9'@Y!#9'~!#9'7~!#9'k<!#9'e80!#9'0Y!#9'A!zS$L!#9'r!s+$n!s+$!#8m$[Q2d!#NZ~!#NZj7w!#{?581!xD+81!#{?U2J!#{?'17Q7y!wW?26p+025!#NSw^Q2!$'41!w?/!wW/!#uuz!#YdE!%ZC'S82!w=,2!#vJHf0!%Y`$17f1!&F'2H!w#$p+024!#?7t!{@~!#f^2!$v',2!#ro~!#ro,!#4\$!#e@$:O2S8!%G-$!#eEi54Q5d!sr4~!#rKd6!%M%/S84!#?\e8!ul484!#?\L!~u-3!#7G%?O2O2Q!%=-&f!$8X1!#q[%!&`#%5K!s6&3!%RI,!#?e:f!%X>,2bf5f=!#fI$5!{bqO4!s$cQ2gei2p4HM!&I,%pi2q3Q!&IK%qi2r3Q!&Ii%ri2s3Q!%&h%si2t3Q!%&h%ti2u3Q!%&h%ui2v3Q!%&h%vi2w3MB!%&]$wi2x2U!&=7$xi2y2U!%U\$y!%L:11012!s/$00i2z1!ut%zi2{2_!x9%{i2|2G!#vt$|i2}2G!%gB$}!so=!sF$Li2~2G!%RY$~!sR+1!sR9!s+$[!sLCi302G!u=$30!sRC!srE13Hn!v>$31i323Hn!t$%2!uNC!sF'1!t$62!t$$33_H!t$%3i343HSF!s3$4!s`?!tb%53_H!tU%5!u7E63_H!s3$36!v~H{!sLA35i372HS!s2$7!u|C!tF20!tFH0!vP;83GS!yy$38!t#1!vI=93GS!yt$39!utg2Li3:3GS!wD%:!sS?!u%%;3GD!u%%;p!wJHi3<3GD!u%%<!u%k=3GD!u%%=!u%C!tt%i3>3GT!tT%>!tTk?3GT!tT%?!vWE@2X!|'%@i3A2X!s^%A!y:EB2QSpB213Bi3C2QD!s2$Ci3D3_H4!sk$Di3E2Y9!s2$E!zYCi3F2Y!z+%F!sREG2YG!sR$G!v+EH3_H!w#%H!{,C!sL$3!sLH5!wsG!~hi2Li3I2Y!w`%I!x@EJ2Q!w;%Ji3K2Q!vs%K!vsEL2Q7!sR$!#7TEM2Q6!sR$M!sREN2Q!}P%N!vxCi3O2Q!yS%O!s~EP2Q!xF%P!sREQ2Q!{L%Q!sRER2Q!w2%R!w2C!sL$3i3S3P!#<u$3S!ySQ1!yS~!y#,T2P!tl%Ti3U2P!vS%U!v#EV2P!vS%V!sREW2P!vS%W!xSEX2P!s2$3X!u2EY3HG!s3$3Yo").
Qed.

Ltac geoS := pose proof ss_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19
  & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34);
  pose proof (sa_disj Σ m HA) as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).
Ltac ssdj := unfold fa, RIS_of in *; unfold SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, rb, kUserCap, kFaCap, apart in *; lia.
Ltac ssw7 t1 t2 t3 t4 t5 t6 t7 := unfold W_A1; cbn [disjoint_from];
  split; [t1|]; split; [t2|]; split; [t3|]; split; [t4|]; split; [t5|]; split; [t6|]; split; [t7 | exact I].

Lemma ss_img : forall a k', 0x10000 <= a -> a + k' <= SEGTOP_A -> disjoint_from IZ_A a k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 HZ. geoS. cbn [IZ_A disjoint_from] in HZ. destruct HZ as [HZ _].
  ssw7 ltac:(clear - H1 H2 T5; ssdj) ltac:(clear - HZ; ssdj) ltac:(clear - H2 K27; ssdj) ltac:(clear - H2 K30; ssdj)
       ltac:(clear - H1 H2 K9 K16 K18; ssdj) ltac:(clear - H2 K20 K21; ssdj) ltac:(clear - H2 K32 Hsp; ssdj).
Qed.

Lemma ss_Tz : forall a k', T <= a -> a + k' <= T + 4096 -> disjoint_from TZ a k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 HZ. geoS. cbn [disjoint_from] in HZ. destruct HZ as [HZ _].
  ssw7 ltac:(clear - HZ; ssdj) ltac:(clear - H1 H2 T5; ssdj) ltac:(clear - H1 H2 ATD; ssdj) ltac:(clear - H1 H2 ATS; ssdj)
       ltac:(clear - H1 H2 K12 K16 K18; ssdj) ltac:(clear - H1 H2 T4 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K25 Hsp; ssdj).
Qed.

Lemma ss_grant : forall j b gn a k', nth_error (startup_grants L) j = Some (b, gn) -> (j = 1 \/ j = 3 \/ j = 4 \/ j = 5)%nat ->
  b <= a -> a + k' <= b + gn -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros j b gn a k' Hj Hjr H1 H2. geoS. pose proof (geo_grant Σ m HA b gn (nth_error_In _ _ Hj)) as (B1 & B2 & B3 & B4 & B5).
  assert (Hj2 : j <> 2%nat) by (clear - Hjr; lia). assert (Hj6 : j <> 6%nat) by (clear - Hjr; lia). assert (Hj7 : j <> 7%nat) by (clear - Hjr; lia).
  pose proof (sa_apart Σ m HA j 2 (b, gn) (T, 4096) Hj2 Hj eq_refl) as HT1.
  pose proof (sa_apart Σ m HA j 6 (b, gn) (DNB, 0x100000) Hj6 Hj eq_refl) as HT3. pose proof (sa_apart Σ m HA j 7 (b, gn) (SSB, 0x800000) Hj7 Hj eq_refl) as HT4.
  pose proof (dk_map Σ HG k s Hk) as (_ & _ & _ & _ & _ & _ & Q7 & _). pose proof (Q7 j b gn Hj) as HM.
  cbn [fst snd] in HT1, HT3, HT4.
  ssw7 ltac:(clear - H1 H2 HT1; ssdj) ltac:(clear - H1 H2 B1 B5; ssdj) ltac:(clear - H1 H2 HT3; ssdj) ltac:(clear - H1 H2 HT4; ssdj)
       ltac:(clear - H1 H2 HM K16 K18; ssdj) ltac:(clear - H1 H2 B1 B4 K20 K21 K22 K23; ssdj) ltac:(clear - H2 B3 Hsp; ssdj).
Qed.

Lemma ss_ris : forall a k', RIS_of SB <= a -> a + k' <= RIS_of SB + 4096 -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2. geoS.
  ssw7 ltac:(clear - H1 H2 ATP K5 K6; ssdj) ltac:(clear - H1 K2 K5; ssdj) ltac:(clear - H1 H2 APD K5 K6; ssdj) ltac:(clear - H1 H2 APS K5 K6; ssdj)
       ltac:(clear - H1 H2 K11 K5 K6 K16 K18; ssdj) ltac:(clear - H1 K3 K5 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K4 K6 Hsp; ssdj).
Qed.

Lemma ss_fa : forall c' a k', 1 <= c' <= 31 -> fa SB c' <= a -> a + k' <= fa SB c' + kFaCap -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' a k' Hc' H1 H2. geoS.
  ssw7 ltac:(clear - Hc' H1 H2 ATP K5 K6; ssdj) ltac:(clear - Hc' H1 K2 K5; ssdj) ltac:(clear - Hc' H1 H2 APD K5 K6; ssdj)
       ltac:(clear - Hc' H1 H2 APS K5 K6; ssdj) ltac:(clear - Hc' H1 H2 K11 K5 K6 K16 K18; ssdj)
       ltac:(clear - Hc' H1 K3 K5 K20 K21 K22 K23; ssdj) ltac:(clear - Hc' H2 K4 K6 Hsp; ssdj).
Qed.

Lemma ss_slot : forall c' i' st a k', 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') ([] : list (Z * nat)) ->
  p_abeg SB c' i' <= a -> a + k' <= p_abeg SB c' i' + ClassSize c' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' i' st a k' Hc' Hn' _ H1 H2. geoS.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia).
  destruct Z5 as (Z5 & Z6).
  ssw7 ltac:(clear - H1 H2 ATP Z5 Z6; ssdj) ltac:(clear - H1 K2 Z5; ssdj) ltac:(clear - H1 H2 APD Z5 Z6; ssdj) ltac:(clear - H1 H2 APS Z5 Z6; ssdj)
       ltac:(clear - H1 H2 K11 Z5 Z6 K16 K18; ssdj) ltac:(clear - H1 K3 Z5 K20 K21 K22 K23; ssdj) ltac:(clear - H2 K4 Z6 Hsp; ssdj).
Qed.

Lemma ss_shad_off : forall lo hi, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= MB \/ MB + MSZ <= lo) ->
  shad hi <= shad (M + 16) \/ shad (M + 16) + ru8 n / 8 <= shad lo.
Proof using HA Hk.
  intros lo hi H0 H47 Hoff. geoS. destruct Hoff as [Ho|Ho].
  - left. pose proof (fk_shad_mono hi MB Ho). lia.
  - right. pose proof (fk_shad_mono (MB + MSZ) lo Ho). lia.
Qed.

Lemma ss_shad_slot : forall c' i' st a k', 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') ([] : list (Z * nat)) ->
  shad (p_abeg SB c' i') <= a -> a + k' <= shad (p_abeg SB c' i' + ClassSize c') -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' i' st a k' Hc' Hn' _ H1 H2. geoS.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia).
  destruct Z5 as (Z5 & Z6).
  pose proof (ss_shad_off (p_abeg SB c' i') (p_abeg SB c' i' + ClassSize c') ltac:(clear - Z5 K1; lia) ltac:(clear - Z6 K4 K33; lia)
                ltac:(clear - K11 Z5 Z6; ssdj)) as Ysh.
  pose proof (shad_lo (p_abeg SB c' i') ltac:(clear - Z5 K1; lia)) as Q1.
  pose proof (shad_hi (p_abeg SB c' i' + ClassSize c') ltac:(clear - Z6 K4 K33; lia)) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_shad_reg : forall c' a k', 1 <= c' <= 31 -> shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) <= a ->
  a + k' <= shad (rb SB c' + 2 ^ 32) -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros c' a k' Hc' H1 H2. geoS.
  assert (Hau : 0 <= ClassSize c' * Z.of_nat (length (r_st (pr Σ c'))) <= kUserCap) by exact (dk_auser Σ HG c' Hc').
  pose proof (ss_shad_off (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) (rb SB c' + 2 ^ 32)
                ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia) ltac:(clear - Hc' K4 K5 K6 K33; unfold rb in *; lia)
                ltac:(clear - K11 Hc' Hau K5 K6; ssdj)) as Ysh.
  pose proof (shad_lo (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (rb SB c' + 2 ^ 32) ltac:(clear - Hc' K4 K5 K6 K33; unfold rb in *; lia)) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_shad_app : forall lo hi a k', 0 <= lo -> hi <= 2 ^ 47 -> (hi <= PRB \/ PRB + 0x2000011000 <= lo) ->
  (forall k'' s', nth_error (sec Σ) k'' = Some s' -> In k'' [k] -> hi <= s_mb s' \/ s_mb s' + smsz (s_n s') <= lo) ->
  shad lo <= a -> a + k' <= shad hi -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros lo hi a k' H0 H47 Hoff HDS H1 H2. geoS.
  pose proof (ss_shad_off lo hi H0 H47 (HDS k s Hk (or_introl eq_refl))) as Ysh.
  pose proof (shad_lo lo H0) as Q1. pose proof (shad_hi hi H47) as Q2.
  ssw7 ltac:(clear - H1 H2 T4 Q1 Q2; ssdj) ltac:(clear - H1 Q1; ssdj) ltac:(clear - H1 H2 D4 Q1 Q2; ssdj) ltac:(clear - H1 H2 S4 Q1 Q2; ssdj)
       ltac:(clear - H1 H2 K10 K7 K16 K18 Q1 Q2; ssdj) ltac:(clear - H1 H2 Ysh; ssdj) ltac:(clear - H2 Q2 K32 Hsp; ssdj).
Qed.

Lemma ss_secmap : forall k' s' a k'', nth_error (sec Σ) k' = Some s' -> ~ In k' [k] -> s_mb s' <= a -> a + k'' <= s_mb s' + smsz (s_n s') ->
  disjoint_from W a k''.
Proof using HA Hk Hsp.
  intros k' s' a k'' Hk' HDk H1 H2. geoS.
  pose proof (dk_map Σ HG k' s' Hk') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
  assert (Hne : k <> k') by (intros ->; exact (HDk (or_introl eq_refl))).
  pose proof (Q9 k s Hk Hne) as AP. pose proof (Q7 6%nat DNB 0x100000 eq_refl) as QD. pose proof (Q7 7%nat SSB 0x800000 eq_refl) as QS.
  ssw7 ltac:(clear - H1 H2 Q6; ssdj) ltac:(clear - H1 H2 Q3; ssdj) ltac:(clear - H1 H2 QD; ssdj) ltac:(clear - H1 H2 QS; ssdj)
       ltac:(clear - H1 H2 AP K16 K18; ssdj) ltac:(clear - H1 H2 Q4 Q1 K20 K21 K22 K23; ssdj) ltac:(clear - H2 Q2 Hsp; ssdj).
Qed.

Lemma ss_stack : forall a k', usp <= a -> a + k' <= USTACK_TOP -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2. geoS.
  ssw7 ltac:(clear - H1 K25 Hsp; ssdj) ltac:(clear - H1 K32 Hsp; ssdj) ltac:(clear - H1 K28 Hsp; ssdj) ltac:(clear - H1 K31 Hsp; ssdj)
       ltac:(clear - H1 K8 K16 K18 Hsp; ssdj) ltac:(clear - H1 K22 K23 K32 Hsp; ssdj) ltac:(clear - H1; ssdj).
Qed.

Lemma ss_client : forall x, aclient (live_remove (s_ubeg s) (live Σ)) (frames Σ) usp x -> outside W x.
Proof using HA Hk Hsp.
  intros x Hx. apply (kv_client Σ W [] [k] IZ_A usp HG ss_img ss_grant ss_slot ss_shad_app ss_secmap ss_stack
                        (dsjb_all IZ_A CLIENT_STATIC ltac:(vm_compute; reflexivity)) (live_remove (s_ubeg s) (live Σ))); [|exact Hx].
  intros p' n' Hin. apply live_remove_In in Hin as (Hin & Hne). cbn [fst] in Hne.
  pose proof (ART_wf Σ m HA) as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
  destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(t & Ht & Htq & Htn & ->)].
  + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity | intros []].
  + right. destruct (In_nth_error _ _ Ht) as (k' & Hk'). exists k', t. split; [exact Hk'|]. split; [exact Htq|]. split; [exact Htn|].
    split; [reflexivity|]. intros [E|[]]. subst k'. rewrite Hk in Hk'. injection Hk' as <-. exact (Hne eq_refl).
Qed.

Lemma ss_consts : forall (m' : mem), munch W m m' -> wmono bsegs m m' -> consts_rep L m'.
Proof using HA Hk Hsp.
  intros m' MU WM. apply (consts_rep_frame L m m' (ART_consts Σ m HA)); [|exact WM].
  intros a Ha. apply MU. destruct (Z.eq_dec (bv_unsigned a) (T + 0xc60)) as [E|NE].
  + apply (disjoint_outside W (T + 0xc60) 1); [|lia]. apply ss_Tz; [lia | lia|]. cbn. split; [lia | exact I].
  + apply (kv_consts Σ W TZ IZ_A ss_img ss_Tz ss_grant); [apply dsjb_all; vm_compute; reflexivity | cbn; split; [lia | exact I] | exact Ha | exact NE].
Qed.

Lemma ss_map_lo : forall a k', MB <= a -> a + k' <= M -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 K12 K16 K18; ssdj) ltac:(clear - H1 H2 K9 K16 K18; ssdj) ltac:(clear - H1 H2 K13 K16 K18; ssdj)
       ltac:(clear - H1 H2 K14 K16 K18; ssdj) ltac:(clear - H2; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K20 K21 K22 K23; ssdj)
       ltac:(clear - H2 K8 K16 K18 Hsp; ssdj).
Qed.

Lemma ss_shmap_lo : forall a k', shad MB <= a -> a + k' <= shad (M + 16) -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 T4 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H1 K20; ssdj) ltac:(clear - H1 H2 D4 K19 K20 K21 K22 K23; ssdj)
       ltac:(clear - H1 H2 S4 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K19 K20 K21 K22 K23; ssdj) ltac:(clear - H2; ssdj)
       ltac:(clear - H2 K19 K21 K22 K23 K32 Hsp; ssdj).
Qed.

Lemma ss_shmap_hi : forall a k', shad (M + 16) + ru8 n / 8 <= a -> a + k' <= shad (MB + MSZ) -> 0 <= k' -> disjoint_from W a k'.
Proof using HA Hk Hsp.
  intros a k' H1 H2 H3. geoS.
  ssw7 ltac:(clear - H1 H2 T4 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1 K20 K21 K19; ssdj) ltac:(clear - H1 H2 D4 K20 K21 K22 K23 K19; ssdj)
       ltac:(clear - H1 H2 S4 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1 H2 K10 K7 K16 K18 K20 K21 K22 K23 K19; ssdj) ltac:(clear - H1; ssdj)
       ltac:(clear - H2 K22 K23 K32 Hsp; ssdj).
Qed.

Theorem segA_ART_s : forall (m' : mem) (D' : depot), munch W m m' -> wmono bsegs m m' -> qhdr3 m' M n ->
  rw_cells bsegs m' (shad (M + 16)) [CB (Z.to_nat (ru8 n / 8)) (repeat (Z_to_bv 8 253) (Z.to_nat (ru8 n / 8)))] ->
  depot_rep D' (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB m' -> depot_ok D' DNB SSB (l_ACEIL L) -> dep_inv D' ->
  hash_of (d_hs D') 1 = hash_of (d_hs (dep Σ)) 1 ->
  ARTc (free_s Σ k s D') m'.
Proof using HA Hk Hq Hsp.
  intros m' D' MU WM HQ SH DR Dok Dinv Dh.
  pose proof (kv_reg Σ W [] HG (ris_of_whole SB W [] ss_ris) (fun c0 a k' Hc0 _ => ss_fa c0 a k' Hc0)
                (fun c0 a k' Hc0 _ => ss_shad_reg c0 a k' Hc0)) as KR.
  pose proof (kv_pchunk Σ W [] HG ss_slot ss_shad_slot) as KP.
  pose proof (kv_schunk Σ W [k] HG ss_shad_app ss_secmap) as KS.
  apply ARTc_intro.
  - exact (ss_consts m' MU WM).
  - intros c' Hc'. exact (reg_rep_transport W _ c' _ m m' (ART_prim Σ m HA c' Hc') MU WM (KR c' Hc' ltac:(intros []))).
  - intros c' Hc'. exact (pclass_rep_transport W _ c' _ _ m m' (ART_cache Σ m HA c' Hc') MU WM
                           (kv_pclass Σ W TZ ss_Tz c' Hc' ltac:(cbn; split; [unfold pc_addr; lia | exact I]))).
  - destruct (ART_chunk Σ m HA) as [P Sc]. split.
    + intros c' i' st Hc' Hn'. exact (pchunk_transport W _ c' i' st m m' (P c' i' st Hc' Hn') MU WM (KP c' i' st Hc' Hn' (fun X => X))).
    + intros k' t Hk'. destruct (fs_nth Σ k s Hk k' t Hk') as [(-> & ->)|(Hne & Hk0)].
      *
        pose proof (Sc k s Hk) as X. unfold schunk in X.
        replace (s_mb s + 4096 + 2032) with M in X by lia. replace (s_mb s + 4096 + 2048) with (M + 16) in X by lia.
        destruct X as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8). rewrite Hq in X4, X7.
        geoS. unfold schunk. cbn [s_mb s_n s_quar].
        replace (s_mb s + 4096 + 2032) with M by lia. replace (s_mb s + 4096 + 2048) with (M + 16) by lia.
        split; [apply (rw_cells_transport bsegs W m m' _ _ X1 MU WM); cbn [cells_size csize Nat.add Z.of_nat]; apply ss_map_lo; lia|].
        split; [exact (wr_at_wmono m m' _ _ X2 WM)|].
        split; [apply (lch_transport W m m' _ _ X3 MU WM); apply ss_map_lo; lia|].
        split; [exact HQ|].
        split; [apply (ss_stk_wmono m m' _ _ X5 WM); unfold img_hull_hi, SHB in *; lia|].
        assert (MB8 : s_mb s mod 8 = 0).
        { clear - K34. apply Z.mod_divide in K34; [|lia]. destruct K34 as (q & Eq). apply Z.mod_divide; [lia|]. exists (2 * q - 766). lia. }
        assert (Q1 : shad (M + 16) = shad (s_mb s) + 768).
        { replace (M + 16) with (s_mb s + 6144) by lia. rewrite (shad_add8' (s_mb s) 6144 MB8 eq_refl). reflexivity. }
        change ((4096 + 2048) / 8) with 768 in X6 |- *.
        split; [apply (bytes_at_transport bsegs W m m' _ _ X6 MU); rewrite farun_lenZ by lia; apply ss_shmap_lo; lia|].
        split.
        { destruct SH as ((_ & Hb) & _). cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. unfold fdrun, K_kAsanHeapFreeMagic. exact Hb. }
        apply (bytes_at_transport bsegs W m m' _ _ X8 MU). rewrite farun_lenZ by (apply Z.div_pos; lia).
        pose proof (shad_add8' (M + 16) (ru8 n) ltac:(replace (M + 16) with (s_mb s + 6144) by lia; rewrite Z.add_mod, MB8 by lia; reflexivity)
                      ltac:(unfold ru8; rewrite Z.mul_comm; apply Z.mod_mul; lia)) as Q2.
        pose proof (fk_shad_le2 (M + 16 + ru8 n) (smsz n - 4096 - 2048 - ru8 n) ltac:(lia) ltac:(lia)) as Q3.
        replace (M + 16 + ru8 n + (smsz n - 4096 - 2048 - ru8 n)) with (s_mb s + smsz n) in Q3 by lia.
        apply ss_shmap_hi; [lia | lia | apply Z.div_pos; lia].
      * exact (schunk_transport W k' t m m' (Sc k' t Hk0) MU WM (KS k' t Hk0 ltac:(intros [E|[]]; exact (Hne (eq_sym E))))).
  - exact (sec_rep_fs Σ k s D' m' Hk (sec_rep_transport W Σ m m' (ART_sec Σ m HA) MU WM
             (kv_sec Σ W IZ_A HG ss_img ss_grant ltac:(apply dsjb_all'; vm_compute; reflexivity)))).
  - exact (quar_rep_transport W Σ m m' (ART_quar Σ m HA) MU WM
             (kv_quar Σ W [] TZ IZ_A HG ss_img ss_Tz ss_slot ltac:(cbn; split; [unfold qcacheT; lia | exact I])
                ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(intros i' Hi' [])
                ltac:(pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & (_ & _ & HBt & _) & _); exact HBt))).
  - unfold dep_rep. rewrite Dh. exact DR.
  - exact (fs_rep_transport W Σ m m' (ART_fs Σ m HA) MU WM (kv_fs Σ W [k] TZ IZ_A HG ss_img ss_Tz ss_grant ss_shad_app
             ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(cbn; split; [lia | exact I]))).
  - exact (ia_rep_transport W Σ m m' (ART_ia Σ m HA) MU WM (kv_ia W IZ_A ss_img ltac:(apply dsjb_all'; vm_compute; reflexivity))).
  - exact (shadow_rep_transport W _ m m' (ART_shadow Σ m HA) MU WM (kv_shadow Σ W [k] HG ss_shad_app)).
  - exact (vis_rep_wmono _ m m' (ART_vis Σ m HA) WM).
Qed.

End SegAS.
