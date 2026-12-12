(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface RT_state RT_rep RT_artfacts RT_icfacts
  TopA_iodefs I_consts I_qck R_m2s I_strnlenw I_strlen R_isPoisoned F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import IcptGz I_readH I_writeH I_amemmovew I_memmoveL I_strrchr I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_I_rtaGz () := KReplay.lz_vm "##AfC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rts!s{k6RT_rep3RTAI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!vsuARTK!tE15Logic3and01!w6lF_achk4chkr!vl>Z!vGI1I!u$<!v@j3GzA7I_rtaGz;rta_chkr_cs!vI82or02!ta82eq00!xD<4prod!sF/!v-60K!sdA!v%92or!tF4!s@%5False!s}4!s],1K!u?;1C46Stdlib5Lists4List2In!tp=list!x@/!sF81!~2r6CS_ACCI!t{'9micromega:ZM!s1';ZArith!t<$!wh?!tp$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!},?!sF$1!t@A=!t@0C!y7<4find!#5f?1C5!sc&6!zq%6BinInt1Z2le!v~I5!si>t!#9Gs8SEGTOP_A!tD<>pow_pos_nonneg!sN<3pow!#4r74True00!s_<:pow!t'&!xU<:comparison!sp>7!sL%e!{RE4!sIE7!u`=sub".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

(* RT_iclifts.rta_shw, from RT_icfacts' four range classes *)
Lemma rta_shw_g : forall Σ m p n, ART RTA Σ m -> 0 < n -> rng_class RTA Σ p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros Σ m p n HA N [(p0 & k0 & I & L1 & L2) | [(f & k & I & L1 & L2) | [(L1 & L2) | (L1 & L2)]]].
  - exact (rta_shw_live Σ m HA p0 k0 p n I L1 L2 ltac:(lia)).
  - exact (rta_shw_frame Σ m HA f k p n I L1 L2 ltac:(lia)).
  - exact (rta_shw_stack Σ m HA p n L1 L2 ltac:(lia)).
  - exact (rta_shw_img Σ m HA p n L1 L2 ltac:(lia)).
Qed.

Lemma rta_io : forall Σ m, ART RTA Σ m ->
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro.
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

(* asan_inited as the __asan_memmove fast path reads it, through its GOT cell *)
Lemma rta_inited_got : forall Σ m, ART RTA Σ m ->
  ro_cells asegs m 0xc6cb8 [C8 (Z_to_bv 64 0xd0159)] /\ ro_cells asegs m 0xd0159 [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

Lemma ro_row : forall m a cs, Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro -> In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Lemma rw_row : forall m a cs, Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw -> In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Local Ltac in_rows := cbv [io_ro io_rw]; cbn [In]; repeat (first [left; reflexivity | right]).

Lemma rta_m2s : forall Σ m, ART RTA Σ m -> m2s_cells m.
Proof. intros Σ m HA. exact (proj2 (proj2 (proj2 (proj2 (rta_icells_all Σ m HA))))). Qed.

Lemma rta_inited : forall Σ m, ART RTA Σ m -> rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. destruct (rta_icells_all Σ m HA) as (_ & _ & _ & (_ & _ & _ & _ & _ & AI & _) & _). exact AI.
Qed.

Lemma rta_rd : forall Σ m, ART RTA Σ m ->
  rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells asegs m g_REAL_read [C8 (Z_to_bv 64 e_musl_read)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (rw_row m); [exact (proj1 (rta_io Σ m HA))| unfold g_REAL_read, e_musl_read; in_rows].
Qed.

Lemma rta_wr : forall Σ m, ART RTA Σ m ->
  rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ ro_cells asegs m 0xc7e98 [C8 (Z_to_bv 64 0xc4974)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

Lemma rta_mm : forall Σ m, ART RTA Σ m -> amm_inited m /\ m2s_cells m.
Proof. intros Σ m HA. split; [exact (rta_inited_got Σ m HA)| exact (rta_m2s Σ m HA)]. Qed.

(* the REAL(strrchr) cell; the flag byte is the caller's until io_ro carries it *)
Lemma rta_sr : forall Σ m, ART RTA Σ m -> ro_cells asegs m 0x1610a5 [C1 (Z_to_bv 8 1)] ->
  icells_sn m /\ icells_sl m /\ srr_cells m /\ m2s_cells m.
Proof.
  intros Σ m HA FLG.
  destruct (rta_icells_all Σ m HA) as (_ & _ & _ & ICS & M2S).
  split; [exact ICS| split; [exact (rta_icells_sl Σ m HA)| split; [split; [exact FLG|]| exact M2S]]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

(* frx_cell_gz (GzFPA/BridgeA), the REAL(frexpl) cell *)
Lemma rta_frx : forall Σ m, ART RTA Σ m -> ro_cells asegs m 0xc7e88 [C8 (Z_to_bv 64 0xb7e0c)].
Proof. intros Σ m HA. apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows]. Qed.

(* a CS_ACC range in the image is checkable: acc from static_acc, each byte's shadow word and the range's region from
   RT_icfacts.rta_shw_img *)
Lemma rta_chkr_cs : forall Σ m p q, ART RTA Σ m -> In (p, q) CS_ACC -> 0x10000 <= p -> p < q -> q <= SEGTOP_A ->
  q - p <= 2^40 -> chkr m p (q - p).
Proof.
  intros Σ m p q HA I P0 PQ QS QB.
  pose proof (ART_shadow Σ m HA) as (_ & _ & _ & SA).
  unfold static_acc in SA. rewrite Forall_forall in SA. pose proof (SA (p, q) I) as AC. cbn [fst snd] in AC.
  split; [exact AC| split; [| split; [exact (proj2 (rta_shw_img Σ m HA p (q - p) P0 ltac:(lia) ltac:(lia)))| exact QB]]].
  intros i Hi. destruct (rta_shw_img Σ m HA (p + i) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (QW & _).
  destruct (QW ltac:(lia)) as (w1 & _ & W1 & _). exists w1. exact W1.
Qed.

Local Ltac cs_in := cbv [CS_ACC]; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac rod_cs HA p q := exact (rta_chkr_cs _ _ p q HA ltac:(cs_in) ltac:(lia) ltac:(lia)
                                     ltac:(unfold SEGTOP_A; lia) ltac:(lia)).

(* rod_chk_fp_gz (GzFPA/BridgeA): fmt_fp's six read-only strings, at GzFPA/A/F_fpA_kit's addresses *)
Lemma rta_rod : forall Σ m, ART RTA Σ m ->
  chkr m 79898 18 /\ chkr m 82472 1 /\ chkr m 0x16fdf 3 /\ chkr m 0x18ea4 3 /\ chkr m 0x1df81 3 /\ chkr m 0x1ea05 3.
Proof.
  ltac2:(KReplay.run1z (kr_t_I_rtaGz ()) [] "#'s^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g0000g001ES10O1g002XS11g003;S12g003YS13Q!s%1g004>S14O1O1S15O1S16O1S17!s7%8O1!sq$4cQ11Q12Q16O1O1O1pB1!t=%5EQ10f1f0O3g006ZS19g0075S1:f1g008IS1;!t7%8gS1<!tE$<Q!s/&!s%2<!s%'!tW$=O1S1>!t>%!s$%S1?!s5/O1S1@Q!t,$Q!sT%AO1!tV$9LS1BQ1:f1!sE'!t/+3!tJ1<!tP43Q!v,'CO1S1D!s2%E!tG1!tM'F!s,%G!t5$4O1O3S1HQ!tJ/<!s%13!s84!s;+!t=$I!t03J!s73K!s}'!tt&LO3S1MQ!uf5<!ul7!tB/!sD+4!t&'NO1S1OO1S1PO1S1Q!tJ1O1S1R!s/'SQ!tH%T!ud3!xE>!u|5!u:&U!s|'V!t@5W!s1,X!tB&Y!t?3!tE;!s+/UO1S1Z!t-3O1S1[!s3/\!t2&]O2S1^O2S1_O2S1`O2g009gS1af2f1Q!z7,3!uK1!z`4bf0g00;ES1cg00;_S1dg00<9g00<YS1eQ1eO2S1fg00=7S1gQ!s9$!zv1!vi5!s22!wu$h!tA'iO1!s$7!sz7!x{/<Q1iO1S1jO1S1k!sh64S1lQ!tp,@Q1bO4S1m!}&$=WS1nQ1dQ1fQ!u<B!t:%kO1S1o!tsD!uc+o!t^7pQ1mO3S1qQ!tKN!sv%!u]$rO1S1sO1S1t!tVB!s[%t!tQ5u!tQ&v!tQL<Q!tA%w!tAHw!tA5x!tA&yQ!w9QrO!y6$z!tFHz!tF5{!tF&|!tFC!zc2!z#5!s+%N!t%%S1}O1S1~!t?2!s$-!y+:3!sx4!sj>O4S20!u7%21!vWF!t}/!}$2}O1O1S22O1S23!t<9!v-:!s8-!s`;O4S24!tv&5!tvL!ts/!t?5!u0+I!tB:!s$$S26!s517!t;X!s%%O!sm,8!sz/9!s/':O!tK2;O4S2<!up&=!up62;!vt7<Q!sq5>O4S2?!sq&@!sq7>!~}B!tv'!t$3AO4S2B!t$&C!t$7A!~T=<!vJ4<Q!v<'S2D!t:3!#?[-4S2F!tD&G!}4E!sa/!|JC!sW%!tK+S2HO1S2!y?34S2J!tN&K!zSI<Q!sk%S2L!t[;<Q!sB/O4S2M!t2&N!#3hE!sj+H!tz21!#4;T3Q1hO1S2!zt$S2P!sv1S2!#AA24S2R!ty&S!#7'H<Q!sk3!y>F!t}'2PO1S2T!tS21S2UO!tb0V!tb&W!y9FU!tX;!tO5!x?+!tP4!tM1X!tM&Y!v1K!uZ/!s;,7O1S2ZO1S2[O1S2\O1S2]O1S2^O1S2_O!up$`!tK/S2a!t/'!vT/`!to3b!to&c!#=BN!sr%]!t6%dO1S2eO1S2f!tO1g!sg$!#5m0!sJ1O4S2h!tO&i!v@L!s51!v0%jO1S2kO1S2lO1S2mO1S2n!t901S2o!sw-!#3y1m!sL,pO1S2q!to,r!to&s!#516o!uZ'!sv$2p!uP/t!s_&u!uPO!vG+j!t\%vO1S2!#A#21S2x!v{6!s`&wO1S2y!sM%!#@A-4S2!#@=%2|!x\K!vc'S2}!sn'!vc0!s=,O4S2~!t,%30!{TQ2l!t3&3!u[0!sY4<Q!sG1O4S32!tA&3!z~L!u1+kO1S34O1S35O1S36!tQ%7!tO2!|L-!sB/O4S38!tJ&9!ueK3!#?4,S3:!t2-!s3%O4S3;!s{&<!}GN!u7%=!s}%>!u7>>!u71!#>N%3@!u7L!t2&A!t25!x>'!sB/O4S3!#>X%3C!wgO<Q!w_%DO1S3E!tB%FO!uN=F!tB1G!tB&H!uNLEO1S3!#=x/!{M0!sL&!#>A04S3!#>?%3K!{WN3!#??%S3!#>D2!vd/!#>D03!#>D%3N!{MQ2v!t:'O!sv-!t<2!uR%!sG0O4S3P!tA&Q!#5N6x!uU:!s+42!#V_%S3R!t/0!t7-S!t7&T!#5~Q<Q!sz9!s[B!tu36O1S3UO!tr$V!sv7!s$$4S3W!tv&X!#54P!s%+!t+=!seC!s;-3UO1S3YO!t}$Z!sw:4S3[!t{&\!t{O!t3+ZO1S3]!t&7!sc@<Q3]O1S3^O!tb8_!tb&`!xWQ!su7!sV=!s813YO1S3aO1S3bO1S3c!th6!tj$d!tj&e!#6uM!t1&cO1S3fO!trB!z:13fO1S3g!tX7!#AG%3i!#3ZNg!tK>!}M5!tQ%!v/$jO1S3!#]q83l!tX&m!#7aQkO1S3n!t`>!v,/<Q!sQ5O4S3o!tK&p!yCO!tN%!uJ$qO1S3r!tS>!wT-1<Q!sQ5O4S3s!tS&t!zpR!tK$uO!}[$v!tN4!|{2v!tD3w!tD&x!xpOuO!u62!xpC!tK%!|%$yO1S3zO1S3{!sl3!t`%|!t`&}!xxR{O1S3~!th>!xx2!#]C44S4!#]9%41!}QT1<Q!uR$42O1O1S4!#\N'S44!t[6<Q!s=,O4S45!tG&6!zAR!s%2AO1S47O1S48O1S49O1S4:O1S4;O1S4<!ug2!t_+<!wr3!sQ5O4S4=!ts&>!waQ!tK%?O!v'$@!tN4!#4\0!sG1O4S4A!tD&B!wZN!t<'C!t<:!uj'!sG1O4S4D!t<&E!uZO!tB%!w/$FO1S4G!tL%H!tL4!sR'!sX&H!tL3I!tL&J!ubO!t<&K!t<4!~X-1<Q!sG1O4S4L!t<&M!x>R!uZ$N!tD%!#Cs4!uZ2!#Cs24!#Cs%4Q!uZO!t<&R!t<4!#570!sG1O4S4!#Cx%4T!x>R!su%!|O$UO1S4VO1S4W!tT%X!tT7!w,'1<Q!sG1O4S4Y!tT&Z!ujOWO1S4[!sq0!w$5!sQ%!sL2O4S4\!tA&]!#9FP!u_%^O!u_$_!tI4!yi2_!tD3`!tD&a!#9FM!t<'b!t<43!vx0!sG1O4S4c!t<&d!#=OS!xC%eO1S4!#B,3!x@1!sd-!sQ5O4S4g!tS&h!|TR!tK$iO!uq$j!tN4!v>-1<Q!sG1O4S4k!tD&l!yhO!t<&m!t<7!#7&-m!t<3n!t<&o!|TU!sx%8O1S4pO1S4qO1S4rO1S4s!t\%t!t\7!ur/t!t\3!#xC%4!#xCN!t<'w!t<7!ur/w!t<3!#x>%4!#x>Q!uZ%z!tD%{!tD=!uZ%{!tD3!#A=%4}!uZO!t<&~!t<4!{4/<Q!sG1O4S5!#A-%51!#;<TqO1S52!sq%S53!tI7!v}-!sG1O4S5!#vl%55!tIT1<Q!yi$5!#v7/!tK0!sc@!si&7!sd7!s$&4S57!tn&8!tnU!s2/!#]A%S59!s,%:!t<5!yd?5:O1S5;O!to6!#w[%5=!z^Q52O1S5>O1S5?!tV9<!s%0!sL3O4S5@!tI&A!#8<M5>!sn2!t>8!s]-56O1S5BO1S5C!sa3O4S5!#C8%5!#C8L<Q!sp5!vI@!tK$FO1S5G!tN5H!tN&I!u{K!sk3!vI=F!t<2!t>$!#a?%5!#a?N!yP%S5L!tF7!xS/L!t<3!#aD%5N!#<QQ!u`%!$#V&5!#x%$5P!tN=!sW%P!tN3Q!tN&R!udO!t<&S!t<7!ug-!sG1O4S5T!t<&U!t<@<Q!#oS+!u;6!#ow$!s}/!#xh%5W!u;F<!tq0!s%&!$@P3S5X!tP3!v_%X!tF/!#EM%5!#EM@!}'/<!t[4<Q1!$%R,S5[!s,%\O1S5!#`E/!sx$<!v'35\!sJ/!te%^!te&_!xBH!t463!s%4!x>%!#G,2!t>&!#Ek%5!#Ek:!ut5!s/$2!#Ty$5!#EM0!y_5!u^%b!tF5!#Eu%5d!tF=!u=5!s5/!#fD,S5eO1S5f!tX7!tU/!#{_05gO4S5!#`u%5!#`u65g!w~:e!so/!uF%j!sn&k!#;QQ3!t-1!#gq,S5l!t52!#71B!sV6O4S5m!ti&n!ti=<!tZ7!s%+8!sz1S5!$@@,!ws1<Q!sB/O4S5!$@V%5!$@VO!tK/!s8%!#;_3S5!#a`/!#315!sG1O4S5!#a}%5!#a}H!$9&0Q27O4S5!#H,%5!#H,C<!s/4!s%/!$KG45!#HK7!uE/!#HK25!#HK%5!#HK-!xZ'z!tn7G!ws'!$OD$5{O4S5!#Gs$!sU7K!y44!s2%!$Nx25}O4S5~!sn<S!#3O,!$M}&60O4S61!sZ<X!#3P0!$MB+62O4S63!s_<\!wM4!$Lt-64O4S65!sd<!}_A3Q2!#7X%S66O1S6!$VL$6!|--!u,1<Q!sB/O4S69!tIN<Q67O1S6!#G5/!t/1!sL%!#GV04S6;!t4P1<Q6!$&T$6<!t9:!t_+<!t93=!vjQ!#93$!#W{$6!~3&S6?!tA0!~Y'!s=,O4S6@!vXQ!#37'S6A!t&3!s8'O4S6B!xzS2!#Zv,S6C!t&4C!t&,D!t&;!$7{%!~y72d!t,,!sp,E!sp<g!tw'!}[12!#:A46F!sk<!$5U,!$61,6G!y]S!s/%3zO1S6!#f>%S6!$'U4!#9U06!$'U26J!tFQ!x_%HO1S6!#fE0!#:=3!s\-!sQ5O4S6L!~xY!#o?%6M!s,%N!tP7!uh/N!tF3O!|TS!t9'P!t9=!sN%!#JS26Q!uYS!#qe$S6!#h-4!xe16!#h-26!#h-$g00>1S6TO2!s$GS6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2Q1cQ1qQ7Y!s/$vQ7X!s/$yQ7W!s/$|Q7VQ1cQ21Q7U!s/$5Q7T!s/$=Q7S!s/$@Q7R!s/$CQ7Q!s/$GQ7P!s/$KQ7O!s/$NQ7N!s/$SQ7M!s/$WQ7L!s/$YQ7K!s/$cQ7J!s/$iQ7I!s/$sQ7H!s/$uQ7G!s/$|Q7FQ1cQ30Q7E!s/$3Q7D!s/$9Q7C!s/$<Q7B!s/$@Q7A!s/$CQ7@!s/$HQ7?!s/$KQ7>!s/$NQ7=!s/$QQ7<!s/$TQ7;!s/$XQ7:!s/$\Q79!s/$`Q78!s/$eQ77!s/$iQ76!s/$mQ75!s/$pQ74!s/$tQ73!s/$xQ7!w-$3}Q71Q1cQ41Q70!s/$6Q6~!s/$>Q6}!s/$BQ6|!s/$EQ6{!s/$JQ6z!s/$MQ6y!s/$QQ6x!s/$TQ6w!s/$ZQ6v!s/$]Q6u!s/$aQ6t!s/$dQ6s!s/$hQ6r!s/$lQ6q!s/$oQ6p!s/$vQ6o!s/$yQ6n!s/$}Q6mQ1cQ51Q6l!s/$5Q6k!s/$8Q6j!s/$=Q6i!s/$AQ6h!s/$EQ6g!s/$IQ6f!s/$KQ6e!s/$NQ6d!s/$RQ6c!s/$UQ6b!s/$WQ6a!s/$ZQ6`!s/$_Q6_!s/$aQ6^!s/$dQ6]!s/$iQ6\!s/$kQ6[!s/$nQ6Z!s/$qQ6!{,$5tQ6!{,$5vQ6!{,$5yQ6Vg00>NS7ZQ5zQ6Ug00>hS7[Q1fQ1mO2O3!s$~!s$pg00?BS7\!u0%g00?YS7]!s4$lQ!s/&p!s/'u!s/'x!s/'{!s/&20!s/'4!s/'<!s/'?!s/'B!s/'F!s/'J!s/'M!s/'R!s/'V!s/'X!s/'b!s/'h!s/'r!s/'t!s/'!t^+~!s/&32!s/'8!s/';!s/'!tg'3!tg'3G!s/'!tg'3!tg'3P!s/'S!s/'W!s/'[!s/'_!s/'d!s/'!ty'3!vk'3o!s/'s!s/'w!s/'|!s/&4!vk'45!s/'=!s/'A!s/'D!s/'I!s/'L!s/'!ty'4!ty'4Y!s/'\!s/'`!s/'c!s/'g!s/'k!s/'n!s/'!xf'4!xf'4!ty'5!ty'5!xf'57!s/'!xo'5@!s/'!u&'5H!s/'!w-'5!w-'5Q!s/'T!s/'!xx'5!u<'5^!s/'!u<'5!u<'5!w7'5j!s/'m!s/'!{,'5!w@'5!uN'5!{6+!sS+!uW+!y_'61!s/'3!s/'!wd'69!s/'!yq'6!wv'6!ur'6!yz'6!u{'6E!s/'!{u'6!z='6!v5'6!xB'6O!s/'!v>'6Sg00@9S7^Q1fO1!~HE!s$~!s$vS7_O3eQ!#4G,@YS7`!s:$^g00AoS7aO1g00B[S7bQ!s3&C;S7cQ1e!s3%YS7d!s3'D7S7eg00D[S7f!s;'EFS7gg00EeS7hQ7hg00FES7ig00FeS7jQ1eg00GPS7k!#IcD13!#^P3!s$'S7lO2S7mg00H3S7nQ!sv&@O2S7oO4g00HZS7pO7g00I:Q!tp&Q7iO2S7qg00I\f0f2Q7[g00JNS7rg00JnS7sO2Q1dQ!s6$KNf0f2O2Q7sO3dg00L:!u7%LYS7tf1O3O4S7ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00M7S7vQ7l!u#$f0i237__arith!sI$3Q7^!wG$Q!wO&Q!wJ&Q!wE&Q7e!uI,gQ!w1$Q7iQ!w#$Q7og00MSS7w!v5'bO2S7xO4Q7pO7Q7qQ7u!t{%!to%!tf+N:S7y!$},%2f0!t[hxQ!we,!x]D!s%/<Q2O!xl9!xv/zO2S7{!uQBQ7vQ1bQ7z!uL/vQ1bg00NVS7|O2eg00P0!tq'!%,+$7}!s6$EO1S7~O2S80Q7yQ7tQ7}O2S81Q7v!s4$~O2!s?%g00PXQ7}!s9$S82O2!%4U$S83!s/'4!s['!si$5g00Q5S86g00QQ!s`%f1O3pB0000i242HapB0124S87Q85Q86!sf&!t',pB1!sF$8f1!{5%R5g00R[!t4'O2Q81eO1S89Q8!x<ag00S<S8:!xG'oO3Q7ng00S_!s9$!xT$7}O2Q12!#s6$3S8;!wcEg00TBS8<Q1b!{y$!uT$!wp'i256__sat!sV%5i26!s6%!sF%6!s<%O:Q19Q1HQ1`Q!%00&GQ5{f0Q1c!#T0&lQ5|!#TA/p!s7$S8!$$E-u!s:&!$DO-x!s:&?!s:-{!s:&!$aC,20!s:&!$#r,24!s:&!$D%,2<!s:&!$`s,2?!s:&D!s:-B!s:&!$#=,2F!s:&F!s:-J!s:&!$x#,2M!s:&!$`c,2R!s:&!#~e,2V!s:&!$C5,2X!s:&!#}u,2b!s:&L!s:-h!s:&!$B[,2r!s:&!#}C,2t!s:&O!s:-!v^'P!s:-~!s:&!$B5,32!s:&!#|k,38!s:&!$v8,3;!s:&!$A[,3!vr'!#|9,3!vr'V!s:-G!s:&!#{b,3!vr'!$]U,3!vr'!$tM,3P!s:&!#z~,3S!s:&[!s:-W!s:&!$\P,3[!s:&!$@n,3_!s:&^!s:-d!s:&!#zK,3!wB'!$[d,3!{G%S8!#y[,3o!s:&b!s:-s!s:&!$tt,3w!s:&!#xw,3|!s:&!$[+,4!{J'f!s:-5!s:&g!s:-=!s:&!$?9,4A!s:&!#xS,4D!s:&j!s:-I!s:&!#x3,4L!s:&!$>k,4!wB'!$Yh,4!wB'!#w+,4Y!s:&!$>9,4\!s:&!$Y#,4`!s:&!#vC,4c!s:&r!s:-g!s:&!$u:,4k!s:&!#uK,4n!s:&!$u%,4!#3f&!#u0,4!#3f&w!s:-!wB'!$W|,5!wB'!#t8,5!#3f&!#t8,57!s:&{!s:-!#3z&!$tz,5@!s:&!$=7,5!wV'~!s:-H!s:%9!$tW,5!|-&9!$<],5!|-&92!s:-Q!s:&!#6v,5T!s:&4!s:-!#46%9!$<2,5!w~&9!$VP,5^!s:&7!s:-!w~&9!$:~,5!w~&9!$st,5!|B&9:!s:-j!s:&;!s:-m!s:&!$s[,5!#8z%9!#8z,5!|V&9!#8z,5!xN&9!#8z,5!xN&9!$s?-!t2'!#8z,5!xb&9!#8z,5!#5j$!s7,61!s733!s735!s739!s73;!s73=!s73@!s73B!s73D!s73E!s73F!s73G!s73J!s73L!s73O!s73Q!s73!~O%Q!#ioHS9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:H!#ir$8=Q:H!s/$>Q:G!s/$?Q:F!s/$@Q:E!s/$AQ:D!s/$BQ:C!s/$CQ:B!s/$DQ:A!s/$EQ:@!s/$FQ:?!s/$GQ:>!s/$HQ:=!s/$IQ:<!s/$JQ:;!s/$KQ::!s/$LQ:9!s/$MQ:8!s/$NQ:7!s/$OQ:6!s/$PQ:5!s/$QQ:4!s/$RQ:3!s/$SQ:!uE%TQ:1!s/$UQ:0!s/$VQ9~!s/$WQ9}!s/$XQ9|!s/$YQ9{!s/$ZQ9z!s/$[Q9y!s/$\Q9x!s/$]Q9w!s/$^Q9v!s/$_Q9u!s/$`Q9t!s/$aQ9s!s/$bQ9r!s/$cQ9q!s/$dQ9p!s/$eQ9o!s/$fQ9n!s/$gQ9m!s/$hQ9l!s/$iQ9k!s/$jQ9j!s/$kQ9i!s/$lQ9h!s/$mQ9g!s/$nQ9f!s/$oQ9e!s/$pQ9d!s/$qQ9c!s/$rQ9b!s/$sQ9a!s/$tQ9`!s/$uQ9_!s/$vQ9^!s/$wQ9]!s/$xQ9\!s/$yQ9[!s/$zQ9Z!s/${Q9Y!s/$|Q9X!s/$}Q9W!s/$~Q9VQ1cQ90Q9U!s/$1Q9T!s/$2Q9S!s/$3Q9R!s/$4Q9Q!s/$5Q9P!s/$6Q9O!s/$7Q9N!s/$8Q9M!s/$9Q9L!s/$:Q9K!s/$;Q9J!s/$<Q9I!s/$=Q9!{,$9>Q9!{,$9?Q9!{,$9@Q9!{,$9AQ9DQ7ZQ9BQ9CQ!#iq$5|!#iq~!#iqrO3!#\M%5|Q!#\\-5|Q!#\W&!#VG^m!#VG,GO2S:I!#ULE7l!sS$!#Wrh:IQ!#YJ'5{O2S:J!tQDy!#Q=$!tQlJ!u|$!#X?F5{!#X?35{Q7|O2eQ80Q84Q87Q88Q!#UmdQ!#Uh$:JQ:IO3Q7nQ!#UKFQ8<Q5{!we$!#UF/!s+$5!s+$!#U20MQ1_!#U2'KQ5}!#U22~!#>U-1p!s7$S:!$Pq-u!s:&!#Qz,1x!s:&!$mW-{!s:&!#Qz-0!s:&!#Qz-4!s:&!#Qz-<!s:&!#Qz,2?!s:&!#Qz,2B!s:&!#Qz,2F!s:&!#Qz,2J!s:&!#Qz,2M!s:&!#Qz,2R!s:&!#Qz,2V!s:&!#Qz,2X!s:&!#Qz,2b!s:&!#Qz,2h!s:&!#Qz,2r!s:&!#Qz,2t!s:&!#Qz,2!v^'!#Qz,2~!s:&!#Qz-2!s:&!#Qz-8!s:&!#Qz-;!s:&!#Qz-!vr'!#Qz-!vr'!#Qz-G!s:&!#Qz,3!vr'!#Qz,3!vr'!#Qz,3P!s:&!#Qz,3S!s:&!#Qz,3W!s:&!#Qz,3[!s:&!#Qz,3_!s:&!#Qz,3d!s:&!#Qz,3!wB'!#Qz,3!{G%S:!#Qz,3o!s:&!#Qz,3s!s:&!#Qz,3w!s:&!#Qz,3|!s:&!#Qz-!{J'!#Qz-5!s:&!#Qz-=!s:&!#Qz-A!s:&!#Qz-D!s:&!#Qz,4I!s:&!#Qz,4L!s:&!#Qz,4!wB'!#Qz,4!wB'!#Qz,4Y!s:&!#Qz,4\!s:&!#Qz,4`!s:%;!#Qz,4c!s:&!#Qz,4g!s:&!#Qz,4k!s:&!#3f,4n!s:&!#Qz,4!#3f%;!#Qz,4!#3f%;!#Qz,4!wB&;!#Qz-!wB&;!#Qz-!#3f%;!#Qz-7!s:&!#Qz-!#3z%;!#Qz-@!s:&!#Qz-!wV&;!#Qz-H!s:&!#Qz-!|-&;!#Qz-!|-&;!#Qz,5Q!s:&!#Qz-T!s:&!#Qz-!#46%;!#cv,5!w~&;!#cv,5^!s:&!#cv,5!w~'!#cv,5!w~'!#cv,5!|B&;!#cv,5j!s:&!#cv,5m!s:&!#cv,5!#8z%;!#8z,5!|V&;!#8z,5!xN'!#8z,5!xN'!$b;-!t2'!#8z,5!xb'!#8z,5!#5j%;!#8z,61!s:$!s7-3!s735!s739!s73;!s73=!s73@!s73B!s73D!s73E!s73F!s73G!s73J!s73L!s73O!s73Q!s73!~R%!#U5GS;RO2S;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<WO2S<X!#U8$:KQ<X!s/$LQ<W!s/$MQ<V!s/$NQ<U!s/$OQ<T!s/$PQ<S!s/$QQ<R!s/$RQ<Q!s/$SQ<P!s/$TQ<O!s/$UQ<N!s/$VQ<M!s/$WQ<L!s/$XQ<K!s/$YQ<J!s/$ZQ<I!s/$[Q<H!s/$\Q<G!s/$]Q<F!s/$^Q<E!s/$_Q<D!s/$`Q<C!s/$aQ<B!s/$bQ<A!s/$cQ<@!s/$dQ<?!s/$eQ<>!s/$fQ<=!s/$gQ<<!s/$hQ<;!s/$iQ<:!s/$jQ<9!s/$kQ<8!s/$lQ<7!s/$mQ<6!s/$nQ<5!s/$oQ<4!s/$pQ<3!s/$qQ<!v}%rQ<1!s/$sQ<0!s/$tQ;~!s/$uQ;}!s/$vQ;|!s/$wQ;{!s/$xQ;z!s/$yQ;y!s/$zQ;x!s/${Q;w!s/$|Q;v!s/$}Q;u!s/$~Q;tQ1cQ;0Q;s!s/$1Q;r!s/$2Q;q!s/$3Q;p!s/$4Q;o!s/$5Q;n!s/$6Q;m!s/$7Q;l!s/$8Q;k!s/$9Q;j!s/$:Q;i!s/$;Q;h!s/$<Q;g!s/$=Q;f!s/$>Q;e!s/$?Q;d!s/$@Q;c!s/$AQ;b!s/$BQ;a!s/$CQ;`!s/$DQ;_!s/$EQ;^!s/$FQ;]!s/$GQ;\!s/$HQ;[!s/$IQ;Z!s/$JQ;Y!s/$KQ;!{,$;LQ;!{,$;MQ;!{,$;NQ;!{,$;OQ;!{,$;PQ;SQ7ZQ;QQ;R!#UA&~!#UA~!#UAt!#UC+~!#UC0~!#UCsKO2S<Y!#UCIK!#Spj<Y!#UC,}O2S<Z!#UCFK!sS$!tQjZ!#UCL}!#UC4}!#UC~<ZQ<Y!#UCQ}!we$!#UCHTQ1^!#UC'SQ60!#UC161!#>c-1p!s7$S<!#Qc,1u!s:&!%Z1-x!s:&!%>O-{!s:&!#Qc-0!s:&!#Qc,24!s:&!#Qc,2<!s:&!#Qc,2?!s:&!#Qc,2B!s:&!#Qc,2F!s:&!#Qc,2J!s:&!#Qc,2M!s:&!#Qc,2R!s:&!#Qc,2V!s:&!#Qc,2X!s:&!#Qc,2b!s:&!#Qc,2h!s:&!#Qc,2r!s:&!#Qc,2t!s:&!#Qc,2!v^'!#Qc,2~!s:&!#Qc-2!s:&!#Qc-8!s:&!#Qc-;!s:&!#Qc-!vr'!#Qc,3!vr'!#Qc,3G!s:&!#Qc,3!vr'!#Qc,3!vr'!#Qc,3P!s:&!#Qc,3S!s:&!#Qc,3W!s:&!#Qc,3[!s:&!#Qc,3_!s:&!#Qc,3d!s:&!#Qc,3!wB'!#Qc,3!{G%S=!#Qc,3o!s:&!#Qc,3s!s:&!#Qc,3w!s:&!|--3|!s:&!#Qc-!{J&=!#Qc-5!s:&!#Qc-=!s:&!#Qc,4A!s:&!#Qc,4D!s:&!#Qc,4I!s:&!#Qc,4L!s:&!#Qc,4!wB&=!#Qc,4!wB&=!#Qc,4Y!s:&!#Qc,4\!s:&!#Qc,4`!s:&!#Qc,4c!s:&!#Qc,4g!s:&!#Qc,4k!s:&!#Qc,4n!s:&!#Qc,4!#3f%=!#Qc,4!#3f%=!#Qc,4!wB'!#Qc-!wB'!#Qc-!#3f%=!#Qc-7!s:&!#Qc-!#3z%=!#Qc-@!s:&!#Qc-!wV'!#Qc-H!s:&!#Qc,5!|-&=!#Qc-!|-&=!#Qc-Q!s:&!#Qc,5T!s:&!#c_,5!#46%=!#c_,5!w~'!#c_,5^!s:&!#c_,5!w~'!#c_,5!w~'!#c_,5!|B&=!#c_,5j!s:&!#c_,5m!s:&!#c_,5!#8z%=!#8z,5!|V'!#8z,5!xN'!#8z,5!xN'!#8z,1!t2'!#8z,5!xb'!#8z,5!#5j%=!#8z,61!s:&!#8z,63!s:$!s7-5!s739!s73;!s73=!s73@!s73B!s73D!s73E!s73F!s73G!s73J!s73L!s73O!s73Q!s73!~U%!#UFES=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=nO2S=oO2S=pO2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=yO2S=zO2S={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@O2S>AO2S>BO2S>CO2S>DO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>j!#UI$<[Q>j!s/$\Q>i!s/$]Q>h!s/$^Q>g!s/$_Q>f!s/$`Q>e!s/$aQ>d!s/$bQ>c!s/$cQ>b!s/$dQ>a!s/$eQ>`!s/$fQ>_!s/$gQ>^!s/$hQ>]!s/$iQ>\!s/$jQ>[!s/$kQ>Z!s/$lQ>Y!s/$mQ>X!s/$nQ>W!s/$oQ>V!s/$pQ>U!s/$qQ>T!s/$rQ>S!s/$sQ>R!s/$tQ>Q!s/$uQ>P!s/$vQ>O!s/$wQ>N!s/$xQ>M!s/$yQ>L!s/$zQ>K!s/${Q>J!s/$|Q>I!s/$}Q>H!s/$~Q>GQ1cQ=0Q>F!s/$1Q>E!s/$2Q>D!s/$3Q>C!s/$4Q>B!s/$5Q>A!s/$6Q>@!s/$7Q>?!s/$8Q>>!s/$9Q>=!s/$:Q><!s/$;Q>;!s/$<Q>:!s/$=Q>9!s/$>Q>8!s/$?Q>7!s/$@Q>6!s/$AQ>5!s/$BQ>4!s/$CQ>3!s/$DQ>!xo$=EQ>1!s/$FQ>0!s/$GQ=~!s/$HQ=}!s/$IQ=|!s/$JQ={!s/$KQ=z!s/$LQ=y!s/$MQ=x!s/$NQ=w!s/$OQ=v!s/$PQ=u!s/$QQ=t!s/$RQ=s!s/$SQ=r!s/$TQ=q!s/$UQ=p!s/$VQ=o!s/$WQ=n!s/$XQ=m!s/$YQ=l!s/$ZQ=k!s/$[Q=!{,$=\Q=!{,$=]Q=!{,$=^Q=!{,$=_Q=!{,$=`Q=!{,$=aQ=dQ7ZQ=bQ=c!#UR%61!#UR~!#URv!#UT'61!#UT/61!#UTsSO2S>k!#UTIS!#T%j>k!#UT+60O2S>l!#UTFS!sS$!tQjl!#UTK60!#UT360!#UT~>lQ>k!#UTP60!we$!#UTHYQ1]!#UT'XQ62!#UT23!#UT23O3S>!&%o-u!s:&!%G3-x!s:&!%f@-{!s:&!#QL,20!s:&!#QL,24!s:&!#QL,2<!s:&!#QL,2?!s:&!#QL,2B!s:&!#QL,2F!s:&!#QL,2J!s:&!#QL,2M!s:&!#QL,2R!s:&!#QL,2V!s:&!#QL,2X!s:&!#QL,2b!s:&!#QL,2h!s:&!#QL,2r!s:&!#QL,2t!s:%?!#QL,2!v^&?!#QL,2~!s:&!#QL-2!s:&!w~-38!s:&!#QL,3;!s:&!#QL,3!vr&?!#QL,3!vr&?!#QL,3G!s:&!#QL,3!vr&?!#QL,3!vr&?!#QL,3P!s:&!#QL,3S!s:&!#QL,3W!s:&!#QL,3[!s:&!#QL,3_!s:&!#QL,3d!s:&!#QL,3!wB&?!#QL,3!{G%S?!#QL,3o!s:&!#QL,3s!s:&!#QL,3w!s:&!#QL,3|!s:&!#QL-!{J&?!#QL,45!s:&!#QL,4=!s:&!#QL,4A!s:&!#QL,4D!s:&!#QL,4I!s:&!#QL,4L!s:&!#QL,4!wB'!#QL,4!wB'!#QL,4Y!s:&!#QL,4\!s:&!#QL,4`!s:&!#QL,4c!s:&!#QL,4g!s:&!#QL,4k!s:&!#QL,4n!s:&!#QL,4!#3f%?!#QL,4!#3f%?!#QL,4!wB'!#QL-!wB'!#QL-!#3f%?!#QL-7!s:&!#QL-!#3z%?!#QL-@!s:&!#QL,5!wV'!#QL-H!s:&!#QL-!|-'!#QL,5!|-'!#QL,5Q!s:&!#cH,5T!s:&!#cH,5!#46%?!#cH,5!w~'!#cH,5^!s:&!#cH,5!w~'!#cH,5!w~'!#cH,5!|B'!#cH,5j!s:&!#cH,5m!s:&!#cH,5!#8z%?!#8z,5!|V'!#8z,5!xN'!#8z,5!xN'!&;&-!t2'!#8z,5!xb'!#8z,5!#5j&!#8z,61!s:&!#8z,63!s:&!#8z,6!}N%!s7-9!s73;!s73=!s73@!s73B!s73D!s73E!s73F!s73G!s73J!s73L!s73O!s73Q!s73!~X%!#UWCS?vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1O2S@2O2S@3O2S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@DO2S@EO2S@FO2S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2S@VO2S@WO2S@XO2S@YO2S@ZO2S@[O2S@\O2S@]O2S@^O2S@_O2S@`O2S@aO2S@bO2S@cO2S@dO2S@eO2S@fO2S@gO2S@hO2S@iO2S@jO2S@kO2S@lO2S@mO2S@nO2S@oO2S@pO2S@qO2S@rO2S@sO2S@tO2S@uO2S@vO2S@wO2S@xO2S@yO2S@zO2S@{O2S@|O2S@}O2S@~!#UZ$>mQ@~!s/$nQ@}!s/$oQ@|!s/$pQ@{!s/$qQ@z!s/$rQ@y!s/$sQ@x!s/$tQ@w!s/$uQ@v!s/$vQ@u!s/$wQ@t!s/$xQ@s!s/$yQ@r!s/$zQ@q!s/${Q@p!s/$|Q@o!s/$}Q@n!s/$~Q@mQ1cQ?0Q@l!s/$1Q@k!s/$2Q@j!s/$3Q@i!s/$4Q@h!s/$5Q@g!s/$6Q@f!s/$7Q@e!s/$8Q@d!s/$9Q@c!s/$:Q@b!s/$;Q@a!s/$<Q@`!s/$=Q@_!s/$>Q@^!s/$?Q@]!s/$@Q@\!s/$AQ@[!s/$BQ@Z!s/$CQ@Y!s/$DQ@X!s/$EQ@W!s/$FQ@V!s/$GQ@U!s/$HQ@T!s/$IQ@S!s/$JQ@R!s/$KQ@Q!s/$LQ@P!s/$MQ@O!s/$NQ@N!s/$OQ@M!s/$PQ@L!s/$QQ@K!s/$RQ@J!s/$SQ@I!s/$TQ@H!s/$UQ@G!s/$VQ@F!s/$WQ@E!s/$XQ@D!s/$YQ@C!s/$ZQ@B!s/$[Q@A!s/$\Q@@!s/$]Q@?!s/$^Q@>!s/$_Q@=!s/$`Q@<!s/$aQ@;!s/$bQ@:!s/$cQ@9!s/$dQ@8!s/$eQ@7!s/$fQ@6!s/$gQ@5!s/$hQ@4!s/$iQ@3!s/$jQ@!zs$?kQ@1!s/$lQ@0!s/$mQ?!{,$?nQ?!{,$?oQ?!{,$?pQ?!{,$?qQ?!{,$?rQ?!{,$?sQ?!{,$?tQ?wQ7ZQ?uQ?v!#Uc&3!#Uc~!#Ucx!#Ue+3!#Ue03!#UesXO2SA0!#UeIX!#T:jA0!#Ue,2O2SA1!#UeFX!sS$!tQj1!#UeL2!#Ue42!#Ue~A1QA0!#UeQ2!we$!#UeE!#U\%\Q64!#U\25!#U\25O3SA!#Q+,1u!s:&!sN/x!s:&!#Q+,1{!s:&!#Q+,20!s:&!#Q+,24!s:&!#Q+,2<!s:&!#Q+,2?!s:&!#Q+,2B!s:&!#Q+,2F!s:&!#Q+,2J!s:&!#Q+,2M!s:&!#Q+,2R!s:&!#Q+,2V!s:&!#Q+,2X!s:&!%3/-b!s:&!%3/-h!s:&!%3/-r!s:&!%3/-t!s:&!%3/-!v^'!%3/-~!s:&!#Q+,32!s:&!#Q+,38!s:&!#Q+,3;!s:&!#Q+,3!vr'!#Q+,3!vr'!#Q+,3G!s:&!#Q+,3!vr'!#Q+,3!vr'!#Q+,3P!s:&!#Q+,3S!s:&!#Q+,3W!s:&!%3/-[!s:&!%3/-_!s:&!%3/-d!s:&!%3/-!wB'!%3/-!{G%SA!%3/-o!s:&!%3/-s!s:&!%3/-w!s:&!%3/-|!s:&!#Q+,4!{J'!#Q+,45!s:&!#Q+,4=!s:&!#Q+,4A!s:&!#Q+,4D!s:&!#Q+,4I!s:&!#Q+,4L!s:&!#Q+,4!wB'!#Q+,4!wB'!#Q+,4Y!s:&!#Q+,4\!s:&!%3/-`!s:&!%3/-c!s:&!%3/-g!s:&!%3/-k!s:&!%3/-n!s:&!%3/-!#3f&!%3/-!#3f&!%3/-!wB'!#Q+-!wB'!#Q+-!#3f&!#Q+-7!s:&!#Q+,5!#3z&!#Q+-@!s:&!#Q+-!wV'!#Q+,5H!s:&!#Q+,5!|-'!#Q+,5!|-'!#c$,5Q!s:&!#c$,5T!s:&!%3/-!#46&!%3/-!w~'!%3/-^!s:&!%3/-!w~'!%3/-!w~'!%3/-!|B'!%3/-j!s:%B!%3/-m!s:&!%3/-!#8z%B!%3/-!|V&B!#8z,5!xN&B!%3/-!xN&B!&H;-!t2'!%3/-!xb&B!$`3-!#5j%B!#8z,61!s:&!#8z,63!s:&!#8z,6!}N&B!#8z,69!s:$!s7-;!s73=!s73@!s73B!s73D!s73E!s73F!s73G!s73J!s73L!s73O!s73Q!s73!~[%!#U_ASB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2SBNO2SBOO2SBPO2SBQO2SBRO2SBSO2SBTO2SBUO2SBVO2SBWO2SBXO2SBYO2SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2SBgO2SBhO2SBiO2SBjO2SBkO2SBlO2SBmO2SBnO2SBoO2SBpO2SBqO2SBrO2SBsO2SBtO2SBuO2SBvO2SBwO2SBxO2SByO2SBzO2SB{O2SB|O2SB}O2SB~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5O2SC6O2SC7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2SC>O2SC?O2SC@O2SCAO2SCBO2SCCO2SCDO2SCE!#Ub$A2QCE!s/$3QCD!s/$4QCC!s/$5QCB!s/$6QCA!s/$7QC@!s/$8QC?!s/$9QC>!s/$:QC=!s/$;QC<!s/$<QC;!s/$=QC:!s/$>QC9!s/$?QC8!s/$@QC7!s/$AQC6!s/$BQC5!s/$CQC4!s/$DQC3!s/$EQC!u&%FQC1!s/$GQC0!s/$HQB~!s/$IQB}!s/$JQB|!s/$KQB{!s/$LQBz!s/$MQBy!s/$NQBx!s/$OQBw!s/$PQBv!s/$QQBu!s/$RQBt!s/$SQBs!s/$TQBr!s/$UQBq!s/$VQBp!s/$WQBo!s/$XQBn!s/$YQBm!s/$ZQBl!s/$[QBk!s/$\QBj!s/$]QBi!s/$^QBh!s/$_QBg!s/$`QBf!s/$aQBe!s/$bQBd!s/$cQBc!s/$dQBb!s/$eQBa!s/$fQB`!s/$gQB_!s/$hQB^!s/$iQB]!s/$jQB\!s/$kQB[!s/$lQBZ!s/$mQBY!s/$nQBX!s/$oQBW!s/$pQBV!s/$qQBU!s/$rQBT!s/$sQBS!s/$tQBR!s/$uQBQ!s/$vQBP!s/$wQBO!s/$xQBN!s/$yQBM!s/$zQBL!s/${QBK!s/$|QBJ!s/$}QBI!s/$~QBHQ1cQB0QBG!s/$1QBF!s/$2QB!{,$B3QB!{,$B4QB!{,$B5QB!{,$B6QB!{,$B7QB!{,$B8QB!{,$B9QB!{,$B:QB=Q7ZQB;QB<!#Uk&5!#Uk~!#Ukz!#Um+5!#Um05!#Ums\O2SCF!#UmI\!#TBjCF!#Um,4O2SCG!#UmF\!sS$!tQjG!#UmL4!#Um44!#Um~CGQCF!#UmQ4!we$!#UmCO4!s$'i272HApB0127i281m!s1$8i292Σ!s2$9o").
Qed.

(* ARTM_A reads the vm maps, the eager budget and artm_sys, never the file system *)
Lemma rta_with_fs : forall Σ mo fs, ARTM RTA Σ mo -> ARTM RTA Σ (with_fs fs mo).
Proof. intros Σ mo fs H. exact H. Qed.

Theorem rta_read_heap : read_icontract_heap RTA.
Proof. eapply read_heap_ok; first [exact rta_art_facts | exact rta_rd | exact rta_shw_g | exact rip_proof]. Qed.

Theorem rta_write_fileW : write_icontract_fileW RTA.
Proof. eapply write_fileW_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_write_fileA : write_icontract_fileA RTA.
Proof. eapply write_fileA_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_read_heap_any : read_icontract_heap_any RTA.
Proof. eapply read_heap_any_ok; first [exact rta_art_facts | exact rta_rd | exact rta_shw_g | exact rip_proof]. Qed.

Theorem rta_write_fileA_nc : write_icontract_fileA_nc RTA.
Proof. eapply write_fileA_nc_ok; first [exact rta_art_facts | exact rta_wr | exact rta_shw_g | exact rta_with_fs | exact rip_proof]. Qed.

Theorem rta_asan_memmove : memmove_icontract RTA e_asan_memmove.
Proof. eapply asan_memmove_lift; first [exact rta_art_facts | exact rip_proof | exact rta_mm | exact rta_shw_g]. Qed.

Theorem rta_memmove : memmove_icontract RTA e_memmove.
Proof. eapply memmove_lift; first [exact rta_art_facts | exact rip_proof | exact rta_mm | exact rta_shw_g]. Qed.

Theorem rta_strrchr : (forall Σ m, ART RTA Σ m -> ro_cells asegs m 0x1610a5 [C1 (Z_to_bv 8 1)]) -> strrchr_icontract RTA.
Proof.
  intros FLG. eapply strrchr_lift; first [exact rta_art_facts | exact rip_proof | exact rta_shw_g
                                        | intros Σ m HA; exact (rta_sr Σ m HA (FLG Σ m HA))].
Qed.
