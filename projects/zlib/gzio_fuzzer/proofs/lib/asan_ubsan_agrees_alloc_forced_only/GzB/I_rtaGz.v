(* SPDX-License-Identifier: MIT *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_state RT_rep RT_artfacts RT_icfacts TopA_iodefs I_consts I_qck R_m2s I_strnlenw I_strlen R_isPoisoned F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import IcptGz I_readH I_writeH I_amemmovew I_memmoveL I_strrchr I_strrchrL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_I_rtaGz () := KReplay.lz_vm "##B8C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface3rts!t%q6RT_rep3RTAI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!w#{ARTK!tK15Logic3and01!wBrF_achk4chkr!vx>Z!vSI1I!u-<!vLp3GzB7I_rtaGz;rta_chkr_cs!vU82or02!tg82eq00!xV<4prod!sF/!v460K!sdA!v/92or!tF4!s@%5False!s}4!s],1K!u?;1C46Stdlib5Lists4List2In!tp=list!xF/!sF81!~Jx6CS_ACCI!u%'9micromega:ZM!s1';ZArith!tB$!wn?!tv$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!}3?!sF$1!t@A=!t@0C!y7<4find!#5r?1C5!sc&6!zq%6BinInt1Z2le!v~I5!si>t!#9_y8SEGTOP_A!tJ<>pow_pos_nonneg!sN<3pow!#4~74True00!s_<:pow!t'&!x[<:comparison!sp>7!sL%e!{XE4!sIE7!u`=sub".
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
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro.
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

(* asan_inited as the __asan_memmove fast path reads it, through its GOT cell *)
Lemma rta_inited_got : forall Σ m, ART RTA Σ m ->
  ro_cells bsegs m 0xc95d8 [C8 (Z_to_bv 64 0xd2a59)] /\ ro_cells bsegs m 0xd2a59 [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

Lemma ro_row : forall m a cs, Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro -> In (a, cs) io_ro -> ro_cells bsegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Lemma rw_row : forall m a cs, Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw -> In (a, cs) io_rw -> rw_cells bsegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Local Ltac in_rows := cbv [io_ro io_rw]; cbn [In]; repeat (first [left; reflexivity | right]).

Lemma rta_m2s : forall Σ m, ART RTA Σ m -> m2s_cells m.
Proof. intros Σ m HA. exact (proj2 (proj2 (proj2 (proj2 (rta_icells_all Σ m HA))))). Qed.

Lemma rta_inited : forall Σ m, ART RTA Σ m -> rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)].
Proof.
  intros Σ m HA. destruct (rta_icells_all Σ m HA) as (_ & _ & _ & (_ & _ & _ & _ & _ & AI & _) & _). exact AI.
Qed.

Lemma rta_rd : forall Σ m, ART RTA Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m g_REAL_read [C8 (Z_to_bv 64 e_musl_read)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (rw_row m); [exact (proj1 (rta_io Σ m HA))| unfold g_REAL_read, e_musl_read; in_rows].
Qed.

Lemma rta_wr : forall Σ m, ART RTA Σ m ->
  rw_cells bsegs m g_asan_inited [C1 (Z_to_bv 8 1)] /\ ro_cells bsegs m 0xca7b8 [C8 (Z_to_bv 64 0xc727c)] /\ m2s_cells m.
Proof.
  intros Σ m HA. split; [exact (rta_inited Σ m HA)| split; [| exact (rta_m2s Σ m HA)]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

Lemma rta_mm : forall Σ m, ART RTA Σ m -> amm_inited m /\ m2s_cells m.
Proof. intros Σ m HA. split; [exact (rta_inited_got Σ m HA)| exact (rta_m2s Σ m HA)]. Qed.

(* the REAL(strrchr) cell; the flag byte is the caller's until io_ro carries it *)
Lemma rta_sr : forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)] ->
  icells_sn m /\ icells_sl m /\ srr_cells m /\ m2s_cells m.
Proof.
  intros Σ m HA FLG.
  destruct (rta_icells_all Σ m HA) as (_ & _ & _ & ICS & M2S).
  split; [exact ICS| split; [exact (rta_icells_sl Σ m HA)| split; [split; [exact FLG|]| exact M2S]]].
  apply (ro_row m); [exact (proj2 (rta_io Σ m HA))| in_rows].
Qed.

(* frx_cell_gz (GzFPB/BridgeB), the REAL(frexpl) cell *)
Lemma rta_frx : forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0xca7a8 [C8 (Z_to_bv 64 0xba714)].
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

(* rod_chk_fp_gz (GzFPB/BridgeB): fmt_fp's six read-only strings, at GzFPA/A/F_fpA_kit's addresses *)
Lemma rta_rod : forall Σ m, ART RTA Σ m ->
  chkr m 79898 18 /\ chkr m 82472 1 /\ chkr m 0x16fcc 3 /\ chkr m 0x18ecc 3 /\ chkr m 0x1dfa9 3 /\ chkr m 0x1ea2d 3.
Proof.
  ltac2:(KReplay.run1z (kr_t_I_rtaGz ()) [] "#'scp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2g0000g001KS10O1g002dS11g003GS12g003eS13Q!s%1g004JS14O1O1S15O1S16O1S17!s7%8O1!sq$4oQ11Q12Q16O1O1O1pB1!t=%5QQ10f1f0O3g006lS19g007GS1:f1g008aS1;!t7%9?S1<!tE$<Q!s/&!s%2<!s%'!tW$=O1S1>!t>%!s$%S1?!s5/O1S1@Q!t,$Q!sT%AO1!tV$9dS1BQ1:f1!sE'!t/+3!tJ1<!tP43Q!v,'CO1S1D!s2%E!tG1!tM'F!s,%G!t5$4O1O3S1HQ!tJ5!uh/<!s%4!s;%!t=$I!t67O1S1J!s/'K!s}$<!tt+LO3S1M!tBH3!tB1!sA+4!t&'NO1S1OO1S1P!tR7Q!s/'RQ!tE%S!tE0<!vd1<!ud@!u7,T!s|'U!t@5V!s1,W!tB&X!t?3<!t?1!tQ8TO1S1Y!t-5Z!s51[!t2&\O2S1]O2S1^O2S1_O2g00:?S1`f2f1Q!z4,!tM2!z]4af0g00;cS1bg00<=S1cg00<Wg00=7S1dQ1dO2S1eg00=US1fQ!s9$!zs1!yL2!xH2!sD+!x&$gO1S1h!tJ%i!tS'j!td1!s$%!t24!yE2!s[$S1k!s`44S1lQ!tx,@Q1aO4S1m!}/$>5S1nQ1cQ1eQ!uDEk!tcD!s%8<Q!uR,oO1S1pO1S1qO1S1r!t{5sQ1mO3S1tQ!thKr!tcH<Q!tA%u!tA5v!tA&w!tALu!tAH!sR%!ud$xO1S1y!tI5z!tI&{!tILy!tIH<Q1x!t<2!t>$|!t>&}!t>C<!s%=!sG+!z|$~O1S20!t:4!s$-!zyC!s2-!soAO4S21!u7%22!vOF!}7/!tE5~!t#,S23!t>7!v07!s5-!s[9O4S24!ts&5!tsI!w52!sD>!#9e9!s$%S26!s517!t;X!s%%O!sq18O1S29!s8/:O!tK2;O4S2<!up&=!up62;!yy9!sq5>O4S2?!sq&@!sq7>!#4%E<Q!u$/!t23AO4S2B!t2&C!t27A!|j=!z}128!s{'D!t0/!#?j-4S2F!t:&G!}1E!sa/!x2:!sQ+!#A#$2HO1S2!y534S2J!tD&K!|>K!sk%S2L!tQ;<Q!sB/O4S2M!t2&N!#3[E!sj+H!tz2!||;<!s%4!sr2!#A1%S2O!sx3S2!#AM24S2Q!t{&R!#6pJ!sk3!y+F!sd/OO1S2S!t]%T!sp1S2!#Ay-4S2V!tj&W!y9FU!t`;!vO8<Q!tK3!tH1X!tH&YQ!#>NM!ul5AO1S2ZO1S2[O1S2\O1S2]O1S2^!t9%S2_!tH/S2`!t+'!tx/_!tl3a!tl&b!tlI!su'2^O1S2cO1S2dO1S2e!tJ1f!sb$!u>+!tJ%e!tJ3g!tJ&h!v8L!z[/<Q!v$%iO1S2!#C&$2kO1S2l!t601S2m!st-!~A2!#BV'S2nO1S2o!tl,p!tl&q!#4o6m!uW'!sv$2n!uM/r!s_&s!x_O!uS4!#Q/%2tO1S2uO1S2vO1S2wO1S2!#?f3S2y!w86!u`0v!sZ3O!t}&!#A^%2!#A^I3Q!w#'S2|!sn'!w#0!s=,O4S2}!t,&~!ywO!s22!v>%6O1S30O1S31O1S32O1S33O1S34O1S35!ta$3!sK$7!uZ/!t44<Q!sG1O4S38!tt%39!wzK36!t>%:!t72!x9-!sB/O4S3;!t2&<!v$L!sm%5O1S3=O1S3!#UY,S3?!tB-!s3%O4S3@!t3&A!u?L!s{$S3B!u?>B!u?1C!t2&D!xAN!u7%E!t:%F!t:5!xT'!sB/O4S3G!t:&H!uFL!t2&IO!uF=I!t21!#=_%3K!w_O!sp%!#Tg$3L!s,%M!s~-!{z1!sU&!sG0O4S3N!tI&O!viOLO1S3P!tA%QO!u]4!vi+Q!t:1R!t:&S!viLPO1S3!#:{/!t21!sL%!#;D04S3U!t7&V!#686y!t:91!#;>02tO!uU$W!s|%S3X!s,%Y!t81Z!t8&[!#6iQ<Q!t$'!s$1!s[B!ts,3Q!#48$\!sl7!s$&4S3]!tn&^!tnO!s/$2!#WQH!s[11<Q2iO!vG$_O!t_8`!t_&a!vOQ!su7!x6C!s8'2ZO1S3bO!te$c!sn5!tg%d!tg&e!tgL!s/'!sz9!s[=!vN-3bO1S3f!sf7!td%!#@0%3h!#:[N!t++fO1S3i!t&7!sc1!vT2<Q3iO1S3jO1S3!#\d63l!te&m!x4N3!#\Q>!~011<Q3!z=74S3n!tH&o!#6%Q!t]2A!sx%S3pO1S3qO1S3rO1S3sO!tr=!vG/<Q!sQ5O4S3t!tm&u!y\O<Q!tK%v!tK>!|s1!sQ5O4S3w!tK&x!{%U!ux$yO1S3zO!v6${!tV4!y82{!tL3!#\m%3}!y&OzO!u>2!y&@!#_K2!tH&~!tH%40!y&U<Q3p!so%S4!t&4!xj<4!tU742!tU&3!tUW!uX&\!tY%4O1S45O1S4!#[=,S47!th6<Q!s=,O4S4!#Dw%49!#6_P!t7/!t43!xh/!s_-!to%:O1S4;!sc44S4!#[v%4=!#4jM!sp%S4>!tV4<!tV-<Q!sG1O4S4!#\A%4@!wDO<Q!u6%!~m$S4B!tD:!uz'!sG1O4S4!#E`%4!#E`N!t<'E!t<4!sH'!sN&E!t<3!#\U%4G!#5SY32O1S4HO1S4IO1S4JO1S4K!t\%L!t\4!~L-1<Q!sG1O4S4!#[a%4N!urO!t<&O!t<4!t9+!sN%O!t<3P!t<&Q!xNR!uZ$R!tD%S!tD4!#5'0!sG1O4S4T!tD&U!uZO!t<&V!t<7!|]+<Q!sG1O4S4W!t<&X!xNR<Q!x>%YO1S4ZO1S4[!t%0!w$5!s[%!sL2O4S4\!tQ&]!#3EM4ZO!ug$^!tA4!yY2^!t<3_!t<&`!#;uP!u_%a!tD%b!tD43!w00!sG1O4S4c!tD&d!uZOa!sl0!x@43!s]6!|x%eO1S4fO1S4g!si3O4S4h!t[&i!yxO!sp$S4j!t^4!u$-1<Q!sG1O4S4k!t<&l!|TR!u6$m!tD%n!tD7!#7B-n!tD3o!tD&p!uZO!t<&q!t<7!uZ/q!t<3!#^=%4s!|TU!wr$tO1S4u!tL%v!tL7!ub/v!tL3!#Bc%4x!ubO!t<&y!t<=!ub%y!t<3!#^z%4{!x>R!uZ$|!tD%}!tD4!{</<Q!sG1O4S4!#BO%50!uZO!t<%51!t<7!vp-!sG1O4S5!#B6%5!#B6O!s{'33O1S54O1S55!t#0!tN,!sf@!sl&!s`4!s$-4S56!tq&7!tqU3Q2!#Tr9!zk@3Q2]O1S58O1S5!#ua44S5:!tb&;!{mR3Q!vM%<O1S5=O1S5>!tf9!vA1!sL3O4S5!#Br%5@!#6gM5=!sn2!t>8!sW'!tt%A!sY3O4S5!#xN%5C!zcN!sp5!vI?55O1S5DO1S5E!tN5!#C3%5!#C3I<Q!sk3!vA=D!t<2!t>$H!t>&I!w3O!yP$S5J!tF7!xK/J!t<3K!t<&L!#=PP!zn%M!tD%N!tD=!sS%N!tD3O!tD&P!uZO!t<&Q!t<7!u]-!sG1O4S5!#c6%5!#c6@!u#'!#aX$!t/3!sD$!#al,4S5!#E&%5!#E&F<!tq0!s%&!$@O3S5V!tF3!v_%V!tF/!#E4%5X!uEF!#@f7!s>%!$%>-5!uO$S5ZO1S5!#D|/!sx$!u4/!t_%!$=;/!te%!#EH%5!#EHH!t463!s%4!x>%!$>b3!t>%^!t>&_!t>:<!un-!v'2!s%%h!sr%S5`!t/5!vg1!va/<Q!sV7O4S5!#{H%5b!t_=!sx2!w^2!#~m%S5!#bg%S5dO!tb6!yY-!sG1S5eO4S5f!tV&g!tV65e!x?1!uP2!#d064S5!#FZ%5i!#9yS!ub0!x7-S5!#aN5!sr=<Q5!#a~85!#G/%5l!{sC!tZ2!s%+8!sz1S5mO!t_1!{]/m!tK1!#cK%5!#cKO!tK/!s8%!#<`21S5p!s5/!#3T5!sG1O4S5q!tZ&r!tZH!$9=0Q27O4S5!$Bu%5!$BuC!{#2<Q1!$$}&1S5!$An/!u17!$B704S5!$Bz%5!$Bz-m!s:&!#HM7G!w_'!$OR$5yO4S5!#Gi$!sU7K!x6-!$Nr&5{O4S5|!sZ<R!sZ-!$Mz&5}O4S5~!sZ<W!z01!$M?+60O4S61!s_<[!vE6!$Lv162O4S63!si<!}<A3Q2!w<&S64O1S6!$$s$6!xt-!u21<Q!sB/O4S67!tIN<Q65O1S6!|j0!}E6!sG1O4S69!t4P1<Q6!#|#$6:!t9:!t_+:!t93;!vjQ!u&$2w!t<%<!sm%S6=!tA0!~6'!s=,O4S6>!vXQ!t&&O1S6?!t&3!s8'O4S6@!xzS!$1d-S6A!t&4A!t&,B!t&;!$7s%<!t,7!#9344S6C!sp<f!tw'!ss/<Q2d!sk5D!sk<!$5U,!$61,6E!y]Q!s5-4!|,$FO1S6GO1S6HO!vL$!$BT/!xZ0!v[&I!u&3J!{0T!$Ad8!w171<Q!tl%K!sY3O4S6L!{?S!sm%S6M!tK7!u[/!$,L26N!#4>V<Q!v~%!#gA%S6P!tF=!sU%P!tF3Q!}rT<Q!t>,R!t>43!t>1R!t>3S!t>$g00>OS6TO2!s$GS6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2Q1bQ1tQ7Y!s/$wQ7X!s/${Q7W!s/$}Q7VQ1bQ22Q7U!s/$5Q7T!s/$=Q7S!s/$@Q7R!s/$CQ7Q!s/$GQ7P!s/$KQ7O!s/$NQ7N!s/$RQ7M!s/$WQ7L!s/$YQ7K!s/$bQ7J!s/$hQ7I!s/$qQ7H!s/$sQ7G!s/${Q7F!s/$~Q7EQ1bQ39Q7D!s/$<Q7C!s/$AQ7B!s/$DQ7A!s/$HQ7@!s/$KQ7?!s/$OQ7>!s/$SQ7=!s/$VQ7<!s/$[Q7;!s/$^Q7:!s/$aQ79!s/$eQ78!s/$hQ77!s/$mQ76!s/$oQ75!s/$uQ74!s/$xQ73!s/$}Q7!w-$40Q71!s/$3Q70!s/$9Q6~!s/$=Q6}!s/$@Q6|!s/$DQ6{!s/$GQ6z!s/$NQ6y!s/$QQ6x!s/$UQ6w!s/$XQ6v!s/$]Q6u!s/$`Q6t!s/$dQ6s!s/$iQ6r!s/$lQ6q!s/$pQ6p!s/$sQ6o!s/$xQ6n!s/${Q6mQ1bQ50Q6l!s/$3Q6k!s/$7Q6j!s/$;Q6i!s/$@Q6h!s/$CQ6g!s/$GQ6f!s/$IQ6e!s/$LQ6d!s/$PQ6c!s/$SQ6b!s/$UQ6a!s/$XQ6`!s/$]Q6_!s/$_Q6^!s/$bQ6]!s/$gQ6\!s/$iQ6[!s/$lQ6Z!s/$oQ6!{,$5rQ6!{,$5tQ6!{,$5wQ6Vg00>lS7ZQ5xQ6Ug00?FS7[Q1eQ1mO2O3!s$~!s$pg00?`S7\!u0%g00@7S7]!s4$lQ!s/&s!s/'v!s/'z!s/'|!s/&21!s/'4!s/'<!s/'?!s/'B!s/'F!s/'J!s/'M!s/'Q!s/'V!s/'X!s/'a!s/'g!s/'p!s/'r!s/'!tg'2}!s/&38!s/';!s/'@!s/'C!s/'G!s/'!t^'3N!s/'R!s/'U!s/'Z!s/']!s/'`!s/'d!s/'!tp'3!vb'3n!s/'t!s/'w!s/'!vb'3~!s/&42!s/'!u3'4!vk'4!vk'4!u3'4!vk'4!vb'4P!s/'T!s/'W!s/'\!s/'_!s/'c!s/'h!s/'k!s/'o!s/'!v}'4!u&'4!w-'4!u&'5!u&'56!s/':!s/'!u&'5!xo'5!u&'5H!s/'K!s/'O!s/'!w@'5!u<'5!u<'5!u<'5^!s/'!y2'5f!s/'!uE'5!uE'5!wI'5q!s/'!{?'5!{?+m!s8'!uW'5!wd'5!u`'6!{Q'63!s/'7!s/'9!s/'!z''6>!s/'!z4'6!u{'6!x0'6D!s/'E!s/'!zF'6L!s/'!zO'6!|/'6Sg00@WS7^Q1eO1!~HE!s$~!s$vS7_O3eQ!#4G,A7S7`!s:$^g00BSS7aO1g00C?S7bQ!s3'_S7cQ1d!s3$D=S7d!s3+[S7eg00E?S7f!s;'EjS7gg00FIS7hQ7hg00FiS7ig00GIS7jQ1dg00H4S7k!#HUB!s%%!#^=1!s$'S7lO2S7mg00HWS7nQ!sv&@O2S7oO4g00I>S7pO7g00I^Q!tp&Q7iO2S7qg00J@f0f2Q7[g00K2S7rg00KRS7sO2Q1cQ!s6$L2f0f2O2Q7sO3dg00L^!u7%M=S7tf1O3O4S7ui204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00M[S7vQ7l!u#$f0i237__arith!sI$3Q7^!wG$Q!wO&Q!wJ&Q!wE&Q7e!uI,gQ!w1$Q7iQ!w#$Q7og00N7S7w!v5'aO2S7xO4Q7pO7Q7qQ7u!t{%!to%!tf+N^S7y!$}7%2f0!t[hxQ!we,!x]D!s%%<Q2S!xf9!xl'zO2S7{!uGBQ7vQ1aQ7z!uB/vQ1ag00O:S7|O2eg00PZ!tg'!#ZJ$7}!s6$EO1S7~O2S80Q7yQ7tQ7}O2S81Q7v!s4$~O2!s?%g00QBQ7}!s9$S82O2!%4Z$S83!s/'4!s['!si$5g00Q_S86g00R;!s`%f1O3pB0000i242HapB0124S87Q85Q86!sf&!t',pB1!sF$8f1!{'%R_g00SE!t4'O2Q81eO1S89Q8!x2ag00SfS8:!x='oO3Q7ng00TI!s9$!xJ$7}O2Q12!#s<$3S8;!wcEg00TlS8<Q1a!{o$!uT$!wp'i256__sat!sV%5i26!s6%!sF%6!s<%O:Q19Q1HQ1_Q!%08&GQ5yf0Q1b!#T'&lQ5z!#T</s!s7$S8!$Cx-v!s:&>!s:-z!s:&?!s:-|!s:&!$#R,21!s:&!$b&,24!s:&B!s:-<!s:&!#~i,2?!s:&!$Bx,2B!s:&E!s:-F!s:&F!s:-J!s:&!#~9,2M!s:&!$a>,2Q!s:&!#}I,2V!s:&J!s:-X!s:&!$`n,2a!s:&!#|o,2g!s:&M!s:-p!s:&!$BD,2r!s:&!$`C,2!vr'!#|I,2}!s:&!$Aj,38!s:&!$uz,3;!s:&!#{o,3@!s:&T!s:-C!s:&!#{@,3G!s:&!$_R,3!v^'!$uB,3N!s:&!#z\,3R!s:&!$tH,3U!s:&Z!s:-Z!s:&!$_L,3]!s:&\!s:-`!s:&!#z%,3d!s:&!$^@,3!w-'!#y9,3!{3%S8!$?q,3n!s:&!$]C,3t!s:&!#x<,3w!s:&c!s:-!{6'!$?K,3~!s:&!$\R,42!s:&f!s:-!wj'!#wp,4!{J'!$[P,4!{J'!#wF,4!wj'j!s:-!{J'k!s:-!{6'!#v?,4P!s:&!$Zu,4T!s:&n!s:-W!s:&!#uV,4\!s:&!$=z,4_!s:&!$tp,4c!s:&!#t^,4h!s:&!$=H,4k!s:&!#tC,4o!s:&!$YT,4!{r'v!s:-!wV'!#s_,4!|-'!#s_,4!wV'y!s:,5!wV'z!s:-6!s:&!$<T,5:!s:&|!s:-!wV'!$XQ,5!#3z&!$t,,5!wV&9!$<-,5H!s:&1!s:-K!s:&!%5#,5O!s:&!#6v,5!|V&94!s:-!w~&9!%3n,5!w~&96!s:-!w~&9!$:Y,5^!s:&8!s:-!#4^%9!$VV,5f!s:&:!s:-!x:&9!$9m,5!x:&9!$t#,5!|j&9!#8z,5q!s:&!#8z,5!#9J%9!#8z,5!#9J%9!$9N-m!s:&!#8z,5!xb&9!#8z,5!}N%!s7-~!s7261!s733!s737!s739!s73;!s73>!s73@!s73B!s73C!s73D!s73E!s73J!s73L!s73N!s73Q!s73S!s7%!#ieHS9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9sO2S9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:H!#ih$8=Q:H!s/$>Q:G!s/$?Q:F!s/$@Q:E!s/$AQ:D!s/$BQ:C!s/$CQ:B!s/$DQ:A!s/$EQ:@!s/$FQ:?!s/$GQ:>!s/$HQ:=!s/$IQ:<!s/$JQ:;!s/$KQ::!s/$LQ:9!s/$MQ:8!s/$NQ:7!s/$OQ:6!s/$PQ:5!s/$QQ:4!s/$RQ:3!s/$SQ:!uE%TQ:1!s/$UQ:0!s/$VQ9~!s/$WQ9}!s/$XQ9|!s/$YQ9{!s/$ZQ9z!s/$[Q9y!s/$\Q9x!s/$]Q9w!s/$^Q9v!s/$_Q9u!s/$`Q9t!s/$aQ9s!s/$bQ9r!s/$cQ9q!s/$dQ9p!s/$eQ9o!s/$fQ9n!s/$gQ9m!s/$hQ9l!s/$iQ9k!s/$jQ9j!s/$kQ9i!s/$lQ9h!s/$mQ9g!s/$nQ9f!s/$oQ9e!s/$pQ9d!s/$qQ9c!s/$rQ9b!s/$sQ9a!s/$tQ9`!s/$uQ9_!s/$vQ9^!s/$wQ9]!s/$xQ9\!s/$yQ9[!s/$zQ9Z!s/${Q9Y!s/$|Q9X!s/$}Q9W!s/$~Q9VQ1bQ90Q9U!s/$1Q9T!s/$2Q9S!s/$3Q9R!s/$4Q9Q!s/$5Q9P!s/$6Q9O!s/$7Q9N!s/$8Q9M!s/$9Q9L!s/$:Q9K!s/$;Q9J!s/$<Q9I!s/$=Q9!{,$9>Q9!{,$9?Q9!{,$9@Q9!{,$9AQ9DQ7ZQ9BQ9CQ!#ig$5z!#ig~!#igrO3!#\C%5zQ!#\R-5zQ!#\M&!#V=^m!#V=,GO2S:I!#ULE7l!sS$!#Whh:IQ!#Y@'5yO2S:J!tQDy!#Q=$!tQlJ!u|$!#X?F5y!#X?35yQ7|O2eQ80Q84Q87Q88Q!#UmdQ!#Uh$:JQ:IO3Q7nQ!#UKFQ8<Q5y!we$!#UF/!s+$5!s+$!#U20MQ1^!#U2'KQ5{!#U22|!#>U-1s!s7$S:!%3j-v!s:&!$Ok-z!s:&!#Qz,1|!s:&!#Qz-1!s:&!#Qz-4!s:&!#Qz-<!s:&!#Qz,2?!s:&!#Qz,2B!s:&!#Qz,2F!s:&!#Qz,2J!s:&!#Qz,2M!s:&!#Qz,2Q!s:&!#Qz,2V!s:&!#Qz,2X!s:&!#Qz,2a!s:&!#Qz,2g!s:&!#Qz,2p!s:&!#Qz,2r!s:&!#Qz,2!vr'!#Qz,2}!s:&!#Qz-8!s:&!#Qz-;!s:&!#Qz-@!s:&!#Qz-C!s:&!#Qz-G!s:&!#Qz-!v^'!#Qz,3N!s:&!#Qz,3R!s:&!#Qz,3U!s:&!#Qz,3Z!s:&!#Qz,3]!s:&!#Qz,3`!s:&!#Qz,3d!s:&!#Qz,3!w-'!#Qz,3!{3%S:!#Qz,3n!s:&!#Qz,3t!s:&!#Qz,3w!s:&!#Qz,3!{6'!#Qz,3~!s:&!#Qz-2!s:&!#Qz-!wj'!#Qz-!{J'!#Qz-!{J'!#Qz-!wj'!#Qz-!{J'!#Qz,4!{6'!#Qz,4P!s:&!#Qz,4T!s:&!#Qz,4W!s:&!#Qz,4\!s:&!#Qz,4_!s:%;!#Qz,4c!s:&!#Qz,4h!s:&!#Qz,4k!s:&!#3f,4o!s:&!#Qz,4!{r&;!#Qz,4!wV&;!#Qz,4!|-&;!#Qz,4!wV&;!#Qz-!wV&;!#Qz-6!s:&!#Qz-:!s:&!#Qz-!wV&;!#Qz-!#3z%;!#Qz-!wV&;!#Qz-H!s:&!#Qz-K!s:&!#Qz,5O!s:&!#Qz-!|V&;!#Qz-!w~&;!#cv,5!w~&;!#cv,5!w~&;!#cv,5^!s:&!#cv,5!#4^%;!#cv,5f!s:&!#cv,5!x:'!#cv,5!x:'!#cv,5!|j&;!#8z,5q!s:&!#8z,5!#9J%;!#8z,5!#9J%;!%#<-m!s:&!#8z,5!xb'!#8z,5!}N&;!#8z,5!xv%!s7,61!s733!s737!s739!s73;!s73>!s73@!s73B!s73C!s73D!s73E!s73J!s73L!s73N!s73Q!s73S!s7%!#U5FS;RO2S;SO2S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;gO2S;hO2S;iO2S;jO2S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO2S;yO2S;zO2S;{O2S;|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<EO2S<FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<WO2S<X!#U8$:KQ<X!s/$LQ<W!s/$MQ<V!s/$NQ<U!s/$OQ<T!s/$PQ<S!s/$QQ<R!s/$RQ<Q!s/$SQ<P!s/$TQ<O!s/$UQ<N!s/$VQ<M!s/$WQ<L!s/$XQ<K!s/$YQ<J!s/$ZQ<I!s/$[Q<H!s/$\Q<G!s/$]Q<F!s/$^Q<E!s/$_Q<D!s/$`Q<C!s/$aQ<B!s/$bQ<A!s/$cQ<@!s/$dQ<?!s/$eQ<>!s/$fQ<=!s/$gQ<<!s/$hQ<;!s/$iQ<:!s/$jQ<9!s/$kQ<8!s/$lQ<7!s/$mQ<6!s/$nQ<5!s/$oQ<4!s/$pQ<3!s/$qQ<!v}%rQ<1!s/$sQ<0!s/$tQ;~!s/$uQ;}!s/$vQ;|!s/$wQ;{!s/$xQ;z!s/$yQ;y!s/$zQ;x!s/${Q;w!s/$|Q;v!s/$}Q;u!s/$~Q;tQ1bQ;0Q;s!s/$1Q;r!s/$2Q;q!s/$3Q;p!s/$4Q;o!s/$5Q;n!s/$6Q;m!s/$7Q;l!s/$8Q;k!s/$9Q;j!s/$:Q;i!s/$;Q;h!s/$<Q;g!s/$=Q;f!s/$>Q;e!s/$?Q;d!s/$@Q;c!s/$AQ;b!s/$BQ;a!s/$CQ;`!s/$DQ;_!s/$EQ;^!s/$FQ;]!s/$GQ;\!s/$HQ;[!s/$IQ;Z!s/$JQ;Y!s/$KQ;!{,$;LQ;!{,$;MQ;!{,$;NQ;!{,$;OQ;!{,$;PQ;SQ7ZQ;QQ;R!#UA&|!#UA~!#UAt!#UC+|!#UC0|!#UCsKO2S<Y!#UCIK!#Spj<Y!#UC,{O2S<Z!#UCFK!sS$!tQjZ!#UCL{!#UC4{!#UC~<ZQ<Y!#UCQ{!we$!#UCHSQ1]!#UC'RQ5}!#UC2~!#>c-1s!s7$S<!%],-v!s:&!#Qc,1z!s:&!$wb-|!s:&!#Qc-1!s:&!#Qc,24!s:&!#Qc,2<!s:&!#Qc,2?!s:&!#Qc,2B!s:&!#Qc,2F!s:&!#Qc,2J!s:&!#Qc,2M!s:&!#Qc,2Q!s:&!#Qc,2V!s:&!#Qc,2X!s:&!#Qc,2a!s:&!#Qc,2g!s:&!#Qc,2p!s:&!#Qc,2r!s:&!#Qc,2!vr'!#Qc,2}!s:&!#Qc-8!s:&!#Qc-;!s:&!#Qc-@!s:&!#Qc-C!s:&!#Qc,3G!s:&!#Qc,3!v^'!#Qc,3N!s:&!#Qc,3R!s:&!#Qc,3U!s:&!#Qc,3Z!s:&!#Qc,3]!s:&!#Qc,3`!s:&!#Qc,3d!s:&!#Qc,3!w-'!#Qc,3!{3%S<!#Qc,3n!s:%=!#Qc,3t!s:&!#Qc,3w!s:&!#Qc,3!{6&=!|--3~!s:&!#Qc-2!s:&!#Qc-!wj&=!#Qc-!{J&=!#Qc-!{J&=!#Qc,4!wj&=!#Qc,4!{J&=!#Qc,4!{6&=!#Qc,4P!s:&!#Qc,4T!s:&!#Qc,4W!s:&!#Qc,4\!s:&!#Qc,4_!s:&!#Qc,4c!s:&!#Qc,4h!s:&!#Qc,4k!s:&!#Qc,4o!s:&!#Qc,4!{r&=!#Qc,4!wV'!#Qc,4!|-&=!#Qc,4!wV'!#Qc-!wV'!#Qc-6!s:&!#Qc-:!s:&!#Qc-!wV'!#Qc-!#3z%=!#Qc-!wV'!#Qc,5H!s:&!#Qc-K!s:&!#Qc-O!s:&!#Qc-!|V&=!#c_,5!w~'!#c_,5!w~'!#c_,5!w~'!#c_,5^!s:&!#c_,5!#4^%=!#c_,5f!s:&!#c_,5!x:'!#c_,5!x:'!#c_,5!|j'!#8z,5q!s:&!#8z,5!#9J%=!#8z,5!#9J%=!%mu-m!s:&!#8z,5!xb'!#8z,5!}N'!#8z,5!xv'!#8z,6!#9r$!s7-3!s737!s739!s73;!s73>!s73@!s73B!s73C!s73D!s73E!s73J!s73L!s73N!s73Q!s73S!s7%!#UFDS=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=nO2S=oO2S=pO2S=qO2S=rO2S=sO2S=tO2S=uO2S=vO2S=wO2S=xO2S=yO2S=zO2S={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@O2S>AO2S>BO2S>CO2S>DO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2S>KO2S>LO2S>MO2S>NO2S>OO2S>PO2S>QO2S>RO2S>SO2S>TO2S>UO2S>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2S>^O2S>_O2S>`O2S>aO2S>bO2S>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>j!#UI$<[Q>j!s/$\Q>i!s/$]Q>h!s/$^Q>g!s/$_Q>f!s/$`Q>e!s/$aQ>d!s/$bQ>c!s/$cQ>b!s/$dQ>a!s/$eQ>`!s/$fQ>_!s/$gQ>^!s/$hQ>]!s/$iQ>\!s/$jQ>[!s/$kQ>Z!s/$lQ>Y!s/$mQ>X!s/$nQ>W!s/$oQ>V!s/$pQ>U!s/$qQ>T!s/$rQ>S!s/$sQ>R!s/$tQ>Q!s/$uQ>P!s/$vQ>O!s/$wQ>N!s/$xQ>M!s/$yQ>L!s/$zQ>K!s/${Q>J!s/$|Q>I!s/$}Q>H!s/$~Q>GQ1bQ=0Q>F!s/$1Q>E!s/$2Q>D!s/$3Q>C!s/$4Q>B!s/$5Q>A!s/$6Q>@!s/$7Q>?!s/$8Q>>!s/$9Q>=!s/$:Q><!s/$;Q>;!s/$<Q>:!s/$=Q>9!s/$>Q>8!s/$?Q>7!s/$@Q>6!s/$AQ>5!s/$BQ>4!s/$CQ>3!s/$DQ>!xo$=EQ>1!s/$FQ>0!s/$GQ=~!s/$HQ=}!s/$IQ=|!s/$JQ={!s/$KQ=z!s/$LQ=y!s/$MQ=x!s/$NQ=w!s/$OQ=v!s/$PQ=u!s/$QQ=t!s/$RQ=s!s/$SQ=r!s/$TQ=q!s/$UQ=p!s/$VQ=o!s/$WQ=n!s/$XQ=m!s/$YQ=l!s/$ZQ=k!s/$[Q=!{,$=\Q=!{,$=]Q=!{,$=^Q=!{,$=_Q=!{,$=`Q=!{,$=aQ=dQ7ZQ=bQ=c!#UR&~!#UR~!#URv!#UT+~!#UT0~!#UTsRO2S>k!#UTIR!#T%j>k!#UT,}O2S>l!#UTFR!sS$!tQjl!#UTL}!#UT4}!#UT~>lQ>k!#UTQ}!we$!#UTHXQ1\!#UT'WQ60!#UT161!#UT161O3S>!&&|-v!s:&!#QL,1z!s:&!%E]-|!s:&!#QL,21!s:&!#QL,24!s:&!#QL,2<!s:&!#QL,2?!s:&!#QL,2B!s:&!#QL,2F!s:&!#QL,2J!s:&!#QL,2M!s:&!#QL,2Q!s:&!#QL,2V!s:&!#QL,2X!s:&!#QL,2a!s:&!#QL,2g!s:&!#QL,2p!s:&!#QL,2r!s:%?!#QL,2!vr&?!#QL,2}!s:&!#QL-8!s:&!w~-3;!s:&!#QL,3@!s:&!#QL,3C!s:&!#QL,3G!s:&!#QL,3!v^&?!#QL,3N!s:&!#QL,3R!s:&!#QL,3U!s:&!#QL,3Z!s:&!#QL,3]!s:&!#QL,3`!s:&!#QL,3d!s:&!#QL,3!w-&?!#QL,3!{3%S?!#QL,3n!s:&!#QL,3t!s:&!#QL,3w!s:&!#QL,3!{6&?!#QL,3~!s:&!#QL-2!s:&!#QL-!wj'!#QL,4!{J&?!#QL,4!{J&?!#QL,4!wj'!#QL,4!{J&?!#QL,4!{6&?!#QL,4P!s:&!#QL,4T!s:&!#QL,4W!s:&!#QL,4\!s:&!#QL,4_!s:&!#QL,4c!s:&!#QL,4h!s:&!#QL,4k!s:&!#QL,4o!s:&!#QL,4!{r'!#QL,4!wV'!#QL,4!|-'!#QL,4!wV'!#QL-!wV'!#QL-6!s:&!#QL-:!s:&!#QL-!wV'!#QL,5!#3z%?!#QL-!wV'!#QL-H!s:&!#QL-K!s:&!#QL,5O!s:&!#cH,5!|V'!#cH,5!w~'!#cH,5!w~'!#cH,5!w~'!#cH,5^!s:&!#cH,5!#4^%?!#cH,5f!s:&!#cH,5!x:'!#cH,5!x:'!#cH,5!|j'!#8z,5q!s:&!#8z,5!#9J%?!#8z,5!#9J%?!%w}-m!s:&!#8z,5!xb'!#8z,5!}N'!#8z,5!xv'!#8z,6!#9r%?!#8z,63!s:$!s7-7!s739!s73;!s73>!s73@!s73B!s73C!s73D!s73E!s73J!s73L!s73N!s73Q!s73S!s7%!#UWBS?vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1O2S@2O2S@3O2S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@DO2S@EO2S@FO2S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2S@VO2S@WO2S@XO2S@YO2S@ZO2S@[O2S@\O2S@]O2S@^O2S@_O2S@`O2S@aO2S@bO2S@cO2S@dO2S@eO2S@fO2S@gO2S@hO2S@iO2S@jO2S@kO2S@lO2S@mO2S@nO2S@oO2S@pO2S@qO2S@rO2S@sO2S@tO2S@uO2S@vO2S@wO2S@xO2S@yO2S@zO2S@{O2S@|O2S@}O2S@~!#UZ$>mQ@~!s/$nQ@}!s/$oQ@|!s/$pQ@{!s/$qQ@z!s/$rQ@y!s/$sQ@x!s/$tQ@w!s/$uQ@v!s/$vQ@u!s/$wQ@t!s/$xQ@s!s/$yQ@r!s/$zQ@q!s/${Q@p!s/$|Q@o!s/$}Q@n!s/$~Q@mQ1bQ?0Q@l!s/$1Q@k!s/$2Q@j!s/$3Q@i!s/$4Q@h!s/$5Q@g!s/$6Q@f!s/$7Q@e!s/$8Q@d!s/$9Q@c!s/$:Q@b!s/$;Q@a!s/$<Q@`!s/$=Q@_!s/$>Q@^!s/$?Q@]!s/$@Q@\!s/$AQ@[!s/$BQ@Z!s/$CQ@Y!s/$DQ@X!s/$EQ@W!s/$FQ@V!s/$GQ@U!s/$HQ@T!s/$IQ@S!s/$JQ@R!s/$KQ@Q!s/$LQ@P!s/$MQ@O!s/$NQ@N!s/$OQ@M!s/$PQ@L!s/$QQ@K!s/$RQ@J!s/$SQ@I!s/$TQ@H!s/$UQ@G!s/$VQ@F!s/$WQ@E!s/$XQ@D!s/$YQ@C!s/$ZQ@B!s/$[Q@A!s/$\Q@@!s/$]Q@?!s/$^Q@>!s/$_Q@=!s/$`Q@<!s/$aQ@;!s/$bQ@:!s/$cQ@9!s/$dQ@8!s/$eQ@7!s/$fQ@6!s/$gQ@5!s/$hQ@4!s/$iQ@3!s/$jQ@!zs$?kQ@1!s/$lQ@0!s/$mQ?!{,$?nQ?!{,$?oQ?!{,$?pQ?!{,$?qQ?!{,$?rQ?!{,$?sQ?!{,$?tQ?wQ7ZQ?uQ?v!#Uc%61!#Uc~!#Ucx!#Ue'61!#Ue/61!#UesWO2SA0!#UeIW!#T:jA0!#Ue+60O2SA1!#UeFW!sS$!tQj1!#UeK60!#Ue360!#Ue~A1QA0!#UeP60!we$!#UeE!#U\%[Q62!#U\23!#U\23O3SA!'/4-v!s:&!sN/z!s:&!#Q+,1|!s:&!#Q+,21!s:&!#Q+,24!s:&!#Q+,2<!s:&!#Q+,2?!s:&!#Q+,2B!s:&!#Q+,2F!s:&!#Q+,2J!s:&!#Q+,2M!s:&!#Q+,2Q!s:&!#Q+,2V!s:&!#Q+,2X!s:&!%3/-a!s:&!%3/-g!s:&!%3/-p!s:&!%3/-r!s:&!%3/-!vr'!%3/-}!s:&!#Q+,38!s:&!#Q+,3;!s:&!#Q+,3@!s:&!#Q+,3C!s:&!#Q+,3G!s:&!#Q+,3!v^'!#Q+,3N!s:&!#Q+,3R!s:&!#Q+,3U!s:&!#Q+,3Z!s:&!#Q+,3]!s:&!%3/-`!s:&!%3/-d!s:&!%3/-!w-'!%3/-!{3%SA!%3/-n!s:&!%3/-t!s:&!%3/-w!s:&!%3/-!{6'!%3/-~!s:&!#Q+,42!s:&!#Q+,4!wj'!#Q+,4!{J'!#Q+,4!{J'!#Q+,4!wj'!#Q+,4!{J'!#Q+,4!{6'!#Q+,4P!s:&!#Q+,4T!s:&!#Q+,4W!s:&!#Q+,4\!s:&!%3/-_!s:&!%3/-c!s:&!%3/-h!s:&!%3/-k!s:&!%3/-o!s:&!%3/-!{r'!%3/-!wV'!%3/-!|-'!%3/-!wV'!#Q+-!wV'!#Q+-6!s:&!#Q+,5:!s:&!#Q+-!wV'!#Q+-!#3z&!#Q+-!wV'!#Q+,5H!s:&!#Q+,5K!s:&!#c$,5O!s:&!#c$,5!|V'!#c$,5!w~'!%3/-!w~'!%3/-!w~'!%3/-^!s:&!%3/-!#4^&!%3/-f!s:&!%3/-!x:&B!%3/-!x:&B!%3/-!|j&B!%3/-q!s:&!#8z,5!#9J%B!%3/-!#9J%B!'?w-m!s:&!%3/-!xb&B!%3/-!}N&B!$`3-!xv&B!#8z,6!#9r%B!#8z,63!s:&!#8z,67!s:$!s7-9!s73;!s73>!s73@!s73B!s73C!s73D!s73E!s73J!s73L!s73N!s73Q!s73S!s7%!#U_@SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBLO2SBMO2SBNO2SBOO2SBPO2SBQO2SBRO2SBSO2SBTO2SBUO2SBVO2SBWO2SBXO2SBYO2SBZO2SB[O2SB\O2SB]O2SB^O2SB_O2SB`O2SBaO2SBbO2SBcO2SBdO2SBeO2SBfO2SBgO2SBhO2SBiO2SBjO2SBkO2SBlO2SBmO2SBnO2SBoO2SBpO2SBqO2SBrO2SBsO2SBtO2SBuO2SBvO2SBwO2SBxO2SByO2SBzO2SB{O2SB|O2SB}O2SB~O2SC0O2SC1O2SC2O2SC3O2SC4O2SC5O2SC6O2SC7O2SC8O2SC9O2SC:O2SC;O2SC<O2SC=O2SC>O2SC?O2SC@O2SCAO2SCBO2SCCO2SCDO2SCE!#Ub$A2QCE!s/$3QCD!s/$4QCC!s/$5QCB!s/$6QCA!s/$7QC@!s/$8QC?!s/$9QC>!s/$:QC=!s/$;QC<!s/$<QC;!s/$=QC:!s/$>QC9!s/$?QC8!s/$@QC7!s/$AQC6!s/$BQC5!s/$CQC4!s/$DQC3!s/$EQC!u&%FQC1!s/$GQC0!s/$HQB~!s/$IQB}!s/$JQB|!s/$KQB{!s/$LQBz!s/$MQBy!s/$NQBx!s/$OQBw!s/$PQBv!s/$QQBu!s/$RQBt!s/$SQBs!s/$TQBr!s/$UQBq!s/$VQBp!s/$WQBo!s/$XQBn!s/$YQBm!s/$ZQBl!s/$[QBk!s/$\QBj!s/$]QBi!s/$^QBh!s/$_QBg!s/$`QBf!s/$aQBe!s/$bQBd!s/$cQBc!s/$dQBb!s/$eQBa!s/$fQB`!s/$gQB_!s/$hQB^!s/$iQB]!s/$jQB\!s/$kQB[!s/$lQBZ!s/$mQBY!s/$nQBX!s/$oQBW!s/$pQBV!s/$qQBU!s/$rQBT!s/$sQBS!s/$tQBR!s/$uQBQ!s/$vQBP!s/$wQBO!s/$xQBN!s/$yQBM!s/$zQBL!s/${QBK!s/$|QBJ!s/$}QBI!s/$~QBHQ1bQB0QBG!s/$1QBF!s/$2QB!{,$B3QB!{,$B4QB!{,$B5QB!{,$B6QB!{,$B7QB!{,$B8QB!{,$B9QB!{,$B:QB=Q7ZQB;QB<!#Uk&3!#Uk~!#Ukz!#Um+3!#Um03!#Ums[O2SCF!#UmI[!#TBjCF!#Um,2O2SCG!#UmF[!sS$!tQjG!#UmL2!#Um42!#Um~CGQCF!#UmQ2!we$!#UmCO4!s$'i272HApB0127i281m!s1$8i292Σ!s2$9o").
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

Theorem rta_strrchr : (forall Σ m, ART RTA Σ m -> ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)]) -> strrchr_icontract RTA.
Proof.
  intros FLG. eapply strrchr_lift; first [exact rta_art_facts | exact rip_proof | exact rta_shw_g
                                        | intros Σ m HA; exact (rta_sr Σ m HA (FLG Σ m HA))].
Qed.
