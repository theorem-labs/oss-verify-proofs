(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/Malloc/ASlot_M5D.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A F_mm_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface F_malloc_bigw F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocNat MallocFacts_AS MallocKit_A3 ASlot_W0 ASlot_W1 ASlot_W9 ASlot_W12 ASlot_W13 ASlot_W14 ASlot_W18 ASlot_I ASlot_M0 ASlot_M3 ASlot_M4P ASlot_M4 ASlot_M5P.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ASlot_M5D () := KReplay.lz_vm "##iZI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t/z4aptr!u4|region00I47Corelib7Numbers7BinNums1Z!uRq!tH&7CeilWinAceil_window_holds!t;~;!t;-I!t5u9!s,%_fp7slot_ok!vw/4Init5Logic2eq!yG}:get_stride!t1{<get_meta_recC56Stdlib6ZArith6BinInt1Z3addK!yn?2!sD=8positive!sKI3!tS<2le!tR@1!}n|optr!t'{5m_memK!yr19Datatypes6option01I!sHC0C35stdpp4base6lookup!~k>N00I!sX'gma!s'%00C4!s:%7n!sV%1N6eq_dec!t,'9countable;N_!s2+C!sq/;gmap_!tP%C!u-;3fst!vs{9s_!#5e$s!#6mz5rkind!~Y}6r_kindK!u5~nd03!wd=snd!}@<6modulo!#5g73a!v5~c:m_last_idx!#3-=t!#4w<mul!tj{;round_up_pg!#34{r_len!uU=sub!sC=pow!#7$F!#3q<4prod00!|b{4ghdr!#4v+9decidable;prod_!#45%!#4N2Z!#4N;>!s]$!#4Q3!#4o,Z!sD-!uKz8s_groups!#>}8or!vn}7cellval!}E}9cell_read!#A9~_shadowK!vE~!vE$1!|I=divK!{|A!#?d{7s_slot!#Gsv!#Fd%Rep9meta!t6$!u=|m_avail!t-~free!zG}!t-%!#31~8m_maplen!#:@{m_sizeclas!ye~_fp7az_metaK!t3~!#NX+1C4!}n&9micromega9SatDivModCZ_mod_nonneg!s,&!~G<>pow_pos!sN&!#7Z74True00!sj<:pow!sf&K!#PA:!#<R<:comparison!t2>7!sL%e!#4C<list01I!v85:ZM!s1';!s|%!w_$!#R>3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!spG3!sIE1K!v=A1!#R#C2!t3E4!uHI5!spE7!#V/=N02!xy<8B!wG&!sH6!|N-CZ!sT$Checker_sou!yV?bool00K!sFA1!t@A=!t@0!sR6!|F&4find!~{B!wP7!~{;!y{E5Psatz06!sOK4!x+>3Pol!ya/!#[353!t6K2!u|<3nat!sEC1!vBN1!zuI!|tF5".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma slot_ok_N st g b r idx n N :
  slot_ok st g b r idx n -> get_stride (get_meta_rec st g) = N + 4 -> 0 <= N -> slot_ok st g b r idx N.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5D ()) [] "##t-p%1p%2p%3p'2g0000g001QS10Q10g002nS11g004OS12Q!s%$g004mp,4CE__O1g006Z!s4/8AS13f7f6f5f4f3f2O6g009hS14!sc%:BS15g00;eS16f8f7O2!s_$=JS17f2g00=gS18g00>ES19Q19g00>jS1:O1O1S1;O1S1<O2S1=O3g00?OS1>g00?kS1?f3O2Q13f:f9f8!tT%Q13f;!s7+5O6f2Q14g00@Ig00AfQ16fRfQ!tT&CDS1@Q10fPO2O3!sO%CfS1AQ11!sG$DHS1Bg00D\S1CQ!v;$E:S1DQ1Cg00ENS1Eg00EgS1FQ11O4g00FES1GQ1CQ1EQ!s<-^S1H!s<$2fQ!u@$G;fSO1O6Q1@Q11!tP/H]g00J=fQ!tQ$K\O3Q1>Q1?g00M<S1I!sm&SO!uu$!w/&MYS1JQ!sC+TO3Q18Q!vp$Q1;!vk%KO1S1LO2Q1?!tQ$N9S1M!t&%fSO2Q1>fSg00NTS1NQ16fWfVO2O1O2O2g00P7S1OQ!s@%XfWO2O1!t1'!t#$PO1S1Q!sm$Q17!s%$!t\'WO3Q1L!sl%SS1RQ15Q16fYfXO2S1SO1!sT$NQ!s1%8Q!xl$2!tF&Q0g00RTfVO1O1!t,&L!sh&ZfY!tp%!u~%Q1J!s?&[fZ!to%!ue'Q1Og00T2S1TQ1T!sL&\f[!sL%<O2fW!t<$TOS1U!uN'!zC&VQ!z`$TlS1WQ!s%,!sD&X!s,%YO1S1ZO2S1[!ts&?fX!v+'fY!t2$!tE&^f]!u+%g00UQS1\!vE%O2S1]g00V1S1^!uG$AQ1^O1Q1BQ1]Q1^Q1D!}_%WP!yw'2g00WnS1_O4S1`g00X!z:/2Q1_g00XhO6S1aQ1^O4Q1GQ10Q1`Q!s7&f1g00YFfa!zK+^f0!zK&!sq$!zu'!s9$!s3'`O3S1b!y\$ZgS1c!xc'!x`'3O3S1d!vf$W!z>&O2!w?$!y01a!y0&Q!y'+cfbO2O1S1ef_O!v2$f!vZ$!vi&!sh%fQ1eO2!vr&dO2O2pB1000!s+%i202ghpB1120i212b'!s2$1!|m%[AS1gg00\cS1hg00^ES1if`!uR,^!|g%!tz4^!tz4`!tq$1f\!tm%<!zp&_hS1jQ1?O1O3!wK$!x{$0O2S1k!|+-RQ1Lf1O2S1lf^!uD+!uN$Og00aJ!sL'!t:$dfcO2S1mO1f`!tR&Lf!|2$!tc&!~L+!s%>P!wO$!s$7!v_223off!vT$2!zH'\!yN$!wX$n!zS,n!zS%!yg'n!yx3nO4g00agS1o!ve%Q1b!vw3`!vw4bfa!vw$^!~d$4g00bGfb!z`+nQ1o!t\%faf^O4O2!zH$cg!yT%Q!#5+&g00eNQ1mO1S1p!vv$Q1pQ1UQ1VQ1QO2S1q!v_%!sV,fnQ16fefd!zC%r!s\&rQ!sQ5hNQ16fffe!sQ%s!sQ&sQ1V!sQ3j1S1tQ16fgff!sT%u!sT&u!t]'!x,/W!#4++!s$'S1vO2S1w!t$%c!t'/kRQ16fhfgO2S1xO1S1y!t'&y!y+4W!s}2!tw+!#6=$y!}h'Y!sC$3!sA-NQ1xO1!#6J&Q1?Q1t!s9$!#7O$!{_$m6Q16fifh!#6T$!uy+!x]1iO3S1z!x`2kfj!v7%{fg!~U%|f0!u=$f0!}B'|Q1{O!|v'O!zW%gQ1hQ1ifl!}v,jO3O2f1O2Q!}<+!{='31o!{;$!s7&g00n[fjfifhfgfffdfGfFfEfDfCfBfAf@f?f>g010BS1}!u7,h!zn$fDO3S1~!wM%!uD$S20!s4'JQ!uX&!|g'S21g0113S22!z<+2!vh+VO2S24!sc'Q!x,&?!z3$!sf'5!s/'6!sN'!s\$7g011[S28g0127S29!t,%f!ul$0!ul$42HapB0124S2:Q27Q28!si'q!~W-!sF$;Q!to&vO2S2<Q!td,v!td,w!td,=!s/'>!t#&!tO&v!tO,!tI'?!tI1w!tI3@Q1}!x|&ofn!x|$2A!vw&B!s\&2AO2Q!w,0!sV$qfp!#>,'!#4y0S2C!uH'ZO2S2D!uH-Z!uH,[!uH,E!s/'F!uH1Z!uH5G!uH1[!uH3Hf1g012[S2Ig0135g013[!x%'O2Q24eS2JO1S2KQ2Ef5Q!s3%LQ2=f8!s3&MQ25!#HZ&14<S2Ng014\S2OO1g015HS2PQ!s3'hS2Q!sP%6FS2R!#=M$2!tT$6dS2SQ12O1O4S2Tg017BS2U!s8$g017`S2Vg018DS2W!s;'8oS2Xg019NS2YQ2Yg019nS2Zg01:NS2[Q!sQ&Q2XQ!sG$Q!sB$;2S2\!tU%;]S2]!u5$:O2S2^g01<@S2_g01<gS2`Q12Q!sG&!#5H%2S2ag01=JS2b!s>$<O2S2cO3S2dO4g01=mS2eO7g01>MS2fQ2YO1Q!tZ9Q!tU'>oS2g!t:$!s+%^Q2cO3Q2aO3g01?Rg01@9!s@$!tB%VO2g01@\!#5_$3O4Q2eO7O8g01A:!t8,!yh$hg01A\f0f2Q!xU$BNS2ig01BnS2j!#4T$!s6$CNf0f!xd$jO3dg01D:!t:$?f!t0$S2ki254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zL$8i294__x2!s4$!uB$1!#G<%f0Q17f!#Fd$!#7c%TQ1T!s8&!ta$!zy28!s+$9f0fp!|o&vfu!}G%lfmO3i2:7__arith!tY$:i2;7__sat38!s7$;i2<!s7&6!s7$<i2=!s7&3!s7$=i2>!s7&2!s7$>!s='?!s=&4!s7$?i2@!s7&5!s7$@!sv'A!s=&7!s7$A!tF'B!s=&9!s7$Bf`Q1~Q21Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2BQ2CQ2DQ2FQ2GQ2HQ!}C$Q!}<$Q!}51DYS2mQ2Og01E9S2ng01EeS2o!sD%FN!s-%G7!s-&X!{8&g01H6S2p!s=%H_S2qQ2qg01I>S2rO1O1S2sO2S2tO3Q!sM$Q2rO2S2u!z]$I]S2vO2Q2N!~F$O3Q!~P&Q2TQ!}x&Q2V!{g9!{~>Q2aQ2_Q!};&!{y%S2w!{S&Q!|i+!t$W!|U%LO2S2xg01JIS2yQ2a!t&4!sk@wQ!s[/O8O8Q2hQ2k!|-%!{z%!{q%!{i%!{a61Q17f0!{a+>!#G[%!s0$=f3!#8z0!{b1Q2lfpfmfKO!zH%:!yx%!z=%!zk%!zw/!zl%!za/!zV/!zK&:f!tm%!#I}-lff!#@c%!|z&lfk!#P,$f;f2Q!#?_-k!#?_$GO3S2z!#;M0!sI'l!#Gr%!#:n+{!{a<!#<]'rfq!~<%|!wz&}!#<]&|!#<]7tfs!#<];~!|ZE!{/&!{,,R!wq$O2!{4a!z2%?O2!yM$^!yM&S30!z,+30!yYC!wd-?f1!#5k0f0f>f=O2!x|kQ2zQ!wd>2}Q!vkG!s%+2mQ2OQ2nQ2o!s5$!#3N$q!s%$sO1S31O!w%$!sD-3!s7-tQ2uO3O3O3Q!#3t:Q!sO$!s+%!#?1$f!s634!x;&4O2O4O4f!xK'3O2O4!xMa`!s++g01K0!s4$xQ2^O3S3!#?'-XO1O2S3!u?$cO3!x{$!sC%!#Lk%2S34!#5;f34!#6=+3!t;%!#6:gdQ2yQ!tqi2x!sr:!w0JQ32Q2a!vh-!sq+O8!s$%!#78Fi2C4__x3!s4$Ci2D4__x4!s4$DQ!{%/1!#Xj00O!yO$!#@5,4!yb$Q17f4!#7z-7f3!sK%4!#8%%Lf5O!su44O2!s=%<O2f6!#8I3!#8U7!s+$C!s+$Df0fs!#5W%yfxO2O1ftf>f<fpfJfNO8!~vkO3i2E2OF!v?$Ei2F2O!#K8$!s8%2!#k6-f1f0ONi2G5so_az!sG$Gi2H5so_sc!s5$Hi2I9so_maplen!s9$Ii2J;so_freeable!s;$Ji2K8!s;&d!s8$Ki2L8so_avail!s8$Li2M8so_mslot!s8$Mi2N7so_!s7+Ni2O6so_q16!s6$Oi2P7so_hdr!u<%Pi2Q8so_nogrp!s8$Qi2R6so_fi!si%Ri2S4so_!t{%Si2T6so_s3!#Fh$Ti2U!t@$mo!tu%Ui2V!sG$!t@&Vi2W!sG$pa!sh%Wi2X5so_li!s5$Xi2Y6so_idx!s6$Yi2Z6so_b!sf&Zi2[5so_b!t~%[i2\7so_kin!t>%\i2]6so_reg!s6$]i2^6so_mem!s6$^!#VD6f=f<!#nX,!x/1Hn60!s#$1!s,&H112^12]12\12[12Z12Y12X12W12V12U12T12S12R!|F$P12O12N12M12L12K12J12I12H!xz$_2N!u?%_i2`3STR!s3$`i2a2SO!s2$ai2b<CEIL_RANGE__!zF$bi2c1N!sG$ci2d1!vj%di2e3!vX'ei2f1r!s1$fi2g1b!s1$gi2h1!v9%hi2i2s!xD%io").
Qed.

Lemma outside_app' W1 W2 a : outside (W1 ++ W2) a <-> outside W1 a /\ outside W2 a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). induction W1 as [|[lo hi] W1 IH]; cbn; [tauto|]. rewrite IH. tauto. Qed.

Lemma arith_prog_dec a c s n : 0 < s ->
  (exists j, 0 <= j <= n /\ a = c + s * j) \/ (forall j, 0 <= j <= n -> a <> c + s * j).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hs. destruct (Z.eq_dec ((a - c) mod s) 0) as [M0|M1].
  - pose proof (Z.div_mod (a - c) s ltac:(lia)) as DM. rewrite M0, Z.add_0_r in DM.
    destruct (Z_le_dec 0 ((a - c) / s)) as [L0|L0]; [destruct (Z_le_dec ((a - c) / s) n) as [L1|L1]|].
    + left. exists ((a - c) / s). split; [lia|]. lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
    + right. intros j Hj E. assert ((a - c) / s = j) by (subst a; replace (c + s * j - c) with (j * s) by lia; rewrite Z_div_mult by lia; lia). lia.
  - right. intros j Hj E. apply M1. subst a. replace (c + s * j - c) with (j * s) by lia. apply Z_mod_mult.
Qed.

Lemma meta_slot_mono stA stB g :
  (forall a, is_Some ((s_areas stA) !! a) -> is_Some ((s_areas stB) !! a)) -> meta_slot stA g -> meta_slot stB g.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HA (ar & arr & kk & Ha & Hk & E). destruct (HA ar ltac:(rewrite Ha; eexists; reflexivity)) as [arr' Ha'].
  exists ar, arr', kk. auto.
Qed.

Definition nreq (sc cnt1 : Z) : Z := UNIT + cnt1 * (UNIT * size_class sc) - IB.
Definition ncls (sc cnt1 : Z) : Z := size_to_class (nreq sc cnt1).

Lemma nest_class sc (SC : 0 <= sc < 48) cnt1 : 1 <= cnt1 <= 32 -> size_class sc * UNIT * cnt1 + UNIT <= 2048 ->
  nreq sc cnt1 = size_class sc * 16 * cnt1 + 12 /\ 0 <= ncls sc cnt1 <= 26 /\ 16 * size_class sc * cnt1 + 16 <= UNIT * size_class (ncls sc cnt1)
  /\ sc < ncls sc cnt1 /\ 0 <= nreq sc cnt1 < 2^32 /\ nreq sc cnt1 + 4 <= 16 * size_class (ncls sc cnt1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C1 SM. pose proof (size_class_range sc SC) as SZR.
  assert (E : nreq sc cnt1 = size_class sc * 16 * cnt1 + 12) by (unfold nreq, UNIT, IB; lia).
  assert (QR : 1 <= size_class sc * cnt1 <= 127) by (unfold UNIT in SM; nia).
  pose proof (stc_q_eq (size_class sc) cnt1 SZR C1 ltac:(unfold UNIT in SM; lia)) as EJ.
  assert (EJ' : ncls sc cnt1 = stc_q (size_class sc * cnt1)) by (unfold ncls; rewrite E; exact EJ).
  destruct (nest_class_props (size_class sc * cnt1) QR) as [J1 J2]. rewrite <- EJ' in J1, J2.
  split; [exact E|]. split; [exact J1|]. split; [unfold UNIT; nia|].
  split.
  { destruct (Z_lt_le_dec sc (ncls sc cnt1)) as [L|GE]; [exact L|]. exfalso.
    destruct (Z.eq_dec (ncls sc cnt1) sc) as [EQ|NE]; [rewrite EQ in J2; nia|].
    pose proof (size_class_mono (ncls sc cnt1) sc ltac:(lia) ltac:(lia)). nia. }
  split; [lia|]. nia.
Qed.

Section LEVEL.
Context {R : Type}.
Variables (f : nat) (k : mstate -> Z -> Malloc.M R) (bail : Malloc.M R) (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (st0 st : mstate) (LB : list block) (lo sc req : Z) (errv : word).
Hypothesis IS : IST st0 st.
Hypothesis ER : ENTRY_REL st0 st.
Hypothesis AC : ALLC st.
Hypothesis SC : 0 <= sc < 48.
Hypothesis RQ : 0 <= req < 2^32.
Hypothesis FIT : req + 4 <= 16 * size_class sc.
Hypothesis TK : ticks_ok st.
Hypothesis UA : unk_agree st o m.
Hypothesis BL : brk_link_ps st s.
Hypothesis CLO : alloc_ceiling <= lo.
Hypothesis LO : lo <= bv_unsigned sp - AS_STACK (S f).
Hypothesis A0 : a0 = Z_to_bv 64 sc.
Hypothesis A1 : a1 = Z_to_bv 64 req.

End LEVEL.
End WithCeiling0.
