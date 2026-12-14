(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Malloc/ASlot_M5D.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocRep F_malloc_free F_malloc_fast F_malloc_entry F_malloc_enframe MallocTree MallocFacts_A MallocHINV MallocKit_A F_mm_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import Malloc_fp MallocKit_A2 AllocSlot_iface F_malloc_join Malloc_iface F_malloc_bigw F_malloc_big.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import MallocNat MallocFacts_AS MallocKit_A3 ASlot_W0 ASlot_W1 ASlot_W9 ASlot_W12 ASlot_W13 ASlot_W14 ASlot_W18 ASlot_I ASlot_M0 ASlot_M3 ASlot_M4P ASlot_M4 ASlot_M5P.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ASlot_M5D () := KReplay.lz_vm "##d2I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4Spec6Malloc6mstate00C!sxk4aptr!tnmregion00I47Corelib7Numbers7BinNums1Z!u4b!t9&7CeilWinAceil_window_holds!t+o;!t+-I!s~f9!s,%_fp7slot_ok!vJ/4Init5Logic2eq!xTn:get_stride!szl<get_meta_recC56Stdlib6ZArith6BinInt1Z3addK!x{?2!sD=8positive!sKI3!tS<2le!tR@1!|]moptr!stl5m_memK!y619Datatypes6option01I!sHC0C35stdpp4base6lookup!}Z>N00I!sX'gma!s'%00C4!s:%7n!sV%1N6eq_dec!t,'9countable;N_!s2+C!sq/;gmap_!tP%C!u-;3fst!vdl9s_!#4E$s!#5>k5rkind!}Wn6r_kindK!tor3!w$=snd!|><6modulo!#4G73a!uop:m_last_idx!}u>t!#3f<mul!t[l;round_up_pg!}{mr_len!u7=sub!sC=pow!#5QF!~`=4prod00!{`l4ghdr!#3V+9decid!~O$prod_!~m&!#3-2Z!#3-;>!s]$!#313!#3O,Z!sD-!u<k8s_groups!#<j8or!vPn7cellval!|Cn9cell_read!#>`qhadowK!upt1!{G=divK!zzA!#=3l7s_slot!#DOg!#CO%Rep9meta!t#$!twmm_avail!swofree!yEn!sw%!}Kqm_maplen!#7vlm_sizeclas!xco_fp7az_metaK!s|q!#J2&1C4!|?&9micromega9SatDivModCZ_mod_nonneg!s,&!|p<>pow_pos!sN&!#5G74True00!sj<:pow!sf&K!#Ks:!#9y<:comparison!t2>7!sL%e!~l=list01I!v85:ZM!s1';!s|%!wP$!#Mp3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!spG3!sIE1K!v=A1!#N=C2!t3E4!uHI5!spE7!#R#=N02!xy<8B!wG&!sH6!|N-CZ!sT$Checker_sou!yV?bool00K!sFA1!t@A=!t@0!sR6!|F&4find!~{B!wP7!~{;!y{E5Psatz06!sOK4!x+>3Pol!ya/!#W'53!t6K2!u|<3nat!sEC1!vBN1!zuI!|tF5".
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Lemma slot_ok_N st g b r idx n N :
  slot_ok st g b r idx n -> get_stride (get_meta_rec st g) = N + 4 -> 0 <= N -> slot_ok st g b r idx N.
Proof. ltac2:(KReplay.run1z (kr_t_ASlot_M5D ()) [] "##t-p%1p%2p%3p'2g0000g001BS10Q10g002PS11g003bS12Q!s%$g004@p,4CE__O1g005^!s4/76S13f7f6f5f4f3f2O6g008NS14!sc%8hS15g00:<S16f8f7O2!s_$;RS17f2g00;oS18g00<MS19Q19g00=2S1:O1O1S1;O1S1<O2S1=O3g00=WS1>g00>3S1?f3O2Q13f:f9f8!tT%Q13f;!s7+5O6f2Q14g00>Qg00?_Q16fRfQ!tT&@nS1@Q10fPO2O3!sO%APS1AQ11!sG$B2S1Bg00BFS1CQ!v;$BdS1DQ1Cg00C8S1Eg00CQS1FQ11O4g00CoS1GQ1CQ1EQ!s<,DHS1H!s<$2fQ!u@$DefSO1O6Q1@Q11!tP/F8g00GIfQ!tQ$HYO3Q1>Q1?g00IjS1I!sm&SO!uu$!w/&JGS1JQ!sC+TO3Q18Q!vp$Q1;!vk%KO1S1LO2Q1?!tQ$JgS1M!t&%fSO2Q1>fSg00KBS1NQ16fWfVO2O1O2O2g00LVS1OQ!s@%XfWO2O1!t1'!t#$PO1S1Q!sm$Q17!s%$!t\'WO3Q1L!sl$M2S1RQ15Q16fYfXO2S1SO1!sT$NQ!s1%8Q!xl$2!tF&MOg00NdfVO1O1!t,&L!sh&ZfY!tp%!u~%Q1J!s?&[fZ!to%!ue'Q1Og00P3S1TQ1T!sL&\f[!sL%<O2fW!t<$PPS1U!uN'!zC&VQ!z`$PmS1WQ!s%,!sD&X!s,%YO1S1ZO2S1[!ts&?fX!v+'fY!t2$!tE&^f]!u+%g00QRS1\!vE%O2S1]g00R2S1^!uG$AQ1^O1Q1BQ1]Q1^Q1D!}_%SB!yw'2g00S`S1_O4S1`g00T9!z:-2Q1_g00TZO6S1aQ1^O4Q1GQ10Q1`Q!s7&f1g00U8fa!zK+^f0!zK&!sq$!zu'!s9$!s3'`O3S1b!y\$VJS1c!xc'!x`'3O3S1d!vf$W!z>&O2!w?$!y01a!y0&Q!y'+cfbO2O1S1ef_O!v2$f!vZ$!vi&!sh%fQ1eO2!vr&dO2O2pB1000!s+%i202ghpB1120i212b'!s2$1!|m%VdS1gg00X7S1hg00YJS1if`!uR,^!|g%!tz4^!tz4`!tq$1f\!tm%<!zp&Z^S1jQ1?O1O3!wK$!x{$0O2S1k!|+-RQ1Lf1O2S1lf^!uD+!uN$Og00\1!sL'!t:$dfcO2S1mO1f`!tR&Lf!|2$!tc&!~L+!s%>P!wO$!s$7!v_223off!vT$2!zH'\!yN$!wX$n!zS,n!zS%!yg'n!yx3nO4g00\NS1o!ve%Q1b!vw3`!vw4bfa!vw$^!~d$!sh$nfb!z`+nQ1o!t\%faf^O4O2!zH$^?!yT%Q!#5+&g00_WQ1mO1S1p!vv$Q1pQ1UQ1VQ1QO2S1q!v_%!sV,`hQ16fefd!zC%r!s\&rQ!sQ5b9Q16fffe!sQ%s!sQ&sQ1V!sQ3cMS1tQ16fgff!sT%u!sT&u!t]'!x,/W!#4++!s$'S1vO2S1w!t$%c!t'/d_Q16fhfgO2S1xO1S1y!t'&y!y+4W!s}2!tw+!#6=$y!}h'Y!sC$3!sA-NQ1xO1!#6J&Q1?Q1t!s9$!#7O$!{_$f4Q16fifh!#6T$!uy+!x]1iO3S1z!x`2kfj!v7%{fg!~U%|f0!u=$f0!}B'|Q1{O!|v'O!zW%gQ1hQ1ifl!}v,jO3O2f1O2Q!}<+!{='31o!{;$!s7&g00gJfjfifhfgfffdfGfFfEfDfCfBfAf@f?f>g00hbS1}!u7,h!zn$fDO3S1~!wM%!uD$S20!s4'JQ!uX&!|g'S21g00iSS22!z<+2!vh+VO2S24!sc'Q!x,&?!z3$!sf'5!s/'6!sN'!s\$7g00j;S28g00jWS29!t,%f!ul$0!ul$42HapB0124S2:Q27Q28!si'q!~W-!sF$;Q!to&vO2S2<Q!td,v!td,w!td,=!s/'>!t#&!tO&v!tO,!tI'?!tI1w!tI3@Q1}!x|&ofn!x|$2A!vw&B!s\&2AO2Q!w,0!sV$qfp!#>,'!#4y0S2C!uH'ZO2S2D!uH-Z!uH,[!uH,E!s/'F!uH1Z!uH5G!uH1[!uH3Hf1g00k;S2Ig00kUg00l;!x%'O2Q24eS2JO1S2KQ2Ef5Q!s3%LQ2=f8!s3&MQ25!#HZ'l\S2Ng00m<S2OO1g00mhS2PQ!s3&nHS2Q!sP%nfS2R!#=M$2!tT$oDS2SQ12O1O4S2Tg00obS2U!s8$g010@S2Vg010dS2W!s;'1OS2Xg011nS2YQ2Yg012NS2Zg012nS2[Q!sQ&Q2XQ!sG$Q!sB$3RS2\!tU$14=S2]!u5$:O2S2^g014`S2_g015GS2`Q12Q!sG&!#5H%2S2ag015jS2b!s>$<O2S2cO3S2dO4g016MS2eO7g016mS2fQ2YO1Q!tZ9Q!tU'7OS2g!t:$!s+%^Q2cO3Q2aO3g0182g018Y!s@$!tB%VO2g019<!#5_$3O4Q2eO7O8g019Z!t8,!yh$hg01:<f0f2Q2Ig01:nS2ig01;NS2j!#4T$!s6%nf0f!xd$jO3dg01<Z!t:$?f!t0$S2ki254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zL$8i294__x2!s4$9!yH%!#7b$f0Q17f!#Fd$!#7c%TQ1T!s8&!ta$!zy28!s+$9f0fp!|o&vfu!}G%lfmO3i2:7__arith!tY$:i2;7__sat38!s7$;i2<!s7&6!s7$<i2=!s7&3!s7$=i2>!s7&2!s7$>!s='?!s=&4!s7$?i2@!s7&5!s7$@!sv'A!s=&7!s7$A!tF'B!s=&9!s7$Bf`Q1~Q21Q23Q26Q2:Q2;Q2<Q2>Q2?Q2@Q2BQ2CQ2DQ2FQ2GQ2HQ!}C$Q!}<$Q!}501=9S2mQ2Og01=YS2ng01>ES2o!sD%>n!s-%?W!s-%@!#L7&g01@VS2p!s=%A?S2qQ2qg01A^S2rO1O1S2sO2S2tO3Q!sM$Q2rO2S2u!z]$B=S2vO2Q2N!~F$O3Q!~P&Q2TQ!}x&Q2V!{g9!{~>Q2aQ2_Q!};&!{y%S2w!{S&Q!|i+!t$W!|U%LO2S2xg01BiS2yQ2a!t&4!sk@wQ!s[/O8O8Q2hQ2k!|-%!{z%!{q%!{i%!{a61Q17f0!{a+>!#G[%!s0$=f3!#8z0!{b1Q2lfpfmfKO!zH%:!yx%!z=%!zk%!zw/!zl%!za/!zV/!zK&:f!tm%!#I}-lff!#@c%!|z&lfk!#P,$f;f2Q!#?_-k!#?_$GO3S2z!#;M0!sI'l!#Gr%!#:n+{!{a<!#<]'rfq!~<%|!wz&}!#<]&|!#<]7tfs!#<];~!|ZE!{/&!{,,R!wq$O2!{4a!z2%?O2!yM$^!yM&S30!z,+30!yYC!wd-?f1!#5k0f0f>f=O2!x|kQ2zQ!wd>2}Q!vkG!s%+2mQ2OQ2nQ2o!s5$!#3N$q!s%$sO1S31O!w%$!sD-3!s7-tQ2uO3O3O3Q!#3t:Q!sO$!s+%!#?1$f!s634!x;&4O2O4O4f!xK'3O2O4!xMa`!s++g01CP!s4$xQ2^O3S3!#?'-XO1O2S3!u?$cO3!x{$!sC%!#Lk%2S34!#5;f34!#6=+3!t;%!#6:gdQ2yQ!tqi2x!sr:!w0JQ32Q2a!vh-!sq+O8!s$%!#78Fi2C4__x3!s4$Ci2D4__x4!s4$DQ!{%/1!#Xj00O!yO$!#@5,4!yb$Q17f4!#7z-7f3!sK%4!#8%%Lf5O!su44O2!s=%<O2f6!#8I3!#8U7!s+$C!s+$Df0fs!#5W%yfxO2O1ftf>f<fpfJfNO8!~vkO3i2E2OF!v?$Ei2F2O!#K8$!s8%2!#k6-f1f0ONi2G5so_az!sG$Gi2H5so_sc!s5$Hi2I9so_maplen!s9$Ii2J;so_freeable!s;$Ji2K8!s;&d!s8$Ki2L8so_avail!s8$Li2M8so_mslot!s8$Mi2N7so_!s7+Ni2O6so_q16!s6$Oi2P7so_hdr!u<%Pi2Q8so_nogrp!s8$Qi2R6so_fi!si%Ri2S4so_!t{%Si2T6so_s3!#Fh$Ti2U!t@$mo!tu%Ui2V!sG$!t@&Vi2W!sG$pa!sh%Wi2X5so_li!s5$Xi2Y6so_idx!s6$Yi2Z6so_b!sf&Zi2[5so_b!t~%[i2\7so_kin!t>%\i2]6so_reg!s6$]i2^6so_mem!s6$^!#VD6f=f<!#nX,!x/1Hn60!s#$1!s,&H112^12]12\12[12Z12Y12X12W12V12U12T12S12R!|F$P12O12N12M12L12K12J12I12H!xz$_2N!u?%_i2`3STR!s3$`i2a2SO!s2$ai2b<CEIL_RANGE__!zF$bi2c1N!sG$ci2d1!vj%di2e3!vX'ei2f1r!s1$fi2g1b!s1$gi2h1!v9%hi2i2s!xD%io").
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
