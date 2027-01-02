(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RMalloc_fp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$jcI47Corelib4Init9Datatypes4prod00!sF,7Numbers7BinNums1N!sD@Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit4Spec6Malloc6mstate00C!sx_!ss&7CeilWinAceil_window_holds!t+o;!t+-!w&25Logic2eq00C!wD;3fstC56Stdlib6ZArith6BinInt1Z3add!s`=sndK!w]?2!sD=8positive03C!u&78eq_ind_rC!xHk3wr8!ssl4aadd!uTG1!vy<6shiftr!skG!vf-!xE21C:!uH^7!uC%U:R!s/%_fp<WithCeiling08wr8_comm!wi86eq_sym!yR=mul!w7mconc!stl:get_strideC4!u5&9micromega;ZifyClasses7rew_iff!u\<4of_N!skB5mkrel!vc87iff!vd74Znat3N2Z7inj!tO7!sG+9is_nonneg!tr<2le!}^@!zc=>pow_po!t0F!#3J=p!#4F94True00!s_<:pow!tG'!w#59SatDivModCZ_div!sP&!txC3div!t\83and!#5}3!sA&not!#:\;:comparison!uB>7!sL%eK!sm;4list02I!u_5:ZM!yk,!s|$!{a$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!{@@3!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!w@8!sI22!sIE!zpE3Op2!y[?!v=$!sF=6option!tZ8!v?37!wj<8B!sJ&!sH6!{_-CZ!sT$Checker_sou!xG?bool00K!sFA1!t@A=!t@0C!{7<4f!yz5!#7+$5False!z^8!#<[-;!#=H%_rev!u%=prod01!#@,lwr32!#Bj~0=rregion_facts!u/l6r_base!#E|<modulo!t>l;round_up_pg!s{l5r_len!su`3Lib7!w2&=!wG%c!s4%!#Mi8or!#QI-!s@/ex00I45stdpp9bitvector;definitions2bv!|\/!#RL52!uBd3Mem5wr_at!sqd5Image5usegs!#B5<sub!u'h8bytes!u-c!y/&9!s,%Rep2b8C!w[@;bv_unsigned!tIg@F_m!y^%enframe3rdv!t#g:!s,%Tree3mem!syr8pans_!s~j!wE,<conc_!#4p$'!y[<Amul!#I=1!#8:4!#In/mod!sW1!#=<H3!#R/;ind!tm<?mul_add_distr_l!#Ic<mul_1!#Wba!#8_2Rep5rmrep!s|s;!#9P%s_wf!t&s9!u$$_ctx!t$s=!t$%globals!v2u!t+$area!t&t<!u0&roup!t'{shadow!#dDk7cellval!#dEa!sy/9cell_read!syl!#Zt$!up$K!upt1!#5gf=!#8c'free9wr_at_sub!#KED5!sIE4!#JWE5!#5vH5!zUsBr!ub%!#=s$exi!#hB=7div_mo!#7-<=mod_pos_bou!#hP-!#Z7=!#dp8!#\o$!xHa3Lib9LiaTuning9zify_doneK!#L|?!#Vw/!#QW>3Pol!#QU?!sG$3!xED!#YE%5!sOK7!ycF6!#P@;3nat!#n1=6length!#K;<to_nat!#=;79False_i!xg4!#HM+1!#@Jm_fp;grp_hdr_cov!#6Pk4ghd!#Ja4!#Ud40C3!#F4$4base6lookupI!s:'gma!s'%!#7?m4aptr!tD'9decidable;prod_eq_dec!#Gp&7n!#L$$1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!v$$;gmap_!vF%!v2l8s!#=E%!#Z\C!#VQl:s_reserv!#KVa!#>c7ef!t'+!#|%l!#Du$!#>bns!#JQ%!#X>l;ranges_free!#3,mRep5lr_lo!#3#larea!vjn7s!#FL$!tol5rkind!tpn6r_kindK!tor3!#sf<mod_divid!#^>=!sF%!#j]';setoid_ring<Ring_polynom!#Bc%!#b|+!sP/:!s|%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL4!sPL3C!sPD>mk_monpol_l!#Cj>3opp!sC=eqb!#DL<quotrem!wXE3Mon00!sNFPol!w~:!sN2eq!sLE:norm!wy%!#F?@neg!#F?$!sM+5omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#C<E!{v=6of!#BU6Peano2l!#b#d3Mem3mrd!soh2w!#oI+5Lists4List9nth_error!#DM73a!#t19!#Mb17!vC34Znat5Nat2Z6inj_!$$~4!sH-!$&q,!t85!$+G1a!{o5!sp-8inj_succI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#HY>3app!wVh<!#f6&_!sxc!#S27;!t,,!#J688!#rQ$fl!w9B6!w9$2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u_g;!s,%Kit_A:b8_of_byte!#sT~0:rrdv_ag!#A<i=!s,%Facts_A9mf_activ!t&v;fact!t+g!#>h/stri!#JLl;m_sizeclas!#F7l<get_meta_re!$:gl4opt!$AYl5m_memI!xcf!#T++7slot_ok!$Gxh!s~,>free_!t'$addr!zhu8mf_gmeta!t%u:!{k$!t'$!#K6lmeta!w'pRep9!zo$slot!yzl7m_avail!swofree!#hUmm_last_idx!szofreeabl!#5Ll8m_maplen!#N0k!#]k$!$D<<7testbit!#9iusstart_of!#5qlUNIT!x/msize_!#8ad!#4v4lowbit_!vyo!#BX+ast;!t/&pow2!xH<4land!xEu=mf!{^$_clea!#IH82or!#_[m2IB!u<g<!s,%Blocks5block!#Ks62In!t<t8blk!#6pd!t$<!#;rj!u&6iz!#fH'!#d|%;from_!s2%!#L0;2i!$\3>N!#w_i!zU07mf_hdr0C;!t$^!#HqB9FASTFACTSAr!#D&-_st2!{Vl;m_set!#<@$K!#4Fo!#C>'!#8]<Dmul_le_mono!$1<&!$/{<Bdiv_lt_upper!#Y0%!u}k7s!|A$s!yAuAmf!t%%_complete!#8Mp7az!y0$!#\Z<add!w'+r".
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g ref_reserved).

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x30000 <= b) /\ (b + n <= 0x30000 \/ 0x63000 <= b).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.


Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.



Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply Z.mul_nonneg_nonneg; lia. Qed.

Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "##fpp%1p%2p'2g0000g000PS1!s-$nS11O2S12Q12Q11Q11g001LS13g002^p,4CE__O1g004<!s4/5TS14Q!sk$5nS15Q10Q11f5O3Q!s3+4O3O3Q14!s|%6KS16g006hS17!sU,g007ES18g007cS19O1O2Q!sG+6O3S1:!sL$8HS1;Q!tg$8fS1<g00:3S1=f7Q!sd$;AS1>Q!sg$1S1?O2S1@g00;fS1Af5!sJ%<FS1BQ!s%&!sS'!s$%S1CO2S1DQ1<f6f4Q1<Q!t&&!sS$!s}&EO2S1FQ!sx&Q!ss,!sI'O1S1GO1S1HO1S1IO2S1J!sr0!uW$S1K!sj,!sU$LO2S1MQ1<f7f5f3O3S1NO3S1OO3S1PO3S1QO3Q1!vm%3f0!sz&8Q!u`%RQ1Af6Q!u:%S!sC,!t~$T!sC&!t\$U!sC,!t\,V!sH&!tT$WQ1<f8f6!t['!x5$!s$%S1XO3i201mpB0120Q!wX$!sx$FQ!u_$!vZ%!u+$Y!u#-!sI$RQ1Sf0O3Q1XO3!sg4KQ!uv%!sg$!ur$Z!sg7!s/$TQ1Uf0!yu%!sr5f7f5!sp&!vh%[O3S1\!sr>!s/$VQ1W!s{%!s}0g00<kS1]!s_'@Q!y;$!uh+!u0'\!vC&2Q1Zg00=ES1^f6f7f4f5f3g00>k!{;$!|+'7O3S1_!s6,!{Q$`f1O4Q1]!}B$6Q16p,1B!x$$g00?GS1ap,6stridep,1kO2S1bO2S1cO2!|w%p,2P0Q1cO3S1deS1eQ1d!sv%g00?dp,3st2p,!s\%f!s\,1BQ1fO3S1geS1hQ1g!s[+A2S1ip,2mr!}Q%!sV%!tS&Q!sA,3S1jeS1kQ1jg00BF!sP$!uf-:O3S1l!s6,9O3S1m!#3#,BmS1nQ1lO1S1oQ1nQ1mO1S1pO3S1qg00CKS1r!sc%!t&%O1!sL$4Q11O1!s?$0g00D0!s9%Q1nf!s>$nf0O1!t6&0f1f0O3g00DM!s1$2O3i211y!xZ$1i221x!s1$2S1sQ1lQ1o!wT'oO2S1tQ1mQ1p!s:'pO2S1uO<f4O4S1vQ!tv$Dn!u[,;O3S1wO1S1xg00EQS1yg00EmS1z!u2$w!}6%{Q1xQ1{g00FKQ1E!}Q$>!s%-!#4V/|O2S1}g00G3S1~Q1z!~E%20Q1y!s4$|O2Q!s?$g00GO!sv$|O2S21O2pB1000S2!s/+3!s['!si$4g00GlS25g00HH!s`%f1!{p$000i232Ha!v=$3S26Q24Q25!sf&!t',pB1!sF$7g00Hl!{+$bQ1aQ1Ip,3offO2O2S28!#4=$29!sf'8O2!tY'I!s1'g00I]Q!sR&!t--!u0$:p,2K0g00J:S2;!sW%!{z&2<Q1~p,1k!#7J&H!vZ$2S2=O2S2>Q2;Q2<Q2=g00JUS2?!yH'!#9m&AO3S2@!s6,BO3S2AO3O1f0!s`%f7Q1]g00Jng00KT!va'O2Q20eO1S2BQ2!#<@+L5S2Cg00LUS2Dg00MAS2Eg00MmS2F!sI%NVS2G!s1%O?g00O^S2H!u'%Ig00P=S2J!sE%Pf!s-%QG!#7f&2KQ!sb$Q2HO2S2LO3!{I$QeS2MO2g00RQS2NQ2D!}]$2Og00S1S2P!s8$g00SQ!sx%SoQ11f2O2f1g00TM!|g$O4S2Qg00TkS2R!s8$g00UIS2Sg00UmS2T!s;'VXS2Ug00W7S2VQ2Vg00WWS2Wg00X7S2XQ!sQ&Q2UQ!sG$Q!sB%[S2Y!tO%YFS2Z!s1&iS2[!v_$9O2S2\g00ZLS2!}-%!#:X'2^!u`$ZoS2_Q!sV&B!sC+`O4g00[VS2aO7S2bg00\6S2cQ2V!u#$\XS2d!td7Q!t{9Q!tv$Q2\Q2_Q2`O4Q!t#%eO6O8g00]<!s\,WO2S2fg00]^f0f2!yD%^PS2gg00_0S2h!#6K$!s6%Pf0f!yS$hO3dg00`<!uA$zf1O3O4S2ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}c$7i284__x2!s4$8!zT%!{Y'6f0!vn,f!y6$j!sB%f1f2O3S2kg00`[S2l!}6/!~D$7!s+$8f0!|8,GO3!s3,FO3f@O3S2mi297__arith!to$9i2:7__sat34!s7$:i2;2H0!tp$;i2<1H!s1$<!#7K$n20010!s#$12!s/&i2=1a!sb$=i2>!ss&2!s7$>i2?!s7&3!s7$?!t2'@5cstr0!s5$@i2A4cstr!s4$Ai2B3Hf!sA%Bi2C:heq_!#<Y%B212Ci2D5heq_B!s5$Di2E6heq_P!sY%EO7O6Q1YQ1^f6Q1Kf4Q1MQ1NQ!#<q%!#<B$!#;d%a8!#;d&mQ1l!#;J&Q1pQ1oO3Q!#;,?s!#9y&u!#:>&tO<Q1vQ1q!#9<$!s+'}Q23Q26Q27Q29Q!#6-%Q!#5T,!#;n'!#:N+AO3O!s81BO3O1O3!#5N&Q!#5/,Q2CQ2DQ2EQ2F!s5$J!s+$KQ2IO3Q2LO3Q2MO2Q!#4%'Q!#3y%Q2QQ!#3R%Q2S!}7V`!}7$\!}7&Q!~0&Q2eO8Q2fQ2i!|5%!|%%!{x%!{p%!{h5!#>O$Q2k!{>9!v$-G!v:4FO3O1f<O!y{%9!y{%!{%%!z|C!zw%!zl%!za/!zX%!zP%!zI%O!u=%C!z4%!z&%S2n!yW'`!t]+g00acS2o!yR'_Q16!}B,7O3S2p!~I,O4S2qO3O3e!sp5Q1K!s@&!zz3!y~Y!#<O'2@Q16Q2A!tU-!#<B,!yr1O!yDOb!xr,!#7w\Z!yr'^O3!yq&O6!yhP!#69+Q16f2!u]/Q!#6><Q2m!yW~B!yU5!wW,1:!y8+Q!x}%O1e!sE9!y&%O1e!#5?$Q!#5?%Ff4Q1JQ1OQ!zR7Q!zM22p!#A]$4S2r!z;<F!z;~!z;$E!z6~!z6_!#@k$!tl%!z>iE!z9~!z9or!z9AF!z90!#Z?+!#T:$P!#T`$!zM$@f4!s:%!zML?!zM%s!zM<@!zM~!zM$?!zM~!zMe?!zMn?!zM~!zMos!zMA@!zM0!#\A%f6f4g00bCS2t!#`S&O3Q!s3%Q1[!y\$i2F2H!#Hd$Fi2G2Hf!s2$Gi2H<CEIL_RANGE__!tl$Hi2I2st!sH$Ii2J1w!s1$Ji2K1v!s1$Ki2L1q!s1$Li2M1p!s1$Mo").
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].
  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    -
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.
  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }
  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.
  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    -
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.


Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.

Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at usegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read usegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells usegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= alloc_ceiling
  /\ (G + 40 <= 0x10000 \/ 0x30000 <= G) /\ (G + 40 <= 0x30000 \/ 0x63000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.

Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x30000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x30000 \/ 0x63000 <= r_base r).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at usegs m1 (P0 - 4) stride
    /\ bytes_at usegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x30000 <= r_base r).
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#,B\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g002^p,4CE__O1g004<!s4/cQp,2stp,2m1g005nS10g000PS11g000nS12p,1bO3S13p,1rp,2MRp,2HrO6g00J:S14g00EQS15g007ES16g00<FS17Q!s%Cg007cS18O1O1S19O1S1:O1S1;!s7%<!s,%=O1!s$%S1>O1S1?g00e<S1@p,1rO1O2S1AQ!tT$5TS1BQ12g00fLS1CQ!sJ'Q1?O2S1Dg00EmS1EO3S1FQ14Q!u'$6KS1G!sR+g00flS1Hg00hAS1I!t4&1S1JO2S1Kg00iPS1L!ve+O2S1M!tO%G3S1NQ1EQ!sR%Og00jgS1PQ15Q1KQ16!uw1>!uP'O1S1QO2!sM$6Q!vXF!s%/g00;AS1RQ!vg'SO1S1TO1S1U!t/,!s$5S1V!uk+O2O2S1WpB1000S1XQ1OQ!u,,V!tiQR!s%$!tJ@O1S1Y!tL0!tI'ZO2S1[O2S1\O2S1]O2!wn$AQ1]g00kAS1^g00k[S1_g00l>S1`Q!yL%aO1S1bQ1bQ1^Q!s/34g00l\S1cg00mgS1d!{Y'o4S1ep,2P0!uV$!zC$fO2S1gp,6strideO4S1h!si%oQS1iQ!sd&Q1gg00L5S1jQ1bg010_S1kQ1EO1Q!s9$Q1kg0120S1lQ1af!w&$m!sC-Q!s>%!yX$n!s>50O2S1o!zP$RQS1pQ1bO1S1qO3S1rO3S1sO3O3O4!v?$!{^%12ZS1tg0143S1ug015FS1vp,1o!~F$g00acS1wQ11Q12Q13Q1GQ1Gg006hS1x!s=%!~N'y!sC$6Q1;O1S1zg00?GS1{!v5+p,3idxO2S1|!yU%}g00QGS1~Q!zK,20O2S21O4S22O5S23Q1mO3!u$+Q1tQ1uQ!tq-Q!tl3}Q1~!ym$!sw&4O2S25O4S26O5S27Q1n!swP2!{/%8!}o$28O4S29O5S2:Q1o!so-p,1BQ!~u-Q1yO2O3S2;!zN'4!{z$G!yR$!yB,2Q1KO2S2<!sG$MQ1WO2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2O2O2i202x1pB0120O2i212x2!s4$1O2i222x3!s4$2S2CO2S2Df0!{y%!t3$FQ1\Q!s:%!s1$!tG&[!s:&!s1$14Q1XQ1Z!s:&XQ1Zg016!#8i&!#8T%1b!#82%HrO5Q2;g0189!x_2g00<kS2E!vp$G!uw$1BQ1zO2Q1|O2S2FO2!va'2P0Q2FO3S2GeS2HQ2GQ!s_$g00?d!tB+O2S2I!s[,1BQ2IO3S2JeS2KQ2J!sZ+A2S2Lp,2mrO1!sV,!tl&Q!sA,3S2MeS2NQ2Mg018dS2O!#8Y12!#52$E!#41,!s7'?!s1,DO2S2Q!#4H$!#4N%2RQ2OQ1yQ1zp,2B0O3S2S!sV'zO2S2T!s4'C!sM%O2S2UO2S2V!si'WQ2O!u,,!sH%X!s\%!y^/!sp-!sT3YO2S2Z!tg1[!wW$pg00LUS2\O1g00S1S2]Q!s3'oS2^Q12f!{_$_g00TkS2`Q12!sE$UIS2ag00UmS2b!s;'VXS2cg00W7S2dQ2dg00WWS2eg00X7S2fQ!sQ&Q2cQ!sG$Q!sB%[S2g!wz%ZLS2h!ti$!u0$ig019US2jg00YiS2k!sA$8O2S2lO4g00[VS2mO7g00\6S2nQ2dO1Q!t79Q!t2$Q!t,&EO2S2oQ2jQ2lO4Q2mO7S2pO8g00]<!se,eO2S2qg00]^f0f2Q2Eg00^PS2rg00_0S2sO2S2tQ1BQ!s9%Pf0f2O2Q2sO3dg00`<!t=%f1O3O4S2ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__!~K&6!sr$5Q1zf0!z6'!wf%v!xL+126f0!};/S16O2i277__arith!s~$7i287__sat17!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;:heq_!t$&B212;i2<5heq_B!s5$<i2=6heq_P0!s6$=Q!}|&!}N%NQ2MQ2PQ2RQ2SQ2WQ2XQ!zG'!z5$Q!z=&Q2_Q!z%&Q2a!x;9pQ!x]+pO8Q2qQ2u!vr%!vf%!v]%!vU1Ef0O2S2wQ!vN53idxp,3IDXO2!v@%!v5%!v&%!uw%!ui%!u`%!uV%O4!}''|O2g01:<S2x!t<$!#;?+Q1G!t,%!#9?+O2!t`'G!s%$!~W'y!xE%JO2i2>1z!u3$>p,4SPAN!sO$|!t#1!#:7+!se${g01:X!#7#1!sL+3O6!tA&2yQ2{!t7&Q!t~%2z!t`,2!#=a$|f0!tx%JO!#9S$>!yn-g01;A!#4,+1!t&/!sc$!#4I,!sj',2MRg01;b!#9<'4RN!#9C'2m1O4S2|Q14g01=8!#9a-O2S2}!s?%>T!s]53S2~!sD%?n!sD,m1O2S30!s?%AL!s]731!sD%Bh!s=-2S32g01DE!s:13O2S34O2S35O2S36O2S37!#;f$2}Q37Q14Q2~Q36!s:&!s1$14Q30Q35!s:%!s1%14Q31Q34!s:&!s1$14Q32Q33!s:&2Q33f0Q!#MZ'H!s'$k!#CB%c!#E$+!#:D'JO4S38!x2$2!tX$vQ1Nf!s?$!wF$Bg01Ebg01G5g01HH!#@z%3O2f2!zx$I\f1O1!#@`%!#F2,!#@a+f3O2!#EJ'f2O1Q1q!#D~'!|k$!t8$Nf2!z1$=O1S39!#@>$!#9q-i2?1v!}-$?i2@1o!s1$@S3:O!u/$38Q3:!u}&8Q3:g01JoS3;!x}&!uq7Q!#HK,f1!#3yK!s%/jQ2\g00MAS3<g00MmS3=!#:/$NVS3>!s1%O?S3?Q!s%-g00O^S3@O1O1S3AO1S3BO1S3CO1S3DO2S3EQ!sn'P=S3F!s1&fS3G!tE$~!}v'3HQ!t4$Q3CO2S3IO3!s_%!s<'?Q!t4$2S3J!s9'@O2S3KO3S3LO3O3g00QeS3MO!#6K'O3Q!#=d,QS3N!s^$!s+$!#=p$!{4$Of2g00TMS3PQ12O1O4S3Qf1!sO0!{X$Rf3Q!sJ-SO4S3T!#7MC!#<y?oQ2jg01LKS3U!s7$!#=v$R!v5+V!s9'9O2S3WO3S3X!#=D&3Y!#8P+!tKW!t#%7!t:+Zg00ZoS3[g00YFS3\!sL$l!tc-!#Jt'3]O2S3^O3S3_!t]&!tZa!#?z$?O2S3`!#?z03a!t$aiQ2jQ3V!su+b!suao!su$^!uk4!s[@l!xU&nS3c!zB$\!s+-ZQ2iO3S3dQ3XO3S3e!v+'fO2S3fO3S3g!t=&O8!s$'!#>,@i2A4__!#M%%Ai2B4__!#M%%Bi2C4__x4!s4$Ci2D4__x!s^%DQ!~u3!#=q${f2f3O2S3hO2S3i!#Jg$f2Q1Gf1f5O2O3!sP$?!#5V$5Q1z!|?%j!#5m%8O2S3kQ15f5Q1e!#>2$f6!#Lr%{f7f8O2O2S3l!uj$!#6+0!s+8126!s+$A!s+$B!s+$C!s+$Df0Q1y!#@\&!#>F'1B!#7l+SfTfb!#DE$!#KY$:!#@}L!uG$!#6w'gO2e!#6lW!#6o%Q3<!#5<&IQ3LO3Q!#4m0S3m!#D?'!#4k-3Of!#4G&6O2S3nO4f1Q!#4?$o!#4?`lQ3[!zW'W!~X'SO2S3pO3!|R+q!|R`!~@%3W!su+r!~@gZ!su+s!tla!}R/p!}R$!s4'U!s+$ZQ3VO3S3tQ3ZO3S3uO3!~r0S3v!~uI!s|&!~p42l!~p&wQ3tO3S3xQ!~e%y!t@$!t;$!wh'!#7&$z!~~2!~|A!~t%!~l%!~d%!~\%i2E4__x!sF%!#WV$!s%2!~V$0Q1Gf3!~V%S3{!~Y&4O2S3|!~\&3O2S3}!#IV'f8!~J&GQ1{f4!~{%~!sY$40O2f7O2S41!sU'!#3#&4!#J2$42Q1{f5!{P$43O2S44!#5q$45f5!s{$!#3G$S46!#3@?!#3:=!s+$Ef0Q1yQ1J!~?+!#3L5!#3A+fQ!#3>SG!#C--O!#^7$eO:Q1hf1!um&2y!#[[$47!uZ&8Q1E!#CW[!#3f,!#Ai$BO2S49!s:1AO2S4:Q3KO3S4;!#42'!sf2E!#4N6O3S4<!#4P8!s+%Rf4!#Ah+f2!s2-1!#4n%!x?$=O4S4>!#B$dQ3t!}:'4?!#4Qe!#5U%:O2S4@!t$+A!t$C!#4/hwQ!#3`'!#6$'4B!t$D!#Ul'g01MQS4C!vj\y!#@r'!t|@yg01N5S4D!tv,!#@7L!#49:Q!{53!#?o&1f2O2S4EO2S4F!#4%%5O2S4GQ!#3w-3!#3B%HQ40O!#;l$4I!#?t%4O2S4J!#Ns'!#3w+5!s[&KQ1{f6!#4D$LO2S4M!}C&NO2Q1NQ4N!#@?$!#@5b!#O#+!#3p1Q1yfTfc!#3o%R!#@4Sp,4HDR0!#QP%!#R&7Q48O2S4O!#pR,E!#R/%S4PO4S4Q!v@-E!uo%1EQ!#R/$S4R!#Qc$4QQ4R!#Qc$!s1%!#Q^5!#5J+Q!#s@-!#oY'4SO2S4TQ4Sf5!#^mf!zl@cQ!#@t%fO3S4U!{O$!s:'!#HE$!t]%VO3S4!{6'!#_BHef0!y>$!s0%4S!y9&!#_E%2P0O1!x1M!#8BN!v&2!#Qn-!wr$Xf1!#6x+!#6dB!#4k-!#4TD4WQ4V!#?y-4UQ3Z!#DX'!~]I!~B-zf!#mp&GQ1ef1!ve$!s'%!s8'1f!#ZQ$!}6-!|v+!#fv/2P0!#f{%3!w>MO:!#\M-!zT$O4g01N\!#_u+!s?'f0!wlI!wf3!wQ%!zoI!#72$4V!zHB!}_&4SO2f0!udM!u6Gg01P?S4Y!#pb14Zg00JUS4[!#y?&zQ1EO3S4\O1S4]!#st21GQ1{Q1zg00I]S4^!su3_O2Q2YO2O3!xE%S4`g01P`S4a!sQ/!#n>$JnS4bg01QGO2S4c!#4J%!so%deS4e!#`U$2ZQ1NQ2Y!s@$O2S4fg01QmS4gg01RIS4h!tT3ieQ4iQ4Y!#h`'4jQ!uB'Q!#}x%{Q1zQ4^!sI,kO2Q2U!u1/lQ4a!sF%Q!tZ+V!tZ$U!tZ+mQ4gQ4h!sm,neQ4n!tJ$!#vy-Q!w#,?!w#&oO1!s9'!sP+!tf%?!tf$!#w`/4pO2Q1D!tl,!ti$!sI,Q!v],?O2!t{'Q!s:$D!s:$O2!tx'!t#1qeQ4qQ12!s%F!#b<$1S^S4r!#`f3!s%>DO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O2S4}!t204{O2S4~!s:'!#bb$1TJS50!tk$!#]k$g01TkS51!sJ$!#b{$!#ms&Q18!s9'EO2S52O4S53O3S54!t1'zO2S55!#c;14xO2S56!s:1uO2S57!t[/Q!sm,sO2S58!sm,EQ3JO3!s$/!#Ha'g01ULS59!s1%V5S5:!tp$!tX$;!#IE$5<!t60!#e:+?Q4|O1O2S5=!t;,!sJ'4}O3S5>!tq1!vI/Q!vD&HQ18Q52O4O3S5?Q4~!uv3wO2S5@!tR94vO2S5A!tM25?!sE'tO2S5B!tl5!v=2I!v=1!vA%M!|p$5C!#Lt84yO2S5D!s:&!tn,I!s/&49Q4:O!xN$E!sv+!sq3!sf,AQ5EO3S5F!sP&S5G!sS&!tO+!{[+!vt23H!vS0!ux'!y_/!um+6!s:67!sb68!sN53!tn$H!y&$!yb8Q!y?+5=!u{'}!t$14!tx/55!s/'6!u|,!sU2!x&-58Q49!wn<!vK'G!s/3!w26@Q5F!wY35C!#QG-!t12!#QR=!#A\,<O2f<!#QS,!#Qk1!sP-9O2S5If6!s5&:O2S5JO4!#_f$!s~48O2S5Kf5!su-3!sM'!s8%f7!sQ&;O2O4O4!#B~D!s=9g00\XS5L!#RHW3[Q2o!#C8&6!#iII!#m&'9!#3O$M!#ao,!#^f$`!sK';O2O3!#n,+3]!sX%N!#DU/!#R5A!s=9!ugW2i!ug2S5O!#FqIW!uZ32i!v#-R!#LB,5PO1S5Q!uo$!#dh,!u_]!tqKZ!tq=7Q5P!w@%R!wU+5PO2S5S!toN!#YOa!#h/-5MQ3W!tI+!v8Z!#GdB4D!#ep,5T!#Xl,V^S5U!szU!u2,^O3S5VQ2j!#qg&VO2S5W!#Y,G!sX&YO2S5XQ2jQ5M!#Y3,!y<[!uU+Q!uPW!uB0QO2S5Y!uBH5W!u7U!sv@N!}X0!#_3``!tj0!tfaS!tfnp!srP!#o:nW!#o:%!#nv2!~6ao!#c0/!zF`!#o~/xQ4VO3S5Z!#Vg'!zTK!|e%Z!zT-!s$=!#c+X!#p7$i2F4__x7!s4$Fi2G4__x8!s4$Gi2H4__x9!s4$Hi2I5__x10!s5$Ii2J!s5$!$@%$Ji2K!s5$!#}L$KQ1!#MpE4og00`[S5[!#OC%!#qY$8!#Ow'f<O2f9!#Od-\Q!sS'S5\!sV&5!#R7'f<O2S5]f7!sY-!sM+4Q1GQ5]!sv0!#Vw$3~O2!sK-f;!sg%!#Ph$f9O2!$X+&Gf=f:O2!$X2+Yf=!#Zj+!sV&:!sV/>f;O!#4>$!s7$Vf>!sV/!tA$!#Rw%5^!#g7%?O2Q5^Q!s6&!uJ$!#gA+?!#t:-=f>O2!tP%f@!sL&Ef@O2S5_!tQ+!#gH+>!$$B'?f@!#Rx$SO2S5`!#]9%!ts'YQ5`!#gHG!s+Y!#tyC!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q4pQ4kQ4_Q1D!#U3+2YQ2UQ1J!$%}8f3f6f9fcfdfefffnfrp,4SMODp,3B16!#i%%a!#i%$J!#\x$!vg02F!vR&a!vR5aO2O2ei2L2H!#]U$Li2M2H6!s2$Mi2N2H5!s2$Ni2O2H!}Z%Oi2P2H!}l%Pi2Q2H!$EU$Qi2R2H!#eI$Ri2S2H!#^W$Si2T1H!s1$T!s+$!#waC!u4'!#aD$!u%04T!u%$O7Q1^Q2]!$[x$5bQ5bQ14!$>s$WBS5cg01WaS5dQ1bf0O2g01XAQ4SO1S5eO3S5f!#km-4Tf0O4O2S5gi2U2bs!~o$US5hO2Q1^Q5bQ5h!#k;$5bQ5g!t9%Q5cQ!t/%1O2S5iQ5eO3!s}21O4S5j!$W:%!sX-3O2!sU74O4!uK%Q5fQ!s^$i2V3Ybs!yX$Vi2W3L!s3&Wf5!sx/Q1qO2S5k!s|6Q1qO4Q2x!sR$k!s+$cp-0f0g00GlS5lQ5[i2X1nn0112X00020010000S5mi2Y1e!v,$YQ4gQ5ef1O6Q5[g01Xa!uN$O2S5n!xL'012V!s+$W!u;$b!uD&!tw0jQ1bf2f0O3S5o!u~8!sJ&3f1O3S5pO4Q!|v&V!uq&0!sx6!#pZ%5q!sy?2!sK&r!v0,!si-3!sD&sO2!vE-Q5[Q5m!v;112XS5t!v66Q!v&V6Q5oO3S5u!u0?7Q5pO3S5v!v+I5Q5!uA$w!sz?6Q5rO3S5x!v+87Q5sO3!v%5t!v%4!u~j:Q5uO3!u#?;Q5v!#L-$!uxE9Q5w!stA:Q5xO3O4g01Y@S5yQ1bQ2Cf;Q!s1%1!$j}/Q1h!#x'2gQ!#wr1!s4+lQ1af=O2S5zO1Q!$i=3Q23Q5zO3Q!$dL&!v=$0!s-&1f7!tP-!tGV<O2S5{!s>58O2S5|O1Q1r!#ZN%!ta2{!$gE,Q27Q5|O3Q2A!tr%!tt'f3Q12!#zI&!#f0$!$Zy%!#w''S5}g01YZS5~!$Nt&Q1eQ47f1O2O3S60Q1^g0000S61!$i2$O2S62Q62!s?$1[4S63Q63!#7z'\DS64Q63O1g01\fS65Q62Q63g01]:S66g01]NS67g01^\Q11g01_:S68!#f'$_SS69O4S6:g01_lQ11Q68g01`MS6;Q12Q69g01`kO6S6<Q63O4S6=g01aIS6>Q67Q6:Q!s?+?f1g01abS6@!$U@$1O6g01c4S6AQ63f0O2S6BO3S6C!vk'1Q10!u]%f1O3Q13O3S6D!vb'x!sA,S6E!vG&4O2S6FO2Q1NQ6FQ1GQ6E!w5$TO1S6GO2S6H!w^'i2Z2gh!wd$ZO2i2[1b!s3$[Q5[f0!vs%Q!vn+!te%!tM+!t@+6O2S6I!t@&IQ!t,,!t#'!sl01BQ!wW&Q!wR'Q6=Q6?f2Q!v7-Q6B!yj,!u}-2!u}&!uz3!y4$J!t`&7O2S6K!t`&K!uz$JQ6G!tf'!th'!u\&!teB4!teG4!te:4O3S6L!te&9O2S6M!te&M!te$L!te0!tWA5!tW1!yJ$!{}$!t^65!t^:5O3S6N!t^&:O2S6O!t^&O!t^$N!t^-!v=%!t^=7!t^63!t^:8!t^:8O3S6P!t^&=O2S6Q!t^&Q!t^$P!t^/!s}59!s}:9O3S6R!s}&>O2S6S!s}&S!s}$R!s}+!u[+!s}/;!s}:<O3S6T!s}&AO2S6U!s}&U!s}$T!s}+p,2MRQ2|Q14!$^q%!t6$!$^|'1BQ2]Q61!#P'$O2O1g01cV!vm&g01djS6VO3S6W!sU$1g01fGS6X!wV'X!wV%11Q6XQ66!s/$8Q6;Q6XO4S6YQ6>!s:3Zf1g01gYS6[!w}1X!#4%$\!ug&!#yY$@f1!#vP$!#7}&1C!s;&!$rg%E!v>,EQ1I!sU-!#J_$!sR&H!sB'1S6]O2Q!%+M/Q!$mb%1hlQ6V!sZ'6]O3Q2sO3!xh'!#Me$i2\1rpB112\i2]3rid!s3$]S6^!vB%Q6X!s+'!vC7YQ6Zf3Q!ut52!zs%!sZ<2!sZ61O2S6_O3!#~3&1f5f3O3O1!#MY,@f5!ux+5!ux%`O2g01jAS6af3O!$/h,@f3!sR+3O!vj%6a!s]$!#QT7i2^2r!$3{$^i2_4rid!s4%_i2`2r1!s2$`i2a4rid!s4%aS6bQ14Q62g01kUS6c!uj'c!~;,cQ66!#:W,cO4Q!#:h/cO4!y]$le!v01cf0!vd%^!vV$XQ!#4y+!vp5!|x,3O!wW2\O3S6d!yo-x!sP,S6eO2S6f!y{,6e!zK&!vV$0!w&%g!zt2!sK+!zp&!wx$g01n6S6hg01oGS6if0O1g020WS6jO3S6kO1Q15Q6af0!$';%@!s0$6e!zS'!zY'012\!za,b2a!zb%bi2c1a!s1$cS6l!#68&C!v@0!u`%6k!s+$!uN2zO2Q!uB%!u?/z!u?&!tN9!t=$Z!s+$[S6mO2S6nO2S6oO2S6pQ5[f1Q6WQ6p!t?$^Q6o!#;J%!s1$14Q6bQ6n!s:&!s1$14Q6lQ6m!s:&lQ6mf0fRfNfJ!x\US!x\6!uw,!x_2SO3S6q!#3Y-6q!v48q!v4=!toST!toOTO3S6r!to0r!to8r!to;!vs&!tlKV!tlOVO3S6s!tl0s!tl8s!tl5!t^JW!t^3_!#>:'6hQ6i!#7s$j!#8v/x!sb,S6t!tm0t!tm&]!tm0t!tm3!#?}/!tm?YO!#8;6!#@0-!tt%4!tt=ZO3S6u!tt0u!t^&HQ1If4!#7P%!t},u!t}4!t9/5!t9=[O3S6v!t90v!v/&`!t00v!t01!v,,!t0$7!t0=^O3S6w!t00w!uC/8!uC4w!t92!sz5_O3S6x!sz0x!sz/9!sz4x!sz/!u3&!sz1a!s@$!sw+!s>+bO3S6y!t+/<!t+4y!t+0!sj5cO3S6z!sj/=!sj4z!sj,!tn,!sj-eO3!sg/?!sg3!sO+f!sO+EO3g021!$?k/!$Bd&!%5J%O!$RY'yO2Q2!%D_%!sE$!sv'iO3S6{!sR/6{!%4|0!sR,k!tJ&!#>z0!$E~I5O!$ET;5\!$ELB!|l+12Q2Y!ur$S6|g022LQ1z!$^T,S6}!td%S6~Q6}Q6|!s5&70!x&%6~Q70!#5z%~Q70f1!#i8%O1Q1^!#Ga$!t7%!vv-{f0!uo%3S7!#qe$>S7!z{$!sX$7!z2'2Q71g008HS7!#W>${f1!s_$S74!s~+!su$!%Bl&!$D>%1{f2!%C#'75O2O3i2d!#k?&B012dQ1pQ61g022lS76!vr%!s-&O2S77!wA%!s-$1jQ!$po$j!u=$!%-D$p!sQ%!$5,%12O1g023Vg024ES78f0f1g0254S79!u?$!$>Y$25^S7!$>Y$8O2S7;g026H!s6$!uM$<O3Q!sF&!$xX'7=O3S7>!si%Q7<!s/';Q7=O3O3S7?Q4gQ!%7\+27!w<%E!#Za&Q!#t>%eg027cS7@g028@S7Ag028]S7Bf1O:!#L[%61!tw%9>O!s,$f!v1&!uV$:N!tH$Ag02;4S7C!t5:Q7@Q7AQ7BQ78f0Q7>O<Q!sSL?O<O4i2e3lm!%99$e!%9s$O7i2f7fv_lis!%9C$fi2g8hyp!s8,g!y%+Q74!y&5!$gj%O2O2S7DO3e!%'-+0O6!sb'|Q7DO3Q75Q12Q4ZQ4`Q!$Ld0O2Q4dQ4f!{q%g02;aS7E!sH21N!$NB%2S7!%Ss$!s7$2Y!~w%!}+%!~Y+g02<HS7G!t53!#xz%Q4_!}[$!sS,nS7H!sS;2!$P++!#zG+_!s@%!ss$Y!#42+z!#5V&!$Mn+!sA'{O3S7I!wn'zQ4^Q7I!#4_%Q1C!s3,!$L:-!s;&Q4!#J>-!#5J,|O3S7J!{T&!#[E%7K!#5]/Q7EQ!sI&Q!vY/!sm/}O3S7L!sm&M!vq%7M!vq0Q7GQ!sI&!vf-^!sj,~O3S7N!wt&!v{+Q7HQ!s<'!s]+!tI-p+01@O3S7O!tp&O!uu,^Q!s<'!sZ5A!#9_'2Q4jQ!$QK,!ye&m!ut,!s='!yO0U!yO&U!u\4!sl+!u\+k!uG2!sH42UQ1y!u/,k!s:'2f5Q2EQ4bg00KTS7P!x-$!xa%4deS7QO1Q14Q2wQ1N!#7l&2f=Q!s?'3kQ1N!$sh%O2fE!s?+5_Q1Nf@!ss'2NQ2Mp-!$L7$!s%>!$I$17!$HD3!$K[253!$HD-5H!sC'IQ4;!$Ea,!$FM+9!s+$:!sK$9O2Q3K!$I&2!%53';!#76$RQ!$M@,!sf&;!$Iv51Q12Q7R!$NV&!$HS/!s\+8!s:5!%6-,!s:+4:O3!s~&7R!$Q>3!$I5,!%6'2!$H5;7O2f:Q5I!$G|$R!$G[35Kf4Q5J!$GL$n!$G3\!$AdK!$7w$!$CW;SO!#dw$3V!$CG~!$CG1p!ta=T!t\$4@!t\O!t:@!$D[$!t4$5MQ2i!$BjL!s}?4@!$:yO!$tPV3p!$l#+!$:z-5S!$:z%!%'0&2l!zi%^O3S7S!$9-G7SQ4D!s|'p!$AE%6GO2!w=,!uJx!$BV%!%KX'7T!$=41!v/@^!$gM/!$@'bV!x08g02=TS7!$=h7f<O6!$<Al!s+$F!s+$G!s+$H!s+$Ii2h4__p!#I8$h!#7sD!$:X'6!#?;'f:O2S7V!#UH$!#:+%!sM17Vf8!$;#-!s@$3Q1{f9!#9B$3!s:&9!#Ot$14Q15f8!$8t+!sM%!%-4$4O2!%-_%7W!#?b%W!%/8$!#n&'!#@D%!#{B%8O2!su%!#{B$!t9&8!t9$fA!tb%!s+J!$8u`hf0Q5[f6f=fMf<Q1y!#?C/NO3p+01Sf5!$8m,3idxf;fBfLfVp+01Ap+01R!$8h$OB!#P/,!$6_$S!s+$Ni2i3H1!#PN$i!s+$`i2j2q!$7m$ji2k3H1!yY%ki2l3H1!s@%li2m3H1!$80$m!se%i2n2H!#Q/$ni2o2r!s}%oi2p2q!sP%pi2q2H!#QY$q!s+$L!s+$M!t\%!s+$O!s+$\i2r2q!sh%r!s+$P!s+$Q!s+$R!s+$!u:%Ti2s1w!s1$si2t1E!s1$ti2u2Hq!zk$ui2v1!s1%vf1f0O2i2w1xn!$52&0012112w000i2x2d!tD%xi2y2_!{c%yi2z1!|-%z!sh%!sc1!s/%i2{1!vc%{i2|3AL'!sX$|i2}3_H!#b@$}!se=!sF$Ti2~3_H!|t%~!sSD303_H!s3$30!sSC!u@%!sL+1!sy;12r!u/$31!sR7!vF%!u\$Yi322WG!sR$!uT211!tR>~!sLG!uF,!sr@!uFCyi333WF!uG%3!vA?!ya$342Hc!sR$4i352Hf!s2$5!vSE63Hb!t3%6!sSC!s+$Z!vz?!sy%72!sx&7!sRCQ4[Q60O1S7Xei382Hd!s^$8i391!s1%!#E/$}Q7X!#4P+39f1!$5c7<!s-&8!s-&4!%Xz$3!%X~/Q4TO2S7Y!#`a+4Tg02>8S7Z!$6{/=!$7''!s-%5!st,2O1O2g00GOQ16!%QX,7[!s6$<O1S7\O2S7]O2Q5cg02>XS7^f0!t/0>!$7j'!s-%6!t//2Q!#hf$1bO1S7_g02?0S7`!uk'g02@9S7a!u6%Q7Z!#{{$O1O3S7bg02AAS7c!t:,?!s-&;!s-&7!t:+f1O3!#:V&pB11!%c&$!$7YU>O2S7dO1S7e!sA3:O2S7fO1S7g!sA36O2S7hO1!ur,!$7y27d!#a>/7Q7f!s70:Q7hO3Q2@O!#vI'f0Q!xO1Q!xJ2@!s-&!yH-!xJ0Q!x$&Q!w{4A!s-&!y4-!s`+S7i!w~%7_Q7bQ!wF/B!s-&!xb-!s]&S7j!wI<!u4-7i!tf;7j!yE'!tE5C!s-&!xm-!tE+k!tE5!xfXBO2S7l!s>+!xl+7g!xB>l!xB3d!xB3f!xB5!x<57k!wvCE!w~5!|s2!vT5F!w{5!|;<g02A_S7m!#\3&!&#s-eQ47!$Qo$7nO2S7o!xE/7o!zS3E!$I1$7pO2S7qO1S7r!uP&S7s!uS8F!sX&tO2S7uO2S7v!uH'!#30'Q!#3'$!t=$!#3'-w!ui0G!sp&x!uX5S7yO2!%J,T!%Vj4!s/$49Q!%di$!%Vu27z!#Ub2Qf1Q4=O4S7{!%97C!%btC!%``D!%`3h!%Uh'7|!#TkH!s^&\!s2$l!#QV&eQ4V!}]%}!#Tf'!#M9X!w\03i!z<$?f1O2S7~!s3$zf4O2S80Q4J!{'+f4!z|$M!#Jo%O2!#JPR!%x'+!#f{'y!%^L+{p+01K!%^M-!#H%$!%96H7mQ7sQ7y!%9?H0FKQ7[Q7\O2S81!$9J%7[O2S8!#uR&7\O!%EA&7]!ub'S8!{l&S8!#>x&!s\%5Q5lg00HH!s}%f1O3pB0000i3:2HapB013:S86Q!sP$!sa']!$0#-3:S87f1!#cJ$Q!#cE$7[O2O2Q82eO1S88Q83!#Qa9!%S'4!|g+!s/%:!|p&!|r589!%$k>n!%S?=3SO4S8:!%S5_3_Q2jQ!%R3+8;!}ke!#Y'9!#Vn98O6!#\uC!$t|+!&C'S!s%:R!s%]5QO1!s$7S8<!s?9!s$OS8=O2!#[C'S8>!#5x~!#_[+d!s/'X!#dS$!%cO18?!#c{I!sk$7}Q7T!si$g02B:Q!#^R'!}b%@Q1`!#H^$8AO3S8B!#6K1!#\`e!#\@:5Q1Gf0f4O!%wo$8CQ7~Q14f8Q15f7Q!wB$2S8DQ!%np%GQ4K!s+$Lf6O2O!%2#$8E!sB&!%V$$eQ3l!#[&'!%>h'!#3b/!#7LO!s+$!#Zv-h!#BD%!{a~!{a$7Q!{#g!$I80S8F!s7/!%X07!%e=++01Fp+01N!#\]&S16f|O<!#9~,9!#:+4i3;!&6\$20pB213;i3<!s7&1!s7$<!#:N55cQ7v!#CF7H!#BT$8GO2S8H!#Ee+!#Bz0I!sL&I!#Bz$i3=2HipB113=f1Q7^Q3@!#G5&xO2S8JO2f3Q3@!#;f4g00a8S8K!s[&3B!#;>'4SO2S8Lg00CKS8MQ5c!|S$^Q7ZQ1Ng02B]S8NQ3@Q1E!&C1$!#~s$8OQ3BQ4S!s:&!sm%PO<g00BFS8Q!tm0!uE%K!#Gt$2S8R!#<e+ZQ8RO1S8!sf$TQ!tP4Q!tK+8OQ8RQ8!t@'8SO2O<f3O4Q8Tg02C?S8U!t>0L!t>+VO1!#<}&ZQ8VO1S8WO2!%SDu4D!%SDE8L!$4n<i3>4cstr!yj$>i3?3Hi!z0%?O4!yy6!w+5H!s-&D!s-&@!y[&XO3O3S8YO2O2e!z0,!#JM2!#M{$!&-}$O1O3!zO&8YQ3@!#7Z$!#BZ3!x[+8V!xF+8WO2S8Z!x>CVQ8W!x>'W!x>$4O4Q8ZQ!x92M!u;&[O2S8\!x<0\O1!x99!#At@!%G9'9O3!#|B%!#Ai1]!xt,T!%{,f!%v5&S8^!#<^C!%zBC!%^wP5ZQ2oO3!#x{,!%1S&!&+P5^!%x^$8_!%x^$8`!#KX%!si$!#<5/!%k4iBQ!%x6+4O2O3S8aQ3|Q3}!#Ul%1!%&3&4H!%+j$!#3t$bQ!%gQ$!&'g&!#p`&7Q1zO2S8c!sS$S8d!#<$'E!#q`+!#;lLf0!#96/!%$t4p+01Cp+01Q!%a8%!#LB?3>!~,%!~'6!ud+4T!#6c%e!#Tp%!s4%fO3S8geQ8g!&D5%8e!v_&!~$3f0!{&%hQ6AQ1bfK!uo%012>f1Q8ff0O!%%^$T!#V5?!~f6I!~f&ei3@3YB!#4J$@pB013!#;7$^Q3?f0O1!}v&8IO2S8i!#VG7!#3?%?f4O1!&;{+Q1N!tO$Z!s=$!%Xf,!#{3'8j!#3^9!sp%!vb$f0!sW,!uo$wS8k!s{&O1g02CdS8l!$xm$!zG&3?Q7ZQ7ZQ8kg02DIf4!tS'!#4P$!sc&2O<!t{'!$>''!#;_%!tp,m!#:9$S8nQ8jQ8U!$_m$!#4c%!$_9$S8o!#4e4!#E&&!%k+7!%O301!s642_!%P'&!%kFJ!#WGE5RO!$'me!#46%R!#I'$4DQ7T!s}3!#Ny93!#~i$!#3rEhS8p!v^&2w!y\%f!yW8f3!~\:hS8q!$R$$!{y>?f:O1O1S8r!|$0!#:G$SQ1qO3!sK'3O3Q7Zf:O1f4f5!#=W%!~vT!|k%!uY${f0O1!%$Q%102011112Xf0O1!sK/O4O!#fG/7oQ7pO4Q!#c3=!#ML$sO2S8!$X`/8t!#c32B!#<y%uO2S8v!#KN'S8w!#Fh7C!sU&xO2S8yO2S8z!v~;!t:$!#c0,8{!vy0D!sp&|!#c058}!#c0U!#bW,!#bG~!#bGN!#arb8@!#Cl$~!#arq7~Q!#a^9!#]T$!#a^r|p+01L!#a^]8wQ8}!y$H81Q84Q86Q87Q!#_d=!#_$,!#^LD!#]wf!#Z4f!#YIP8~!#YI&Q!#X~~!#X~1!#Xn$!#X]$!#XD6!#dM%!#XD{!#V;RGp+01Op+01S!#V;%}!#V;BpB213!za$!#U}:8z!#6;'7q!#N['!#5W'7t!#5J'!#UR48|O2O2f4!#?{'!#BG5!#UO$!sF&!#UT'!#@K%4SO2S90!#B2:!#@x08m!#UN%8PO<!#Oa,H!#U%/HO1S91O2S92!#OiBHQ9!#Av&91!#U%'92Q8UQ8i!#OQ/iO1S93!#Tgt7T!#TgH90!$bW@!#=Y&!#TX;!vj&!#;f-IQ!#xR'!s-$A!#;+$94O3O3S95!#T]H!#Gb%1S96!#?{/95!sB+!#TjBi!x/+93O2S97!x#CiQ93!x#'3!#Tj'97!#Tj2J!uH&8O2S99!x?/99O1S9:!#TmF!#T<O!#Sg~!#Sg;7T!#Sg=8`!#=1%!#SKz!#S848b!#Fy-!#S&+8d!#6Q'!#Rm|D!#e3,!#Rmh!#Mq'9;!#DZ%1EO2S9<O3S9=eQ9=!#Rr%9;!s\$!#6?$!#R^&H!#R^/9<!#R^D!#Fw$!#R^37t!#R^+A3YB!#f{$!wg$!#R^27u!#RS8!#Ox-!#Oi6Q8pQ!#KM>8tQ!#KA7P!#KA~!#KAZ8tQ8u!#KA@!xI->O2S9?!#KF-9?!#KF2?!#3U%@!$1w,S9A!#KC18XO2O2S9B!vd;!t#$!#K3,9C!#61&4!#J~59D!#J~~!#J~~!#J~p7T!#:5$E!#J~~!#J~/!y4+!#K't}p+01M!#K']9AQ9D!#K'~!#K'~!#K'~!#K'=9E!#K'~!#K'Z!y|-!#K0~!#K0PHp+01Pp+01T!#K0%~!#K0d9B!#6$'8v!#E-'!#5T'8x!#K0=9!$\N$5Q3A!#K'<A!#J~'7[!#Jy%F!#Dy9AQ7[!#e2&[O2!#Jw7!#L}$!#Jw$rO2S9G!#EnA7qQ7r!s|'r!#Jo+GQ8UQ7u!#EV-7uO1S9H!#Jot8@!#JoIF!#JoaA!#H82!s-$FQ8u!#7N$I!#J]HA!#@t19IQ3A!#JPB7u!#JP+HO2S9J!w`CuQ9H!#JP&H!#JP+JQ8UQ8J!#OQ/JO1S9K!#J8~!#J8~!#J808@!#J8@!#<C$!#J8~!#J83!|}$!#J30!#5Y/!#J8|E!#Y0,!#J8g7[O2S9L!#CZ%!#J3$MO3S9NeQ9N!#J3&L!sW$!#J30E!#J30M!#J3D!#Ed$!#uk4x!#J3+B3YB2!u/$!w\$!#J328y!#J3x9?!#J328[!#J%~!#J%U9?Q9@!#J%%!$V%RHO2S9OO1S9P!sA3DO2S9QO1S9R!sA3@O2S9SO1S9T!$2%$!$VP%S9U!$VS/9OO3S9V!$VV/9QO3S9W!$VY/9SO3S9XQ2!t#$YO2S9ZO2S9[O2fZQ7mQ9UQ9[Q73Q!$0V$b!uYEf0!u'3EO2!uv5A!s;%qO3S9\!u='!w,$!t='D!t=I!#\]&0Q!sn:@!snQE!u=,!w#-!sx&2]g02DmS9]O1Q1_Q8AO1Q7_!#3R$S9^Q12Q!&$M+if4f3f2g02ElS9_Q1bf1f0!$[H'if5!sG%O!s3'Q1Gf3!#P,'f2!#Ow$f1O4O2S9`!t5%!t%/f1O!s3'Q1Gf2!sb$i!s[$0O4O2!t3+Q!tM%2!'O+$!t~'aQ9`Q1if6!tK$!sI%3f2!sI,g02FI!t9'f0O5f0!$k@/!s-%0i3C3bs2!|:$Ci3D3bs!|G%!#FG$ci3E1m!s7$Ei3F4segs!s4$FS9bQ2]Q!vm$!v\/9apB113C!s+$!#EL$c!s2$E!s+$FS9cf0!x@/4P!u5%Q8I!s/&7pQ!#bQ&d!}X$!xp04PO!&qQ3g!#TG+4P!#T:%9dO4S9eg02G[S9f!&pk24O!ss%fW!$[\T!#>#Q!#=0@^!#<}+2l!&lq-S9g!#T5p!#>_D2lQ3g!#>_%!$6K,8_Q3XO3!&rY$9h!$66{!|T$0!%z:%9!#T8&!#<O&f3Q45O2!$5r%8cQ43O!'=B%9j!#>`Vp,1B!#LeAA!#po$!#>`E!#>T7!y{$O3eO8Q9bQ!{`1!zu$96O2S9kQ98!{b'tQ8uO3S9l!{`2!sK$!{`49kQ9:O2Q9lO4S9mQ!{N57o!sa%f4!#M=8!tw%7o!t_$eQ2F!vp&n!tj&o!%'{&!sJ&9n!#^c-pO3Q8M!x3/O1Q12f!$uq$w!s9-!%Kp$I9!xY&!#6L$1i3G1ypB013!%-l$wS9qQ7oQ7o!#ML&oO2Q9oQ9pg02IWS9r!yQ4!#Dk$!tB-!s19!%>X$2!'ey&2J=!td+J`Q1G!$x5$O4!$6a$3!#Tq$XS9sQ9nQ9n!#JJ&nO2Q96!#t1+l!$6r+12Q!$6r$!tP95c!$6z+0O!$7q'!#u+5O<S9tOBS9uO<!#4:q!#3Z~!#3Z27}!#51+9hQ7TO3S9v!#3Du!#3161eQ44!$Ac'GQ9j!zv/w!#36yB!#Xu$!#36A!#SI7!|s+9k!#38;9k!}L&xQ7xQ8x!#3&2xQ7x!#3&4xQ9KO2Q8xO4S9y!#3&58t!sa%!#3&@8t!st$o!tQ&z!~w+!s?&p!w#/{!~wJ9qQ8tQ8t!$MO&tO2Q9zQ9{Q!~H_9s!#3:$Q9u!}c/!|c%|!|c~!|c~!|c&8~!|c-v!|c&}!|c~!|c5!#wY&GQ9w!xb/~!|cz!$KV0S:0!|fV!{I$!|f&!{f49?!|6'6O2S:1Q8xf3!{q?!sW&z!sW&!%@g'!s?'{!v5-:3!{qM9?Q9?!#9`&?O2Q:2Q:3!{qd!|^%|!{q3!{n~!{n~!{n&9E!{n-!$j^$!{k~!{k5!#]9/GQ9~!s8-!{mTQ!{:X9?Q:1!{:&yeO4!#[x'9m!s40e!s40Tg02KDS:4!{l&f@O2O6Q9RQ!s9,D!s9%P!s9-H!s9$7mQ9VQ9Zg02L_S:5p,!'nf&p,1oQ22p,1rfH!+<&&UA!'mX+!#M}V!'LR,!'KlD!&pnD!'J_f!'J#NQ!'Iz]!#ev,2l!s/'iQ3tO3O3S:6!$s$%20O2S:7O3S:8!#lP'!t,?:8Q!'JO~2Q4FQ!'J1$4IQ!'Ic/!#u;&GQ1zQ4LO2O2S:9!u8&:!#l-$::!'IW~!'IW%~p+01N!$p<&!'IZ%S:;!}9;!}77!%}P2Q22O3S:<!u=&<!'uT%!'c'R!$Xy74X!%2b&:=!#rRH5ZQ3[Q!y$-!xGK!tY-!s2%!$bf&!%ge$Q4EO2S:>!&`\%!s@'!x@%E!x@%?!x@$!#w\$!wk1!$%86O3S:@!w?O!#GL$nQ21O3!#jo%7n!vD$[Q!&Q\+!#Pl$!uJ$>S:Af=Q4S!wQI!#viA!~0W!%\~$!#w$'S:B!sVA4V!%]%3!#wZ91!%XO-!#{#$:CQ15Q4S!#Li%!#wz@!v{1O2Q21!#n7,!vp/0!{M-Q:<O3O1e!#Vl8!$5k-21O2Q8Gf!%<$U!wN2!$3{-!#Q&J!#66'!s+&Z!#6E,!$sH$:DQ:7!#gM$!|7R!#5X$!u%1!#>a&0!|E,!&%9$Q3hO2S:E!#QE+!|D&!sG$!|L$3h!|L%F!|L%!|N8!#5;$!$2f?O4S:G!x`N8!#dx2!x$':<!x$$O4eO!$2}$WQ9YQ!#>/46p,1rfD!#>/~!#>/~!#>/~!#>/V!#=n+4O2S:HO3S:I!#=nHI!#=n~!#=n@:9!t~&J!#;E%J!#=\dQ!#<~b6O3S:!&$D%:K!#<~h!#<nJ!'&`'!$&M&!x3-!#<y]:>!$%c':?!w9&L!#306Q!#<BU8sQ25!#<B'8sQ:Af=Q7[!#;}~!#;}E8@!{eH8@!#;zX!vn%5!$8-&!#;wT5!#;wB6O3Q:K!#;w:!#^z$!#;w+5O2Q8|!+8YV!#;wY!#\>-!#;w':DQ!#4&$M!#;av:!%I^'!#;O&:F!{4&N!#;@>Q!#:yiK!w&$!#:y+XQ2@!#:y59p,1rf@!#:y~!#:y~!#:y~!#:yWI!#c3$:O!#:nHO!#:n~!#:nAJ!#`N-P!#9:%P!#:s~!#:sI9O3S:!&kY%:Q!#:s~!#:s=!$aT&!x8-!#:s`!$Kl+1GQ:L!#_01!#:ze9>Q28!#:z'9>!#:z$!#8R&!#;#~!#;#D!%+k+:B!#:UK!vP,:C!#:RT8!#:RB9O3Q:Q!#:R:!#i[$!#:R+8O2Q8X!'qJJ2!zH=!#:RJ!#fz-!#:R+M!$ES%!#:Ow!#fm0!#:T%N!s=/!#:V~!#:V$Q!w-$!#:V'2;Q2?f!#xR$AQ2>p+01G!s?$<Q!'zeP!s%-!+@F-!+?wC!+?4D!$KHP!sH:!+='Px!+<Y+!+<Kh!s+$E!vJ7{!$KT%!+;H'44f5O2Q!+:n~!+:n&p+01@!#cO/!+:tO2<e!yO$MQ1Wf~fz!yEW!$`p,!+8Rh!&>z$W!+C+$:!%<ZJ!#A@D!tJA!+E[$W!t<J!zAG!%`k&:R!'_M$!zL$!+Rv'!t0C!$iNM4D!s},!#AVr!#?a%{f3!+'z$Q4G!%`4,!#f|${f6f5!+7L$O2!+_K$5Q1E!+Cd$N!s0&!#Ag^!#l:,!{d-3idx!|0%!#l:8!{nN1OeO1!'ln$!s$/i3H2Y!$uf$Hi3I2Y!$Re$Ii3J2Y!vs$3Ji3K2Y!$Rw$K!s+$!&4b21!&4bG1!&454L2NG!t2$L!t\%!s^$!'Aq0!'@u4!&0x5j!$K>+!s$%!'A:=!&0V5j!$JV+!$Lz%!'DK5!&/z5j!$Jk+!tE+!'Dh0!s1Dl!'KI3!'EB3!s7E!vO$!'EdEi3M1l!x0$Mi3N2b!wt$3N!wn&10113M!$Ur$2112[13M!sS%!sd$0!sMI1!sMI2!sM>!sA%!u//!y`+0!z->U!sL7!&=^0O3WR!{;%O!sY$yi3P2Y!z5$3P!{;+0!zm8ci3Q3WRs!se$Qi3R2H!{z%Ri3S3HWr!s3$S!{[Boi3T2SH!sR$Ti3U3_H3!s3$U!uZH}!sLH~!sLG!&B$3!}|C!v59Ti3V4SPAN!v6$V!s+%i3W2SK!s2$Wi3X2CB!s2$XQ2DeQ2Dei3Y3RI!$Dn$Yi3Z3RI!$SS$!&>n'!#3`:i3[2RC!sR$[!w1?!sR%\3RAL!sS$\!sSE]2R!xx%]!x2BTi3^<CEIL_RANGE__!uS$^o").
Qed.
End SLOT.

Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.

Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+|_p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g002^p,4CE__O1g004<!s4-2NGg01djS10p,2stp,2LBp,2MFO4g02Ocg02QAS11!sD$O1O1f!sO$cp,1gp,3ACTO3g00J:S12Q12g00EQS13g00EmS14!sR$O2S15g00G3S16!s8$g007ES17g00<FS18Q!s%'g00;AS19g007cS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%5TS1?g000nS1@g02RPS1Ag02SeS1B!uJ&1gO2S1CO!u<$cO3S1Dg00JUS1EQ1?g02U;S1Fg02VIS1GQ1CO1S1Hg00\6S1Ig01]NS1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00kAS1MQ1J!s%$Mg01fGS1NQ1N!ts$2WXS1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00o4S1Qg006KS1RQ!s%$g00e<S1Sf1!x3$6hS1Tg000PS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00?GS1Zg00A2S1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2O2g02Y!ya%f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g01c4S1dQ1J!t%%eO3!x+$1\DS1fQ1N!sJ$\fS1gQ1UQ1Ng01]:S1hQ1Ug01_:S1ig01`MS1jQ1NO4S1kg01aIS1l!sW$iQ!s?+mg005nS1n!s?$@f1O3g01gYS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q1Fg00<kS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g02ZMQ!#428[hQ!#4,11gf3f!st$Cg02]ES1u!|u%^US1v!~R0w!uQ$2Q13Q14g02_mS1xf0!zq%6Q!s2%g00GOS1y!zK'!|D&zQ!zK%{!#3v$|!sq2a>S1}!sq-!s2$Q!sT'~!sT2bOS20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3t%?Q1@g02ccS25!sg+:O1O3!#5c$jgS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq/e7S29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yE%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg01[4S2AO1Q1gQ1JQ2AQ1hQ1Jg01^\!~-'@g01_SS2BO4S2Cg01_!~I/@Q2Bg01`kO6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g01abS2G!~]02Ag02fIS2H!{L%!z5&2I!{U$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$LQ1?g00^PS2Mg02gYS2NQ1xf3O1f1O2g00_0S2OO3S2PQ13f2f3O2S2Q!#6b$!#6h&51i!}E$5!#49$62ai!}t$6!we&!~e/?Q!#68%Q!#63&Q1kQ1mQ!#5P'5O3Q!#5K/pO3S2R!sd%g01n6S2Sg01oGS2T!|\%20WS2UO3S2V!zG-T!sw,S2WO2S2X!{:-0fLS2YQ2WQ1YO2!y'$S2ZQ13g02h:S2[f1Q1R!vO&!{]+2S2\!v6$flS2]g00hAS2^!y[$1S2_!#4s&!#4u+!t^%g02iVS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g02jdS2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=s$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=x'S2h!#60$!#7}'!#5@$2i!sX1}!#>R,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#Cv$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BiO!#Am%7O2!#BqBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?w$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$E<$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g02l8!$RT%!$05+!$N@$2K0p,3LBKO5Q!$0Y4!$M#$!$0[$3]fZ!sZ+f0!y,$p,1kfcO2g018dS3^!yW+p+01K!yZ$!#f%$!|V%YO2S3_!s4&!z,-p+01LO3S3`!sJ$!zX'Q3^!$-9,!sd%a!sr'!$N;,!sy0!sV2bO2S3c!#Ff-S3dg00FKS3eQ!$Fc&3f!$4Q%1zO2S3g!t3'bO2!s?'{!td'S3h!s/'i!sN'!s\$jg00GlS3kg00HHS3l!t,%f1O3pB0000i282Ha!wd$8S3mQ3jQ3k!si'{O2S3n!#HY,8S3oQ!tr$!$QM%3pQ!th'!s8'q!tl'y!sM-rO2S3s!tr't!s/'u!t>&!tf$!x#$!tg+!ta'v!ta0!so%w!ta1xf1Q1sg00JnS3yg00KT!ux'O2Q3geS3zO1S3{Q3tf4Q!s3%|Q3hp-0p-!#V%$!s%&g00L5S3}g00LUS3~g00MAS40g00MmS41!sI%NVS42!s1%O?S43Q!s%'g00O^S44O1O1S45O1S46O1S47O2S48Q!sf$Q!sa$Q45O2S49!s:13Q!sb$2S4:!s9'4O2S4;O3O3O3g00QeS4<O2g00RQS4=Q3~O1!s?$S1S4>!s5$g00SQS4?!se$?!tu%TMS4@Q1@O1f4Q!sA1SoS4AQ1@f!t8$Bf2Q!sP&O4S4Cf4!s5,O4f1!sc/Q!sy-!sh$3O2S4DO4!s[/S4EO4g00TkS4F!s:$g00UIS4Gg00UmS4H!s;'VXS4Ig00W7S4JQ4Jg00WWS4Kg00X7S4LQ!sQ&Q4IQ!sG$Q!sB%[S4M!uA%YiS4N!x7$:O2S4Og019US4PQ!s<&9Q1;!v}%Q!tb$[VS4RO7S4SQ1IQ4JO1Q4G!t57Q!tL9Q!tG'ZLS4T!t1$YO2S4UQ!tB,8Q2!tB$O4Q!t:%V!t:Bg01MQS4W!sB92=TS4X!sB7f6O6S4Y!ty@Q4Q!ti,2dO2S4Z!tg&O7!uzD!ta8Q!t\:7O6S4[!t\BZ!t\$!vX$2!z=$\!t\6!sh@Og01N5S4]!sm&1b!w1-^O8!s$%g00]<!sm,KO2S4_g00]^f0f2Q1sQ2MQ2OO!#GN$Mg00_Pf0f2!#9^%dg00`<!t,$4f1O3O4S4`i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;]$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4!#:4$Y!~5%bQ12f6Q13f4!#^i$S4cQ12f8!#^\%!$Wv%6f!#9W$!#Yz1!#Z-0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$JU$14fmO!$C_,fm!#[A+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat52!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$F!se'G!s=&3!s7$Gi2H!s7&4!s7$HQ1cg02A_S4dQ3sQ13Q3r!$N,/4e!#;B+Q3^Q3`Q1YfIO3S4fQ!#?&:MO3S4g!#?&/S4hQ3aQ3dQ3fQ3iQ3mQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3hQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$iQ!|4,zO2S4j!|7&Q4_Q4`!{-%!zz%!zq%Q3gf!w2%B!vb%!w#%!w3/!w$/!vu%!vj&4fQ!u\P1@!u_5AQ1@f!w?$k!ud,!#7FTQ4iQ4PQ4O!~v+l!#3c+lO8!uu;!}`%S4mQ!#c&$3J!{k/S4n!$mH&2K0O!zc%BS4o!vISO4g02mU!#G252AVO3Q1!#rc,2L!#HD&@g02o3!sT,g027c!zl-!vU$p!#Bc$f0O2S4q!#Fr$4q!{:/!~i%ri2I1k!uf$IS4sO!#t$&4sQ4e!#pZ$4rQ12Q3J!tN+Q!t++!t9$t!t+&t!t+1!sf&!~k$3O2S4u!sg6!z\$v!sg&v!sg2!sU55O2S4w!sU&w!sU/!t<&!sU17!#Y\$3!s5&8O2!sY/g01:<S4x!sY'@!se%f0!sU&:O2S4yO3i2J1z!v@$Jf1Q3r!#Kg%6!t<&3r!sV&9O2O3g008HS4z!s{$yQ!#7=%!tE/!sp-f0O6i2K2E'!x~$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$sQ4eO2Q3^Q4gQ1YfJO3!#5T;N!#Tb%!#MU+!~pK!#:w23}Q3~Q40!#GW06O2S4{!s:'9Q4;O3S4|O3Q4<O2!#3Y&O3!#3[+!#F=-!s+%D!#F,-!#GE0Q4B!#FJ0}!s51~!#G9$AQ1@f2O2S50O4!#4YCV!#EC^Q4Og00ZoS51!#E8&WO2S5!#A'&!#CKZ!#DfA52!#93,=O2S53!#6L&54!tDF!#7EE!#Hq'!$]Q$55!t/+6!#D:JQ4]Q!tg-7!#D,&!#80@!#Bb$!#BZ$!#BR$!#BJ$!#B94Q1Yf3O2S58!#3+%1f3O3!#B9%6f4!v9&9O2Q3LQ59!#A}Xf0Q15!#Am+p!%'b%k!$^r+fJp+01[p+01_!#9u$!uM%!#==T2of:f0O1Q30Q26Q2sQ2v!#[CYR!#[CEsQ!$f&$2pQ2r!t6ZT!t6ES5:f0!t3%g02oQ!$ze4p,1gp+01Up,1k!s|$!vf$g0311S5;Q3]!#\h,}Q1B!${7+!$sW%5<!#\y/f;O3O:Q5<Q1uQ1QQ2[!#>\$O2g031KS5=O!%+~$QQ1RQ2[f!sc'!$me$O2Q!sH+2g0000S5>!#6E$O2S5?Q2A!u~$!$%M+!s:%!$%M$1Q2G!$}$-!$%R&f0O2S5@O3S5!se%U!#nQ+2O3S5B!s6+!yg$O3S5CO3S5DQ26!{V$R!#eU+3O3S5EQ17!#R/%S5Ff5O2!#J_$5E!#82+!s+%i2R2gh!{8$Ri2S2b'!s2$Sg032WS5Gg033nQ5Gf0!w\$O3S5H!tr2g034E!v<$3S5I!ty0ZO3S5J!#AT%!#xOLp+01\O3S5KQ1o!vP/S5L!#uz&!up'g035_S5Mf3O1g0379f3!um%N!v5$Sf0O1f5!#@2$3!s9-4O2Q!s\%!z[3!v;/T3blk!v0$TO2i2U2hi!}I$Ui2V2l!#Ds$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5F!z=%Q5<!#_c%5O!yr$S5P!ty&!zA$5OQ1[Q5<!z:+S5Q!x5&S5R!#4\3R!x+%Q5GQ!wn+!wZ2X!tT$!wWI5JQ!w83!vv/Q5P!vw4Q5Q!vx0S5S!v{9!vt%!#3dYY!#4tE0!wU,5DQ!vKM5C!zoX]O3S5T!vN-!uoB4x!uH$G!#hC'FQ!#3GF!#z<+!#38$U!z&9^!z&4!%:n%T!}k+8SS5VQ5?Q5?g038nQ5?O1S5Wg00acS5X!sO+9JQ14O4S5Yf4O5O3!$sh%\O2S5Z!zS$!zp0Z!#k$/5=O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5T!uU@Q!uP'Q5WQ5Y!s{,^O2!u93[!u95[!u9Sg039h!#:^<[!#:^&ZQ!#oP1[!#oP$X!#Hk=\!#HkEe!%&6'5\!#lY'!s7$!$|/&!%&M'S5]!s/'^!#lF-Q24!#lE35_!#lE/2aO2S5`!uu-8S5a!tL'=O2S5b!tL-=!tL,>!tL,!#p`%S5d!tL1=!tL5e!tL1>O2S5f!tL1g!#K_85cf7!#mX$5hQ5]f:!s3&i!#KyE8Q4|O3S5j!#Kc1S5k!#Kf8!#K/$f2Q!#K/&E!#J}E!#iBDV!#JCy!#h'-!%/-&2S5l!#fR'S5m!tID!#Z:,!tT:l!#I}DPg00YFS5n!}h$l!#L#&!%%N'5oO3S5p!tg+!#JGp4aQ4bQ4cQ!#X<$!$Dq&1Rf5!tR/q!~V6!~b1!#JA?3Q14p!#}v&!#JK'+01D!#e=1Of^f{!#JE/i2X!#d%%6!s7$X!#J+$!#J>,!#J\Gi2Y!sm&5!s7$Y!ss%i2Z!s=&7!s7$Zi2[!s7&8!s7$[O9!%9_$EbS5rg01G5S5sg01HHS5tp,2stQ5CO2!#@W%1C!#@W&u!#6O%g01I\S5vQ14!#U3$!#;841?Q5rQ5sQ!sw+T!sw%!#7u?f0!#7j'S5w!%,=$!%PJ$5x!tS'yO2S5z!#8%&!tS+!#9]%0!#8`+\O2S5{!#72$6!t_6K!t_FQ5{!#9L+5y!#9&%!tF/!us83Q1RQ5wQ34O2!$/J%g!#aK$!tu&U!tu,]O2S5|!u#%!#Ik'!t_>|!t_,!t,-f!t,%g01Y@S5}!#BYV`!#BYBp+01^Q5}!sz-!%T0,p+01_!%T3-!sG$!$Tt$3!w/-RQ!%Sy$!#;Q/`O3S5~O2!$3#%\O2S60Q!%S'660!%S'7Q!%Ru&!}W$0!u[<_O2S61Q61O3S6!#D0J_O!$>=/S63Q1pO3!vD1fgg03;B!sy$uQ1B!v8,O2S64g03=;!u:$!%>,'3rO2!s2%2S65O3Q4d!vp6h!vpIiO1Q!v`36!v`96!v`8S67!vc2S68!vf,!vK163!vq$NfhO2O3S69O2S6:O2S6;O2fGfA!#k`'fEO4!t}$ZQ1YQ!%8y2!|L$!%>4-!#[-%!sS$2b!%MQ%6<!%9U0012J!%^s&+01e!|F&!s[&!s>$!s^%=!s^/fHfCO1Q35g03>P!w,1bfk!w,'Q4zQ1uQ65!x5$!yT%G!%Mm$!y['cO2S6>O3i2\1m!t]$\p+01a!sU+Q65!sV/bO2S6?O3eQ64f3O6fg!z7JbO3S6@!z:$3st2!$ER,kO2S6AO3efcQ!$B:'k!$HW&6Be!#Ef2!sq$CQ1Yf_O3S6D!#El;cO3S6E!#v/06F!#Er<fO2S6G!#DL,f!#DL+!%GU'S6H!s/'I!#DL0f!#DL36J!#DL0!|N$K!#DL/6LQ5\Q5^Q5_Q5aQ5bQ5dQ5eQ!#Dd<Q5hQ5]Q5iQ6Hf=!#Dc$6MQ3hQ4mQ4nf0!uz/24O3S6NfqO!#s]%!#;}$!#=B^!#=7-!#=+$!sz%i2]!#=2%!#>Z$]i2^!s7%6!#xI$^!u}&6CO2eQ6DQ!wR86GQ6IQ6JQ!v8aQ!v1%1!#x[5!#xQD!#hI\U!#j[3lO8!#klaQ51Q4i!#hZ&6O!su+6O!#E@DQ1@Q3_!#yh'!}d$@f!%K?&!s3$!$FE$!#Da4f0Q2YQ6!$`K$S6PfAfmO!$%%$!y]~!s+$]!s+$^!to%!tT$!%#v,e!#5-02Q3q!$BK%!%[|%!#:h'\!y|~!y|-!#I+2!#NC:~!$:p/6Q!#NF%S6R!#NIe!yZ@!$8U-XO2S6S!ye+T!t$C!#N$~!#N$/Q!#OF'S6U!#M`~!#M`+f5O2S6V!#MSfNO!#MS1N!#MS1Yfhp+01F!#pu4!|V~!|V%S6W!|63Q65O1S6XO2O2!#=c&!|f16!%eZ'b!|]~!|]=!#7^U!$>UO!ug$!zSE!$>G7^!zUH!zC+2f1!%ZA%!$:|'1!$:|0!y{'@!$:R$!yP,+01a!#6s~!#6s66Q6X!tm$!y/9!#O>&!#B9%S6Y!%bk%!yC$R!%n}-:O!$]n&!#OB$l!#PI,\!#>A~!#>A0!~d,!yj3!#7?$Cf1Q4D!#^PE!$$g?n!s+,4OQ4UO3g01LKS6Z!s?$l!sH'5Q5o!$M\$!#7<,VO2S6[!#5V'\!#={+\!#5YT!uj0!wv'f0!#<1%Zf1Q1Rf2!wh1f3O!#p4'Rf1!sR+2Q1Rf3!#\\,6]!sU$4!z|6!#5y/f0!xc&}O1O!%#],!$W',6NfFO!#[8$!{C~!{C1!z|+!#?8$S6^!#Z;%!#5g$_!sB$X!z|8kO1O1S6`!|#>!%m7&!{J~!{J:!#6,U!#>qE!$@8'6a!zP,a!#EKF!v+$f0O2S6b!s3&!yT$c!#E91!$Hc+h!#Kj~!#Kj$!s+$!xy/YQ6_!x=;!#ER&!#50&!#EV&!xH%fR!#Et,_!#Et-!#<;81Q!s%$!sr&^O2p,1nO2!#o\%!#F'~!#F'@!#mq0g01ULS6d!xq$8Q4{O3!$[^37O1S6eO2S6f!sB&!sV$g01V5!s{$YO2!s`&|!#5>&!$;IED!#GD0g!$[$+!s;%f4Q4}O4!#7La!#73$4O!#7O&!$8:&2!#Y^%h!#7C%Q4]g02B:S6i!sN$jg00l>S6jQ2eO1O3S6k!$;-I!|H-!#@FQ!#P~D6h!tS'4Y!$;Bg!#HQ,l!suf!#:p,!#Jd,!s^>g01LnS6!wb$6!#<9'!#q&$^O2S6oO3Q5l!wf$Q!wa'Q6j!&+s$!$<_&!#JY&!$<^k6Q1Zf0Q6]O2Q2gO2Q6cQ12Q3Mf6!$<P$13Q14f6O2S6p!~L+f5!#c<$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6_!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$q!#<<~!#<<?!s%+!#Tz3!#4G8B!#4GjU!$dA&1O2S6rO3S6s!}O0!#U_e!sri!#Fh'6oO3S6t!~N$s!#5kJ!~mIQ!s}%!#~7+!~5Z!xA01!#k#%f3O2S6uf1!#Fw%Yf2O2S6v!zE%f!#mf$!sQ&!$<L$3M!sB&4!~7%5!#V7Tf0!#lF+p,1k!$H+-1nfCfhp,4NFI!$D4$O!#{,$!#AH~!#AH16q!#AH<!$7bH!#lM'5@O3S6wQ!$7c7fO3S6x!$57?p+01gO3S6y!#KS&!&52%!#|-$O2S6z!#rR%!w]$!#rq$z!&5W'!x-%!$5'@!#CR%7!u>&!t|;eO3S6{!t|D!uK$|!t|+6_!#~$%6}O2S6~!t{5~!w3$!twG!#Ey:!#~H+3st2!u'0cO3S70O!#~Y&!#TU-!v`+71!tc'!$#e0\f5!t+66@!st,^Q!uL$72!sg4!ty9!&3U$!#~R'Z!#J/&73!#8v%1^O2S74Q1[f2!x,%6g00I]S75!sX'[f3!$LY'!sh%!u:$6O!#xz&!&QX1!s%8aO1!s$9S7!%MU1i2_3off!wG$_!#9x%!u>+7!%&D1!#tR0eO3S78Q1Yfb!$;=1!y6&O!$;0<!#:k~!#:k150!#:k33Q4BO4S79!#X]m!#:z'55O3S7:Q6rO3Q6o!#XP%!#Ps'7;!#Gse!#ElEr!t?+<!t?Dl!#:GH!u_0O!#Ey$7:O3S7=Q4]!s?-pO3S7>!#:nr!|c$76!#Zc$!$%`&6cQ3MQ3LQ16!|P%!#ig%7?!|L&6!#4=$Zf4Q!$8RXf0p,1nfD!#:h0fBfk!#E\,!#:b~!#:b5!ub%\Q!~u%!&<M-1Rp!&[\&!#]a$7@O2S7AO2g03?hS7BQ7@Q2z!sY-3^!}g%fcO3S7C!~$1y!$#A07D!#[-~!#[-\!|B/!$skD7E!{/$b!$sk27F!#ZK/l!#ZK~!#ZK57CQ!v~~!v~&!#wo=!#wJf!#vjr!#HlG5!#6d%!$E:+!#vV|!#GB&!|o,GQ5qO!#v\eRO!#v\1R!#v\1]flp+01J!#v\~!#v\9O5Q13Q7AQ34O2g03@V!#40%!#6c$!#rQ%YQ77Q3^!#3<$fdO3S7H!$4$;h!$Rn1S7I!#3b~M!%'dd!%'Y$!$-}'!%'N:!%B/%YO2S7J!%'Y/!#3I~!#3I%HQ!ve~!ve'!#=0/!$x{:3Q6eO1S7KO2S7L!#dt&fQ5j!#d]K!#C;/5!$xH%5O2S7MO4!#dy-f1Q!#CSc7>Q4P!#dj9<O2!#db%S7N!#UUI!#CoD!t]ANQ4]Q!#eXm!#D6l!#Cu/U!#cA%77O2!#b{5!#7&Ti2`4__x5!s4$`Q!z&213!#c,$!#wf$!#to+!s<%7G!#Q3'!#uW$uf4!#D\&!#N,$!#x='6!sd02gO2Q58Q3OQ!#cc%RQ1Zf6f7O2S7O!#5=%8!t8&!#5@$!#D{A!#8PH`f0!#84/nfF!#E?3DfGfm!#EC,;!v_$!#8H~!#8H/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CS$c!s+$_Q!#PN-!#UR$6Q!#R?$6}Q!#R$+7!%wp6_!#tV;fQ5>Q1JQ1@O2S7PO1S7Q!#Z<%7P!&nx$!&n1%7PO4S7R!&nE/!s:%SQ!$j-&Q70Q71O4g03ABS7T!$HA07P!sO$JQ1@!''-$1kO4O2S7U!#V:&g03BS!$gP<bp!$gP%aQ6WO9Q1?Q!t|/7RQ!tZ/6@Q5OO4Q7T!$u|/7VO6Q7U!$Yi;!sx>!#Xr-dO!$WG&1\O2O4Q!s~+!uA$Wf0Q6>!u'$!$Y/$!s}>70Q1!$WV?6>!$k]0!t</f0i2d2S!z@%d!s+%!v7E7!sj$!wf/7U!#Yv+p+01[Q1v!$T,-!#k61|!ww%!#jv&!$LA-aQ3d!#;ajf>!$K,$7W!%WQ7!#;k26fQ!%5OD!$A5$!$1'F!#H99!%1BJiQ4]!#hP-!#:XC!%4FYl!#XZ/!#:tET!tX[!%R&BO!#v[21aO1O3S7X!#Y-'!#ydE!w#/!#{#\!#L5'lO3S7!%U9&!#<rAZQ4]Q!t|+!#x^eB!%QZ;Q14!#bc$[!#FZ$f!#`h+12f5!&+:$1O2S7\!#<k%Y!%-&$2f8Q16f3!&tj%Q6!&s5,1Qf5f6O2S7]!#8p%]!sM&!#<<]!%R3,hQ3s!#n7/k!%P//f5fW!#yC$i!#<C4]!#;Y,!#Z`y!u}+x!$6S$7^!u|&^!u|&!#;N8~!#4{~!#4{+Q7W!$61\!$LM;7YO7S7_!|A+7_!$5{G!%M_$6f0!y]'!%LI%6f1!yH3!$6,%}!#SK,e!#Zc/!xH~!xH4}!xH&`!xH&`!xH@!s]'!'3^$!sY%!'3j&zO!$T\~!$T\5Q!#:U9g00P=S7a!s1&f!s-%QG!#XZ'bQ49O3Q4;!#OHO!$53&3!#O8,!s2-S7c!sA01Q!%I0F!#92E!#8pA51Q5o!#N>I!#8XE!$U6E]Q!%[,'!#7x&!#7tL!w{,6v!$]Z+!':>'!$U'$4u!#78%z!#6i;!#6]1!#dA-!$Rw$!'+o&!#6>$]!#6>$!$zz$!#ix~!#ix/!|=,!|t&d!|t&d!uQ&!|t;!'<G98Q2eO1S7!s'$fO2S7g!}'F!$j3$7fO2!$j0+7!$j0+7!$j0+7!%xA%!$j,/7!$j,3!$j&/!se,!wP$8!~Bo7hf@Q3zO1!#86u!#BXQ2<!$:5-7!|Vi!t//7e!t/0!#9kQ!'4&$!#9k-!y1'!#9k/!'3a'fR!#9h/^!z|-!{x~i2e!$m_%!%jf$ei2f!s7&!t\%f!|B-9!|B&i!|B&i!uI&!|B826Q28Q2@O!$HQ~!$HQ6!#E_+!$W98!#}o$!#8d&!zm]57O7S7j!#K0Y6l!$^{:4O6!{4,g01V^S7k!sj87j!sj;5O6S7l!#8Z$!#8XK!#IB7!#A|,!%@u%2Q7[f3O!'=N&7[Q16f2!sE&!$7^5!#8f0!#H9,v!$BU/!%XG,Pp+01a!#8i~!#8i5!&^D%!#Bb$A!{P&m!{P&m!ut-!$QQ$7mQ!'M+06X!$rW%!#7i$iO!%'~%!|'7g03D7S7n!#9C$!%'2'!$$8$8!$79-2!$3W-o!%''27o!$21,!%-b'!$3b4x!#cN%!$47,!wc+W!s2'!}[$7n!up&pg01XaS7q!tn3!#qB-dO3S7r!#nr%s!%+~$7t!tt4t!$2,/!tw?{!tw3S7u!tz/!%+86!%Ty%=!tE&!$^B-<!#<z'!%+8-hO6!s[+!$>m$!s^3!xZ%3^Q!uS$fa!$3n1!wi&O!$3nkg01P?S7v!$&o-!xr$!'Yl$@Q1Y!ys$O1S7w!s9'!$'B,!#h&&5!sg2O2Q3bO2!x^'g01P`S7x!sL0Q1sQ3yg01QGO2Q7JeS7y!{>%3cQ16Q3b!sq&g01QmS7zg01RIS7{!t:2S7|eQ7|Q7v!%%[/3!#wU%Q!u/+6N!u$0!${K%O2Q6P!ty,Q7x!s@%Q!t\'!wD%6P!ws%6P!s\'7zQ7{!tA05!tA&S7}eQ7}f0Q3kQ3jf8f0f!$L^&!#B/$w!yl$0f9!#@a%tf3!sR&=!sR35!$:J$0Q7WQ5cf6!sN&B!sN4`!sz&C!sz%5]f9!sR&G!sR36K!sR&H!sR%6Hf<!sR&L!tz4!'`G$0fM!#B]&!#Yj2!$kG9!#4\$cf3Q4k!#M6$!#uu/3Q50!$MwF!#9y9!#`F@3!$8a/!sSA6S!#r|0!#v@$;O2S7~O3S80!#a4K!t5@80!tb$S!#N^I!#=T97!#D{A6r!%nd/!t6/Y!#_TW!#_N9!#5R'!#UP$f!$CB&!'V8%Q13Q73!$:X$2f5!#O%%!#=?$7!#O'F!#=I0g00`[S81!%nx4!$N7+fRfUp+02O!$::5Zi2g2z!&1q$g!#<},Y!s8-!#=C$G!s8-!#=a$F!s8-!#>3-gQ81ei2h2H!&1W$hi2i2H!$w|$ii2j2H!#FF$ji2k2H!#Fc$k!s+$!#tC%!sr-!#Gpal4AZ__!s4$l!}q&lQ7!&#U$!#</&7s!$IR$8!%Ag382!$Kw+!#5/$u!#=<4!#?3&ONi2m3S2!#v]$mi2n1U!s1$n!s+%Q4dQ68Q6;!zK$7Q!%Hz/!%I'1M!ye'!%FE'GQ!'w$%f3O2S83O!'lz&2O2S84!#A++!%fu9B!&]]/3UO3S85Q12Q!&`I$!&-^$26Q!&Nu,Q83O1!v1$2O!%5T$!%qM'!s@0!{0$!vm'Sf1!%kd$Q16f!$L8$!%Ik$3XO2S8!$Ba%!$O{,!sE&2[Q83!|2%S87Q5=!#F6$!sl&!wT%7Q1[!tI$!%NL'!s$1!xM$5!s-&!%g^,i2o1g!s3$op,1gQ!%M<5!w75HQ!vt'!vFD1CO1S88!vI9!sC%9!vL-S8:!vO4!%`e$f4Q!v@@1Cf0O2S8;O2S8<!%mS$8=!sc,!vF&<Q5x!vA&S8>!vDI!#{#$!%OI+!v/76>!y}C70!y}4!vZ3!us6!yX$6f3!us18=!s?-!u<Bfj!u1$!u$5?!u$C!%H3%!u$'6A!sW%6B!u$<kO1f2!#8%'R!s9&Q6`!tg%S8?!x+3kO1Q!wz%@!{?%!se,!ww%@!ww,!u^9p,1kQ4d!uO,!%K$'aO2S8A!u\C!$#&-!&tw3dQ1NfjO2O3S8B!sn&!%Ju$j!%Ju&8CQ!%5g%!{c188p!&Zs,8D!s@-9!s@0EO2S8F!vf0j!'e3%!#lk$R!s9&!%#b%j!%/`$!vo%G!vo3jO1Q5uO2S8H!vo%!sn,!vo%H!vo3S8IO2S8JO2S8KO2S8L!%nI$`Q4dQ8BQ8Lff!s1$CQ8KfbQ4dQ3qQ8!$B>$!s?$FQ8IQ5;Q8DQ8EfGO3Q4zQ1FQ8A!wY$2Q!xf95zO2S8M!xf9M!tu3!x\$W!#?2+12Q7\!#:E$f3!u\%R!#wG$O!#bl&8N!sF&!#:\%R!&8e$O2Q13f3!#8m$O!#I7%8O!sR&4!tY%R!sG%!sr'g03EMf2!sg$3f1!&9K/!s-%0i2p1p!tt$!s+%\i2q1n!s1$q!u,,8NpB1!sI$112\!s+$qf0!$DR&!#Ki'!'#6,S8P!s?-7B!#hl$!%/j6!#]H9!#]<[3hQ7EQ!$OU1!#sp0!#X1qS8Q!u=w!$O4~!$O4t6UO!$NW{6V!#Gn7!#Gt<!$N@5KO!$N@1K!$N@1V!&R`$C!$N@4!yErO5O!#Gm$!$qD%!|U$!#ZZ-RQ!|K/O!#Um$89!#J,-1kQ!z3yQ!&MM%!ujs!%ap$4Q1\!#[;$6EQ1Yf`!#[;2r!#[;B!uQ_!yu/!s%+!$LO:43Q7KO1S8R!w[$!sD%7L!%22%!#|/$!sb88R!sU+!%3#'4{Q!&g`&!#|i1!#|k:Bf2!$M&%6O2!&fm,7M!#V\37!sO&7O2O4!$}^c!$4f%!#Uy$!$}a$cO2S8SQ!#Uy$T!#U'J!#W[?n!vH$TQ8S!$Z|%!$hM,8S!tG'2O2S8UO3!sM$!#VK`!#VH@!$lZ,!%FE16[O3Q4!tR$TO3S8V!$le'!%#l+!$;^C]!t008V!um%6o!#vX7!wzWUQ4PQ8S!wam!wV&[!uq$S8W!wa,!u:&U!%I;/!&JA'!#9kCm!u_a!z[$7~!t<4W!xzO6U!wyG!$b`+5!wn/!yvc!$V}'8W!yi$O3S8X!ykfX!yk6!$T[0!#=0Y`i2r4__x6!s4$ri2s4__x7!s4$sQ!#6R7!#7v$7?O!#o9'Z!$>O$!#UX$!s6&7!s6%O!#R{1R!#Fz$!sP$YO2Q7OO2S8Y!$U?$!#PO'!#H?%Yf6O!#oT-3Q1Y!++E$!#pY%f7!#rH&f8Q1Rf:!%O\16!sR&4!&\}$!s0$!+&;&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&:!t:+;f<!sN%S8Z!u0%!sl,!u0%Z!t5%!u0&O!$VlJ!#A&B!#j8$r!s+$s!$V~1!$Vx,!#l:/2O3!#Nd%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#AL$>!yF$!#ALw!s+$!#ae%Q12Q!#P381!#uu3aO3S8!'8h%5y!w9%\!$[\-!#PS+\!#N\$!w:,e!t7C8[!&+^+O2S8]!#QT8]!#O]2e!u8K!$Sj28A!&,{0O2S8^!tC9^!tC6G!#F^,`O6Q8Ie!#>Q$!s$/!}p$8!s+$0Q4dQ1cQ6:fCQ4dQ62Q69Q1sQ1FQ61O2fd!s['i2t2E!#MZ$t!s6%u4SPAN!s8$ui2v2K!#FS$v!s+%i2w5NOGRP!s5$w!t<$N!s+$w!&dA&11100001!&dr-x2F!yD%xi2y3MP!&eM$yi2z3GS!#|-$z!&e%11!&e%2f0O1Q2vQ12Q2tQ2uQ!&W&$!s1$!%-e1UO3Q1YfR!&By=VO3!#EjN!#E^8]Q5h!#O82!#Dk2{Q7aQ1@Q7bQ4:!$jeP50!$Az17c!$BD0!#D@B54!#=,C!&dZ`52Q51!'#F&?O!&dRJ!$i+,7l!#:dY!#Ph1!|P$=!$g8$!$B#$3!$,;$4u!#qe9!#6q<@f0!&R;P6>!&R1B!#7I-A!#QU-CfUf=!%,g/i2{!$8T%!u}%{i2|!s7&!&>,$|i2}!s7&!%bC$}i2~!s7&!}c%~!s=&30!s=&6pB213!#oX$|i31!s=&!t@$3!#r7${i32!s=%7!sN$32i33!s7&!sH$3!$bZ$Ni343E6!s3$34!}kG!sD-2!~z$!s'$i353S!tJ%35i365GSC4!t_%6i373P!#sq$37i383K32!s3$8i393KAI!s3$9i3:3TB!sM%:!&W5Y!'yxEe!s/$mi3;3UND!un$;!unC!sL$5!sL+1!sL9i3<4SMO!sz%<!sTE=3S16!sS$=!sSC!s+$ui3>3B!sY&>!u&Ci3?2B!s2$3?!sRE@2Hk!sR$@!sREA2Hr!sR$A!vVG21!uS7!&v'$!sL%!#9a<!t@'B4AVAI!tB$Bi3C2!s2&C!tzED3Hgh!sS$D!t{H6!t{eE3ML!w>%E!xrEF3SC!vk%F!t$EG2FB!sR$G!t#EH2L!vC%H!sREI3FR!tS%I!sSEJ3AV!sS%J!sSEK3MSL!sS$K!sS=i3L2FG!~V$L!s+'012!#4O$!#A?$2!$=v$?!$q;1!+j]&!+js,!s9%Q!+lm/sQ1f!s=1!#ql'!s;-!su-7q!#4-Q!sh'!&d8A1!$\H$i3M3Heq!ub$M!ub/n10112W!#6Y$12001!'9T$pB2!v$$212W!sV%i3N3GSC!vy$N!{mEO4!#75$013O!sT?2120i3P2FA!tk$Pi3Q<CEIL_RANGE!$'Y$3Qo").
Qed.
End FASTFACTS.
End WithCeiling0.
