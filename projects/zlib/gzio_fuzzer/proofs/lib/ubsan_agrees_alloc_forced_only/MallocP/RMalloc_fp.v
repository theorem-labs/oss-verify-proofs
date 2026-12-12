(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMalloc_fp.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$uGI47Corelib4Init9Datatypes4prod00!sF,7Numbers7BinNums1N!sD@Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t&i!s}&7CeilWinAceil_window_holds!t6y;!t6-!wH25Logic2eq00C!wb;3fstC56Stdlib6ZArith6BinInt1Z3add!s`=sndK!w{?2!sD=8positive03C!u&78eq_ind_rC!xfu3wr8!s}v4aadd!uhG1!w5<6shiftr!skG!vz-!xY21C:!uRh7!uM%P:R!s/%_fp<WithCeiling08wr8_comm!x/86eq_sym!yp=mul!wKwconc!s~v:get_strideC4!uI&9micromega;ZifyClasses7rew_iff!up<4of_N!skB5mkrel!vw87iff!vx74Znat3N2Z7inj!tO7!sG+9is_nonneg!tr<2le!~8@!{%=>pow_po!t0F!#3|=p!#4x94True00!s_<:pow!tG'!w#59SatDivModCZ_div!sP&!txC3div!t\83and!#6W3!sA&not!#;T;:comparison!uB>7!sL%eK!sm;4list02I!u_5:ZM!yk,!s|$!{k$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!{@@3!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!w@8!sI22!sIE!zpE3Op2!y[?!v=$!sF=6option!tZ8!v?37!wj<8B!sJ&!sH6!{_-CZ!sT$Checker_sou!xG?bool00K!sFA1!t@A=!t@0C!{7<4f!yz5!#7+$5False!z^8!#<[-;!#=H%_rev!u%=prod01!#@Avwr32!#C:~!#C:,=rregion_facts!uCv6r_base!#F`<modulo!tHv;round_up_pg!t,v5r_len!t#j3Lib7!wZ&=!sD%c!s4%!#O#8or!#R}-!s@/ex00I45stdpp9bitvector;definitions2bv!}@/!#T$52!uLn3Mem5wr_at!s{n5Image5psegs!#C,<sub!u?r8bytes!uBm!ya&9!s,%Rep2b8C!x'@;bv_unsigned!tSq@F_m!sB%enframe3rdv!t1q:!s,%Tree3mem!t'|8pans_!t0t!wm,<conc_!#68$'!z?<Amul!#Jq1!#9n4!#KJ/mod!sW1!#>pH3!#Sw;ind!tm<?mul_add_distr_l!#K?<mul_1!#Ypk!#:12Rep5rmrep!t-};!#;+%s_wf!t4}9!u<$_ctx!t2}=!t2%globals!vP~!t6%area!t4~<!uD&roup!t5~!t5&shadow!#g^u7cellval!#g_k!t'/9cell_read!t'v!#]\$!v6$K!v6~1!#7/p=!#:I'free9wr_at_sub!#NAD5!sIE4!#MSE5!#7>H5!{9}Br!ul%!#?w$exi!#kz=7div_mo!#8X<=mod_pos_bou!#l0-!#]==!#h<8!#_u$!x\k3Lib9LiaTuning9zify_doneK!#P4?!#Z//!#Tg>3Pol!#Te?!sG$3!xYD!#\U%5!sOK7!ywF6!#SP;3nat!#qs=6length!#N,<to_nat!#>o79False_i!xq4!#Jy+1!#B0w_fp;grp_hdr_cov!#7Hu4ghd!#MI4!#Y040C3!#HL$4base6lookupI!s:'gma!s'%!#87w4aptr!tN'9decidable;prod_eq_dec!#J:&7n!#Nr$1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!v2$;gmap_!vP%!v<v8s!#>e%!#^<C!#Z1v:s_reserv!#N4k!#@57ef!t5+!$$mv!#G'$!#@4xs!#L}%!#\2v;ranges_free!#4/wRep5lr_lo!#4%varea!w:x7s!#Hn$!u'v5rkind!u+x6r_kindK!u'|3!#x\<mod_divid!#bn=!sF%!#oS';setoid_ring<Ring_polynom!#D]%!#gr+!sP/:!s|%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL4!sPL3C!sPD>mk_monpol_l!#EZ>3opp!sC=eqb!#F<<quotrem!wXE3Mon00!sNFPol!w~:!sN2eq!sLE:norm!wy%!#H/@neg!#H/$!sM+5omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#DzE!{v=6of!#D;6Peano2l!#f/n3Mem3mrd!syr2w!#tS+5Lists4List9nth_error!#FG73a!#y;9!#Op17!vW34Znat5Nat2Z6inj_!$-04!sH-!$/{,!t85!$1Q1a!|'5!sp-8inj_succI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#JS>3app!w`r<!#jH&_!t&m!#UT7;!t7,!#LD88!#wo$fl!wMB6!wM$2!sLB3inj!sI68ZifyInst7Inj_Z_Z!uiq;!s,%Kit_A:b8_of_byte!#xr~!#xr,:rrdv!sd%!x8r!s,%Facts_A9mf_activ!t4~_A;fact!t6q!#?j/stri!#Lnv;m_sizeclas!#H1v<get_meta_re!$@}v4opt!$HIv5m_memI!yGp!#W<+7slot_ok!$O8r!t0,>free_!t5$addr!{`~A8mf_gmeta!t3~A:!|m$!t5$!#Mbvmeta!wSzRep9!{g$slot!zhv7m_avail!t%yfree!#m7wm_last_idx!t+yfreeabl!#72v8m_maplen!#Pzu!#b/$!$K|<7testbit!#;w~9sstart_of!#7WvUNIT!xawsize_!#:en!#6R4lowbit_!wIy!#ET+ast;!t9&pow2!xz<4land!xw~A=mf!|V$_clea!#Lb82or!#dGw2IB!uPq<!s,%Blocks5block!#OI62In!tF~8blk!#8Vn!t2<!#>2t!u>6iz!#kp'!#jB%;from_!s2%!#O|;2i!$ec>N!#}ks!{907mf_hdr0C;!t2h!#LQB9FASTFACTSAr!#G0-_st2!|Dv;m_set!#>N$K!#5\y!#F:'!#:C<Dmul_le_mono!$9-&!$7m<Bdiv_lt_upper!#]`%!v9u7s!}/$s!ys~AAmf!t3%_complete!#:%z7az!yb$!#aP<add!wI+r".
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g ref_reserved).

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x2d000 <= b) /\ (b + n <= 0x2d000 \/ 0x60000 <= b).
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
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "##fpp%1p%2p'2g0000g000PS1!s-$nS11O2S12Q12Q11Q11g001LS13g002hp,4CE__O1g004P!s4/62S14Q!sk$6LS15Q10Q11f5O3Q!s3+4O3O3Q14!s|%6iS16g007FS17!sU,g007cS18g008AS19O1O2Q!sG+6O3S1:!sL$8fS1;Q!tg$9DS1<g00:[S1=f7Q!sd$<3S1>Q!sg$1S1?O2S1@g00<XS1Af5!sJ%=8S1BQ!s%&!sS'!s$%S1CO2S1DQ1<f6f4Q1<Q!t&&!sS$!s}&EO2S1FQ!sx&Q!ss,!sI'O1S1GO1S1HO1S1IO2S1J!sr0!uW$S1K!sj,!sU$LO2S1MQ1<f7f5f3O3S1NO3S1OO3S1PO3S1QO3Q1!vm%3f0!sz&8Q!u`%RQ1Af6Q!u:%S!sC,!t~$T!sC&!t\$U!sC,!t\,V!sH&!tT$WQ1<f8f6!t['!x5$!s$%S1XO3i201mpB0120Q!wX$!sx$FQ!u_$!vZ%!u+$Y!u#-!sI$RQ1Sf0O3Q1XO3!sg4KQ!uv%!sg$!ur$Z!sg7!s/$TQ1Uf0!yu%!sr5f7f5!sp&!vh%[O3S1\!sr>!s/$VQ1W!s{%!s}0g00=]S1]!s_'@Q!y;$!uh+!u0'\!vC&2Q1Zg00>7S1^f6f7f4f5f3g00?g!{;$!|+'7O3S1_!s6,!{Q$`f1O4Q1]!}B$6Q16p,1B!x$$g00@CS1ap,6stridep,1kO2S1bO2S1cO2!|w%p,2P0Q1cO3S1deS1eQ1d!sv%g00@`p,3st2p,!s\%f!s\,1BQ1fO3S1geS1hQ1g!s[+B8S1ip,2mr!}Q%!sV%!tS&Q!sA,3S1jeS1kQ1jg00CV!sP$!uf-:O3S1l!s6,9O3S1m!#3#,D=S1nQ1lO1S1oQ1nQ1mO1S1pO3S1qg00D[S1r!sc%!t&%O1!sL$4Q11O1!s?$0g00E@!s9%Q1nf!s>$nf0O1!t6&0f1f0O3g00E]!s1$2O3i211y!xZ$1i221x!s1$2S1sQ1lQ1o!wT'oO2S1tQ1mQ1p!s:'pO2S1uO<f4O4S1vQ!tv$F>!u[,;O3S1wO1S1xg00FaS1yg00G=S1z!u2$w!}6%{Q1xQ1{g00G[Q1E!}Q$>!s%-!#4V/|O2S1}g00HCS1~Q1z!~E%20Q1y!s4$|O2Q!s?$g00H_!sv$|O2S21O2pB1000S2!s/+3!s['!si$4g00I<S25g00IX!s`%f1!{p$000i232Ha!v=$3S26Q24Q25!sf&!t',pB1!sF$7g00J<!{+$bQ1aQ1Ip,3offO2O2S28!#4=$29!sf'8O2!tY'I!s1'g00JmQ!sR&!t--!u0$:p,2K0g00KJS2;!sW%!{z&2<Q1~p,1k!#7J&H!vZ$2S2=O2S2>Q2;Q2<Q2=g00KeS2?!yH'!#9m&AO3S2@!s6,BO3S2AO3O1f0!s`%f7Q1]g00L>g00Ld!va'O2Q20eO1S2BQ2!#<@+MES2Cg00MeS2Dg00NQS2Eg00O=S2F!sI%OfS2G!s1%POg00PnS2H!u'%Ig00QMS2J!sE%R6!s-&W!#7f&2KQ!sb$Q2HO2S2LO3!{I$S5S2MO2g00SaS2NQ2D!}]$2Og00TAS2P!s8$g00Ta!sx%U?Q11f2O2f!s4$]!|g$O4S2Qg00V;S2R!s8$g00VYS2Sg00W=S2T!s;'WhS2Ug00XGS2VQ2Vg00XgS2Wg00YGS2XQ!sQ&Q2UQ!sG$Q!sB%kS2Y!tO%ZVS2Z!s1%[9S2[!v_$9O2S2\g00[\S2!}-%!#:X'2^!u`$\?S2_Q!sV&B!sC+`O4g00\fS2aO7S2bg00]FS2cQ2V!u#$]hS2d!td7Q!t{9Q!tv$Q2\Q2_Q2`O4Q!t#%eO6O8g00^L!s\,WO2S2fg00^nf0f2!yD%_`S2gg00`@S2h!#6K$!s6%`f0f!yS$hO3dg00aL!uA$zf1O3O4S2ii244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!}c$7i284__x2!s4$8!zT%!{Y'6f0!vn,f!y6$j!sB%f1f2O3S2kg00akS2l!}6/!~D$7!s+$8f0!|8,GO3!s3,FO3f@O3S2mi297__arith!to$9i2:7__sat34!s7$:i2;2H0!tp$;i2<1H!s1$<!#7K$n20010!s#$12!s/&i2=1a!sb$=i2>!ss&2!s7$>i2?!s7&3!s7$?!t2'@5cstr0!s5$@i2A4cstr!s4$Ai2B3Hf!sA%Bi2C:heq_!#<Y%B212Ci2D5heq_B!s5$Di2E6heq_P!sY%EO7O6Q1YQ1^f6Q1Kf4Q1MQ1NQ!#<q%!#<B$!#;d%bH!#;d&mQ1l!#;J&Q1pQ1oO3Q!#;,?s!#9y&u!#:>&tO<Q1vQ1q!#9<$!s+'}Q23Q26Q27Q29Q!#6-%Q!#5T,!#;n'!#:N+AO3O!s81BO3O1O3!#5N&Q!#5/,Q2CQ2DQ2EQ2F!s5$J!s+$KQ2IO3Q2LO3Q2MO2Q!#4%'Q!#3y%Q2QQ!#3R%Q2S!}7V`!}7$\!}7&Q!~0&Q2eO8Q2fQ2i!|5%!|%%!{x%!{p%!{h5!#>O$Q2k!{>9!v$-G!v:4FO3O1f<O!y{%9!y{%!{%%!z|C!zw%!zl%!za/!zX%!zP%!zI%O!u=%C!z4%!z&%S2n!yW'`!t]+g00c3S2o!yR'_Q16!}B,7O3S2p!~I,O4S2qO3O3e!sp5Q1K!s@&!zz3!y~Y!#<O'2@Q16Q2A!tU-!#<B,!yr1O!yDOb!xr,!#7w\Z!yr'^O3!yq&O6!yhP!#69+Q16f2!u]/Q!#6><Q2m!yW~B!yU5!wW,1:!y8+Q!x}%O1e!sE9!y&%O1e!#5?$Q!#5?%Ff4Q1JQ1OQ!zR7Q!zM22p!#A]$4S2r!z;<F!z;~!z;$E!z6~!z6_!#@k$!tl%!z>iE!z9~!z9or!z9AF!z90!#Z?+!#T:$P!#T`$!zM$@f4!s:%!zML?!zM%s!zM<@!zM~!zM$?!zM~!zMe?!zMn?!zM~!zMos!zMA@!zM0!#\A%f6f4g00cSS2t!#`S&O3Q!s3%Q1[!y\$i2F2H!#Hd$Fi2G2Hf!s2$Gi2H<CEIL_RANGE__!tl$Hi2I2st!sH$Ii2J1w!s1$Ji2K1v!s1$Ki2L1q!s1$Li2M1p!s1$Mo").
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
  bytes_at psegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= alloc_ceiling
  /\ (G + 40 <= 0x10000 \/ 0x2d000 <= G) /\ (G + 40 <= 0x2d000 \/ 0x60000 <= G)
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
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x2d000 \/ 0x60000 <= r_base r).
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
    wr_at psegs m1 (P0 - 4) stride
    /\ bytes_at psegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x2d000 <= r_base r).
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#,Bcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g002hp,4CE__O1g004P!s4/dkp,2stp,2m1g006LS10g000PS11g000nS12p,1bO3S13p,1rp,2MRp,2HrO6g00KJS14g00FaS15g007cS16g00=8S17Q!s%Cg008AS18O1O1S19O1S1:O1S1;!s7%<!s,%=O1!s$%S1>O1S1?g00f`S1@p,1rO1O2S1AQ!tT$62S1BQ12g00h:S1CQ!sJ'Q1?O2S1Dg00G=S1EO3S1FQ14Q!u'$6iS1G!sR+g00hZS1Hg00j9S1I!t4&1S1JO2S1Kg00kRS1L!ve+O2S1M!tO%HCS1NQ1EQ!sR%Og00m3S1PQ15Q1KQ16!uw1>!uP'O1S1QO2!sM$6Q!vXI<3S1R!s4$RQ!s/&!vg&S!s},!s$9S1T!ue+O2O2S1UpB1000S1VQ1OQ!u#,T!tcO!s%4R!ta+WO1S1X!tfEY!tf0!tc'ZO2S1[O2S1\O2S1]O2!x&$AQ1]g00mMS1^g00mgS1_g00nJS1`Q!y`%aO1S1bQ1bQ1^Q!s/34g00nhS1cg010=S1d!{m&11TS1ep,2P0!up$!zW$fO2S1gp,6strideO4S1h!si$121S1iQ!sd&Q1gg00MES1jQ1bg013IS1kQ1EO1Q!s9$Q1kg014dS1lQ1af!wD$m!sC-Q!s>%!yl$n!s>50O2S1o!zd$SaS1pQ1bO1S1qO3S1rO3S1sO3O3O4!v?$!{r%15NS1tg0171S1ug018NS1vp,1o!~Z$g00c3S1wQ11Q12Q13Q1GQ1Gg007FS1x!s=%!~b'y!sC$6Q1;O1S1zg00@CS1{!v5+p,3idxO2S1|!yo%}g00RWS1~!x|-20O2S21O4S22O5S23Q1mO3!u$+Q1tQ1uQ!tq-Q!tl3}Q1~!yx$!sw&4O2S25O4S26O5S27Q1n!swP2!{I%8!~'$28O4S29O5S2:Q1o!so-p,1BQ!#31,Q1yO2O3S2;!zN'4!|<$G!yR$!yB,2Q1KO2S2<!sG$MQ1UO2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2O2O2i202x1pB0120O2i212x2!s4$1O2i222x3!s4$2S2CO2S2Df0!{y%!t3$FQ1\Q!s:%!s1$!tG&[!s:&!s1$14Q1VQ1Z!s:&VQ1Zg01:0!#50%!#8h%1b!#8F%HrO5Q2;g01;U!x_2g00=]S2E!vp$G!uw$1BQ1zO2Q1|O2S2FO2!va'2P0Q2FO3S2GeS2HQ2GQ!s_$g00@`!tB+O2S2I!s[,1BQ2IO3S2JeS2KQ2J!sZ+B8S2Lp,2mrO1!sV,!tl&Q!sA,3S2MeS2NQ2Mg01<@S2OQ1yQ1zp,2B0O3S2!#5K$E!u,$S2Q!s4'C!sM%O2S2RO2S2S!#4D%2TQ2O!#9X12U!s\'!#4t'!s7'?!s1,DO2S2V!sm%!ss'WQ2O!u,,!t=%X!sW%!y^/!te-!sT3YO2S2Z!s|1[!wW$pg00MeS2\O1g00TAS2]Q!s3&U?S2^Q12f!{_$_g00V;S2`Q12!sE$VYS2ag00W=S2b!s;'WhS2cg00XGS2dQ2dg00XgS2eg00YGS2fQ!sQ&Q2cQ!sG$Q!sB%kS2g!wz%[\S2h!ti$!u0$ig01=1S2jg00[9S2k!sA$8O2S2lO4g00\fS2mO7g00]FS2nQ2dO1Q!t79Q!t2$Q!t,&EO2S2oQ2jQ2lO4Q2mO7S2pO8g00^L!se,eO2S2qg00^nf0f2Q2Eg00_`S2rg00`@S2sO2S2tQ1BQ!s9%`f0f2O2Q2sO3dg00aL!t=%f1O3O4S2ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__!~K&6!sr$5Q1zf0!yK'!wf%v!xL+126f0!};/S16O2i277__arith!s~$7i287__sat17!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;:heq_!t$&B212;i2<5heq_B!s5$<i2=6heq_P0!s6$=Q!}|&!}N%NQ2MQ2PQ2TQ2UQ2WQ2XQ!zG'!z5$Q!z=&Q2_Q!z%&Q2a!x;9pQ!x]+pO8Q2qQ2u!vr%!vf%!v]%!vU1Ef0O2S2wQ!vN53idxp,3IDXO2!v@%!v5%!v&%!uw%!ui%!u`%!uV%O4!}''|O2g01=XS2x!t<$!#;?+Q1G!t,%!#9?+O2!t`'G!s%$!#3L&y!xE%JO2i2>1z!u3$>p,4SPAN!sO$|!t#1!#:7+!se${g01>4!#7#1!sL+3O6!tA&2yQ2{!t7&Q!t~%2z!t`,2!#=a$|f0!tx%JO!#9S$>!yn-g01>]!#4,+1!t&/!sc$!#4I,!sj',2MRg01?>!#9<'4RN!#9C'2m1O4S2|!#Ap$@^!#9a-O2S2}!s?%BD!s]53S2~!sD%Ch!sD,m1O2S30!s?%EP!s]731!sD%G6!s=-2S32g01H]!s:13O2S34O2S35O2S36O2S37!#;f$2}Q37Q14Q2~Q36!s:&!s1$14Q30Q35!s:%!s1%14Q31Q34!s:&!s1$14Q32Q33!s:&2Q33f0Q!#Mn'H!s'$k!#CB%c!#E$+!#9Y'JO4S38!x2$2!tX$vQ1Nf!s?$!wF$Bg01JDg01Kag01M>!#@z%3O2f2!zx$N\f1O1!#@`%!#F2,!#@a+f3O2!#EJ'f2O1Q1q!#D~'!|k$!t8$Nf2!z1$=O1S39!#@>$!#9q-i2?1v!}-$?i2@1o!s1$@S3:O!u/$38Q3:!u}&8Q3:g01P9S3;!x}&!uq7Q!#HK,f1!#3yK!s%/jQ2\g00NQS3<g00O=S3=!#:/$OfS3>!s1%POS3?Q!s%-g00PnS3@O1O1S3AO1S3BO1S3CO1S3DO2S3EQ!sn'QMS3F!s1%R6S3G!tE$~!}v'3HQ!t4$Q3CO2S3IO3!s_%!s<'?Q!t4$2S3J!s9'@O2S3KO3S3LO3O3g00S5S3MO!#6K'O3Q!#=d+TaS3N!s^$!s+$!#=p$!{4$Of2g00U]S3PQ12O1O4S3Qf1!sO0!{X$Rf3Q!sJ-SO4S3T!#7MC!#<y?oQ2jg01Q_S3U!s7$!#=v$R!v5+V!s9'9O2S3WO3S3X!#=D&3Y!#8P+!tKW!t#%7!t:+Zg00\?S3[g00ZVS3\!sL$l!sO'SO2S3]O3S3^!tP&!tMa!#?m$?O2S3_!#?m03`!t$aiQ2jQ3V!su+a!suao!su$]!uk4!s[@l!xH%RBS3b!z5$\!s+-ZQ2iO3S3cQ3XO3S3d!v+'fO2S3eO3S3f!t=&O8!s$'!#=x@i2A4__!#Lt%Ai2B4__!#Lt%Bi2C4__x4!s4$Ci2D4__x!s^%DQ!~h3!#=d${f2f3O2S3gO2S3h!#JZ$f2Q1Gf1f5O2O3!sP$?!#5I$5Q1z!|2%i!#5`%8O2S3jQ15f5Q1e!#=}$f6!#Le%{f7f8O2O2S3k!uj$!#5w0!s+8126!s+$A!s+$B!s+$C!s+$Df0Q1y!#@O&!#>9'1B!#7_+SfTfb!#D8$!#LA$:!#@pL!uG$!#6j'gO2e!#6_W!#6b%Q3<!#5/&IQ3LO3Q!#4`0S3l!#D2'!#4^-3Of!#4:&6O2S3mO4f1Q!#42$n!#42`lQ3[!zW'W!~K'WO2S3oO3!|R+p!|R`!~@%3W!su+q!~@gZ!su+r!tla!}R/o!}R$!s4'U!s+$ZQ3VO3S3sQ3ZO3S3tO3!~r0S3u!~uI!s|&!~p42l!~p&vQ3sO3S3wQ!~e%x!t@$!t;$!wh'!#7&$y!~~2!~|A!~t%!~l%!~d%!~\%i2E4__x!sF%!#WI$!s%2!~V$0Q1Gf3!~V%S3z!~Y&4O2S3{!~\&3O2S3|!#II'f8!~J&GQ1{f4!~{%}!sY%~O2f7O2S40!sU'!#3#&4!#I}$41Q1{f5!{P$42O2S43!#5q$4!so$Q1G!#3G$S45!#3@?!#3:=!s+$Ef0Q1yQ1J!~?+!#3L5!#3A+fQ!#3>SG!#By-O!#^&$eO:Q1hf1!um&2y!#[N$46!uZ&7Q1E!#CJ[!#3f,!#A\$BO2S48!s:1AO2S49Q3KO3S4:!#42'!sf2E!#4N6O3S4;!#4P8!s+%Rf4!#A[+f2!s2-1!#4n%3O2S4<O4S4=!#AsdQ3s!}:'4>!#4Qe!#5U%:O2S4?!t$+@!t$C!#4/hvQ!#3`'!#6$'4A!t$D!#7A'g01ReS4B!vj\x!#@r'!t|@xg01SIS4C!tv,!#@7L!#49:Q!{53!#?o&1f!~a$DO2S4E!#4%%5O2S4FQ!#3w-3!#3B%GQ3~O!#;l$4H!#?t%4O2S4I!#Nf'!#3w+5!s[&JQ1{f6!#4D$KO2S4L!}C&!{c$NQ4M!#@?$!#@5b!#Nr+!#3p1Q1yfTfc!#3o%R!#@4Sp,4HDR0!#QC%!#Qu7Q4!uU$N!#pE,E!#Qz%S4OO4S4P!v@-E!uo%1EQ!#Qz$S4Q!#QV$4PQ4Q!#QV$!s1%!#QQ5!#5J+Q!#s3-!#oL'4RO2S4SQ4Rf5!#^`f!zl@bQ!#@t%eO3S4T!{O$!s:'!#HE$!t]%UO3S4!#JS&!#_5Hef0!y>$!s0%4R!y9&!#_8%2P0O1!x1M!#8BN!v&2!#Qa-!wr$Wf1!#6x+!#6dB!#4k-!#4TD4VQ4U!#?y-4TQ3Z!#DX'!~]I!~B-zf!#lx&GQ1ef1!ve$!s'%!s8'1f!#ZD$!}6-!|v+!#fi/2P0!#fn%3!w>MO:!#\@-!zT$O4g01T!#rK,!s?'f0!wlI!wf3!wQ%!zoI!#72$4U!zHB!}_&4RO2f0!udM!u6Gg01U]S4X!#pU14Yg00KeS4Z!#y2&zQ1EO3S4[O1S4\!#sg21GQ1{Q1zg00JmS4]!su3^O2Q2YO2O3!xE%S4_g01V>S4`!sQ/!#n1$L>S4ag01VeO2S4b!#4J%!so%ceS4d!#`H$2ZQ1NQ2Y!s@$O2S4eg01WKS4fg01WgS4g!tT3heQ4hQ4X!#t]0Q!u[,?!u[&iO1!s9'!sP+!uX%?Q4]!#uD14jO2Q1D!uS,Q4`!sI/Q!u9,?O2e!u3&V!s:$D!s:$O2Q4fQ4g!t#3keQ4k!t~$!#jS%4lQ!wB'Q!$#k%{Q1z!tb$!sI'mO2Q2R!w1/n!t_$y!sO$!vZ'S!vZ$R!vZ+o!tP'!sm'peQ4pQ12!s%F!#b/$1YFS4q!#`Y3!s%>DO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O2S4|!t204!t|$}!s:'!#bU$1Z2S4~!tk$!#^2$g01ZSS50!sJ$!#bn$!#mf&Q18!s9'EO2S51O4S52O3S53!t1'yO2S54!#c-14wO2S55!s:1tO2S56!t[/Q!sm,rO2S57!sm,EQ3JO3!s$/!#Ha'g01[4S58!s1&]S59!tp$zO2S5:!#IE$5;!t60!#e,+?Q4{O1O2S5<!t;,!sJ'4|O3S5=!s=0!vI0Q!vD&HQ18Q51O4O3S5>Q4}!uv3vO2S5?!tR94uO2S5@!tM25>!sE'sO2S5A!tl5!v=2I!v=1!vA%M!zp$5B!#Lt84xO2S5C!s:&!tn,I!s/&48Q49O3O3S5D!sv+!sq3!sf,@Q5DO3S5E!sP&S5F!sS&!tO+!{[+!vt23H!vS0!ux'!y_/!um+5!s:66!sb67!sN53EO3S5G!y&$!yb8Q!y?+5!s8'!|R,!za'!tx-54!s/'5!u|,!sU2!x&-57Q48!wn<!vK'F!s/3!w26?Q5E!wY35B!#QG-!t12!#QR=!#A\,<O2f<!#QS,!#Qk1!sP-9O2S5Hf6!s5&:O2S5IO4!#_f$!s~48O2S5Jf5!su-3!sM'!s8%f7!sQ&;O2O4O4!#B~D!s=9g00]hS5K!#OSUiQ3[Q2o!#C8&6S5L!#D0IW!#ab,!#no$i!#S9&;O2O3Q!#aj,O8!#QpC!s=9!uJW3_!uJ2!#kmI!#p~'9!#5s$M!uW33_!sK-R!#L2,5NO1S5O!ul$!#pY+S!sm%P!u|f!wZKZ!wZ=7Q5N!t_%Q!tt+5NO2S5R!toN!#YOa!#h/-5MQ3W!tI+!v8Z!#GdB4C!#ep,5S!#Xl,\FS5T!ysV!u2+]O3S5UQ2j!#qg&TO2S5V!#Y,G!sX&YO2S5WQ2jQ5M!#Y3,!y<[!uU+Q!uPW!uB0QO2S5X!uBH5V!u7U!sv@P!}u0!#_3`_!tj0!tfaR!tfno!srP!#o:nW!#o:%!#nv2!~6ao!#c0/!zF`!#o~/wQ4UO3S5Y!#Vg'!zTK!|e%Y!zT-!s$=!#c+X!#p7$i2F4__x7!s4$Fi2G4__x8!s4$Gi2H4__x9!s4$Hi2I5__x10!s5$Ii2J!s5$!$?t$Ji2K!s5$!#}L$KQ1!#MpE4[g00akS5!$Ef%S5[!#q\%4!#Ob'f<O2S5\f6!#Q6-iQ!sY'!sV&9!#Qv'f<O2f:!sS-!sz15\f9!sC-!#Vw$3}O2!sK-f;f7!#~U$NQ1Ef9O2!$X9&Gf=f:O2!$X?+Yf=!#Zj+!sV&:!sV/>f;O!#4>$!s7$Tf>!sV/!tA$!#TC%5]!#g7%?O2Q5]Q!s6&!uw$!#gA+?!#t:-=f>O2!tP%f@!sL&Ef@O2S5^!tQ+!#gH+>!$$B'?f@!#TD$RO2S5_!#]9%!ts'YQ5_!#gHG!s+Y!#tyC!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q4mQ4jQ4^Q1D!#VW+2YQ2RQ1J!$%}8f3f6f9fcfdfefffnfrp,4SMODp,3B16!#i%%a!#i%$J!#\x$!vg02F!vR&`!vR5`O2O2ei2L2H!#]U$Li2M2H6!s2$Mi2N2H5!s2$Ni2O2H!}Z%Oi2P2H!}l%Pi2Q2H!$EH$Qi2R2H!#eI$Ri2S2H!#^W$Si2T1H!s1$T!s+$!#waC!u4'!#aD$!u%04S!u%$O7Q1^Q2]!$[k$5aQ5aQ14!$>f$\jS5bg01]IS5cQ1bf0O2g01]iQ4RO1S5dO3S5e!#km-4Sf0O4O2S5fi2U2bs!~o$US5gO2Q1^Q5aQ5g!#k;$5aQ5f!t9%Q5bQ!t/%1O2S5hQ5dO3!s}21O4S5i!$W,%!sX-3O2!sU74O4!uK%Q5eQ!s^$i2V3Ybs!yX$Vi2W3L!s3&Wf5!sx/Q1qO2S5j!s|6Q1qO4Q2x!sR$j!s+$bp-0f0g00I<S5kQ5Zi2X1nn0112X00020010000S5li2Y1e!v,$YQ4fQ5df1O6Q5Zg01^I!uN$O2S5m!xL'012V!s+$W!u;$a!uD&!tw0jQ1bf2f0O3S5n!u~8!sJ&3f1O3S5oO4Q!|v&V!uq&0!sx6!#pZ%5p!sy?2!sK&!v0-!si-3!sD&rO2!vE-Q5ZQ5l!v;112XS5s!v66Q!v&V6Q5nO3S5t!u0?7Q5oO3S5u!v+I5Q5pO3S5v!sz?6Q5!uf$w!v+87Q5rO3!v%5s!v%4!u~j:Q5tO3!u#?;Q5u!#L-$!uxE9Q5v!stA:Q5wO3O4g01^hS5xQ1bQ2Cf;Q!s1%1!$jp/Q1h!#x'2gQ!#wr1!s4+lQ1af=O2S5yO1Q!$i03Q23Q5yO3Q!$d?&!v=$0!s-&1f7!tP-!tGV<O2S5z!s>58O2S5{O1Q1r!#ZN%!ta2z!$g8,Q27Q5{O3Q2A!tr%!tt'f3Q12!#zI&!#f0$!$Zl%!#w''S5|g01_BS5}!$Ng&Q1eQ46f1O2O3S5~Q1^g0000S60!$h}$O2S61Q61!s?$1`fS62Q62!#7z'b@S63Q62O1g01bbS64Q61Q62g01c6S65g01cJS66g01dbQ11g01e@S67!#f'$eYS68O4S69g01f2Q11Q67g01fSS6:Q12Q68g01g1O6S6;Q62O4S6<g01gOS6=Q66Q69Q!s?+>f1g01ghS6?!$U3$1O6g01iDS6@Q62f0O2S6AO3S6B!vk'1Q1!u]&f1O3Q13O3S6C!vb'x!sA,S6D!vG&4O2S6!#~D%6EQ1GQ6D!w5$XO1S6FO2S6G!w^'i2Z2gh!wd$ZO2i2[1b!s3$[Q5Zf0!vs%Q!vn+!te%!tM+!t@+6O2S6H!t@&HQ!t,,!t#'!sl01BQ!wW&Q!wR'Q6<Q6>f2Q!v7-Q6A!yj,!u}-2!u}&!uz32O3S6I!t`&7O2S6J!t`&J!uz$IQ6F!tf'!th'!u\&!teB4!teG4!te:4O3S6K!te&9O2S6L!te&L!te$K!te0!tWA5!tW1!yJ$!{}$!t^65!t^:5O3S6M!t^&:O2S6N!t^&N!t^$M!t^-!v=%!t^=7!t^63!t^:8!t^:8O3S6O!t^&=O2S6P!t^&P!t^$O!t^/!s}59!s}:9O3S6Q!s}&>O2S6R!s}&R!s}$Q!s}+!u[+!s}/;!s}:<O3S6S!s}&AO2S6T!s}&T!s}$S!s}+p,2MRQ2|Q14!$^d%!t6$!$^o'1BQ2]Q60!#P'$O!#4M$if!vm&g01kDS6UO3S6V!sU$1g01lkS6W!wV'W!wV%11Q6WQ65!s/$7Q6:Q6WO4S6XQ6=!s:3Yf1g01nGS6Z!w}1W!#4%$[!ug&!#z}$@f1!#vP$!#7}&1C!s;&!$qo%E!v>,EQ1I!sU-!#J_$!sR&H!sB'1S6\O2Q!%+T/Q!$mU%1odQ6U!sZ'6\O3Q2sO3!xh'!#Me$i2\1rpB112\i2]3rid!s3$]S6!$x-$!v%$!s+&!vC7XQ6Yf3Q!ut52!zs%!sZ<2!sZ61O2S6^O3!$#W&1f5f3O3O1!#MY,@f5!ux+5!ux%_O2g021CS6`f3O!$/h,@f3!sR+3O!vj%6`!s]$!#QT7i2^2r!$3{$^i2_4rid!s4%_i2`2r1!s2$`i2a4rid!s4%aS6aQ14Q61g022aS6b!uj'b!~;,bQ65!#:W,bO4Q!#:h/bO4f1g024;!v01bf0!vd%^!vV$WQ!#4y+!vp5!|x,3O!wW2[O3S6c!yo-x!sP,S6dO2S6e!y{,6d!zK&!vV$0!w&%f!zt2!sK+!zp&!wx$g025VS6gg0271S6hf0O1g028KS6iO3S6jO1Q15Q6`f0!$+_%@!s0$6d!zS'!zY'012\!za,b2a!zb%bi2c1a!s1$cS6k!#68&B!v@0!u`%6j!s+$!uN2zO2Q!uB%!u?/z!u?&!tN9!t=$Z!s+$[S6lO2S6mO2S6nO2S6oQ5Zf1Q6VQ6o!t?$]Q6n!#;J%!s1$14Q6aQ6m!s:&!s1$14Q6kQ6l!s:&kQ6lf0fRfNfJ!x\US!x\6!uw,!x_2SO3S6p!#3Y-6p!v48p!v4=!toST!toOTO3S6q!to0q!to8q!to;!vs&!tlKV!tlOVO3S6r!tl0r!tl8r!tl5!t^JW!t^3^!#>:'6gQ6h!#7s$i!#8v/x!sb,S6s!tm0s!tm&\!tm0s!tm3!#?}/!tm?YO!#8;6!#@0-!tt%4!tt=ZO3S6t!tt0t!t^&HQ1If4!#7P%!t},t!t}4!t9/5!t9=[O3S6u!t90u!v/&_!t00u!t01!v,,!t0$7!t0=^O3S6v!t00v!uC/8!uC4v!t92!sz5_O3S6w!sz0w!sz/9!sz4w!sz/!u3&!sz1a!s@$!sw+!s>+bO3S6x!t+/<!t+4x!t+0!sj5cO3S6y!sj/=!sj4y!sj,!tn,!sj-eO3!sg/?!sg3!sO+f!sO+EO3g029f!$@n0!$Bd$!%62%O!$RY'yO2Q2T!#7w$!sE$!sv'iO3S6z!sR/6z!%4o0!sR,k!tJ&!#>z0!$E~I5L!$ET;5[!$ELB!|l+12Q2Y!ur$S6{g02:JQ1z!$^T,S6|!td%S6}Q6|Q6{!s5'~!x&%6}Q6~!#5z%}Q6~f1!#i8%O1Q1^!#Ga$!t7%!vv-{f0!uo%3S7!#qt$>S7!wf$!sX$71!xB&2Q70g008fS7!sn%{f1!s_$S73!s~+!su$!%B_&!$B>%1{f2!%Br'74O2O3i2d!#k?&B012dQ1pQ60g02:jS75!vr%!s-&O2S76!wA%!s-$1jQ!$po$j!u=$!%-7$p!sQ%!$5,%12O1g02;Tg02<CS77f0f1g02=2S78!u?$!$>Y$2=\S7!$>Y$8O2S7:g02>F!s6$!uM$;O3Q!sF&!$xK'7<O3S7=!si%Q7;!s/':Q7<O3O3S7>Q4fQ!%7O+2?!#Kz$E!#Za&Q!#t;%eg02?aS7?g02@>S7@g02@[S7Af1O:!#L[%60!tw%A<O!s,$d!v1&!uV$BL!tH$@g02C2S7B!t5:Q7?Q7@Q7AQ77f0Q7=O<Q!sSL>O<O4i2e3lm!%9+$e!%9f$O7i2f7fv_lis!%96$fi2g8hyp!s8,g!y%+Q73!y&5!$gj%O2O2S7CO3e!%&y+0O6!sb'|Q7CO3Q74Q12Q4YQ4_Q!$Ld0O2Q4cQ4e!{q%g02C_S7D!sH21N!$NB%2S7E!||$!s7$2Y!~w%!}+%!~Y+g02DFS7F!t53!#xz%Q4^!}[$!sS,lS7G!sS;2Y!}x,!#zA'!|h$2Y!ss$X!#42+z!#5V&!$Kn+!sA'{O3S7H!wn'zQ4]Q7H!#4_%Q1C!s3,!$M^-!s;&Q4!#J>-!#5J,|O3S7I!{T&!#[E%7J!#5]/Q7DQ!sI&Q!vY/!sm/}O3S7K!sm&L!vq%7L!vq0Q7FQ!sI&!vf-]!sj,~O3S7M!wt&!v{+Q7GQ!s<'!s]+!tI-p+01@O3S7N!tp&N!uu,]Q!s<'!sZ5A!#9_'2Q4lQ!$OK,!ye&o!ut,!s='!yO0R!yO&R!u\4!sl+!u\+m!uG2!sH42RQ1y!u/,m!s:'2f5Q2EQ4ag00LdS7O!x-$!xa%4ceS7PO1Q14Q2wQ1N!#7l&2f=Q!s?'3jQ1N!$sh%O2fE!s?+5^Q1Nf@!ss'2NQ2Mp-!#YS%!s%=!$I$16!$HD3!$K[252!$HD-5G!sC'IQ4:!$Ea,!$FM+8!s+$9!sK$9O2Q3K!$I&2!%4~';!#76$QQ!$M@,!sf&:!$Iv5!#:`$Q!$NV&!$HS/!s\+7!s:5!%5y,!s:+49O3!s~&7Q!$Q>3!$I5,!%5v2!$H5;7O2f:Q5H!$G|$R!$G[35Jf4Q5I!$GL$m!$G3\!$AdK!$7w$!$Ad8RQ1WO!#dw$3V!$CG~!$CG1o!ta=X!t\$4?!t\O!t:@!$D[$!t4$5MQ2i!$BjL!s}?4?!$:yO!$tPV3o!$l#+!$:z-5R!$:z%!%'0&2l!zi%]O3S7R!$9-G7RQ4C!s|'o!$AE%6FO2!w=,!uJx!$BV%!%KK'7S!$=41!v/@]!$gM/!$@'bV!x08g02ERS7!$=h7f<O6!$<Al!s+$F!s+$G!s+$H!s+$Ii2h4__p!$;w$h!#7sD!$:X'6!#?;'f:O2S7U!#UH$!#:+%!sM17Uf8!$;#-!s@$3Q1{f9!#9B$3!s:&9!#Ot$14Q15f8!$8t+!sM%!%-4$4O2!%-_%7V!#?b%V!%/8$!#n&'!#@D%!#{B%8O2!su%!#{B$!t9&8!t9$fA!tb%!s+J!$8u`hf0Q5Zf6f=fMf<Q1y!#?C/NO3p+01Sf5!$8m,3idxf;fBfLfVp+01Ap+01R!$8h$OB!#P/,!$6_$S!s+$Ni2i3H1!#PN$i!s+$`i2j2q!$7m$ji2k3H1!yY%ki2l3H1!s@%li2m3H1!$80$!$+M$ii2n2H!#Q/$ni2o2r!s}%oi2p2q!sP%pi2q2H!#QY$q!s+$L!s+$M!t\%!s+$O!s+$\i2r2q!sh%r!s+$P!s+$Q!s+$R!s+$!u:%Ti2s1w!s1$si2t1E!s1$ti2u2Hq!zk$ui2v1!s1%vf1f0O2i2w1xn!$52&0012112w000i2x2d!tD%xi2y2_!{c%yi2z1!|-%z!sh%!sc1!s/%i2{1!vc%{i2|3AL'!sX$|i2}3_H!#b@$}!se=!sF$Ti2~3_H!|t%~!sSD303_H!s3$30!sSC!u@%!sL+1!sy;12r!u/$31!sR7!vF%!u\$Yi322WG!sR$!uT211!tR>~!sLG!uF,!sr@!uFCyi333WF!uG%3!vA?!ya$342Hc!sR$4i352Hf!s2$5!vSE63Hb!t3%6!sSC!s+$Z!vz?!sy%72!sx&7!sRCQ4ZQ5~O1S7Wei382Hd!s^$8i391!s1%9Q12Q5|Q7W!#4P+39f1!$5c7<!s-&8!s-&4!%Xm$3!%Xq/Q4SO2S7X!#`a+4Sg02F6S7Y!$6{/=!$7''!s-%5!st,2O1O2g00H_Q16!%uA,7Z!s6$<O1S7[O2S7\O2Q5bg02FVS7]f0!t/0>!$7j'!s-%6!t//2Q!#hf$1bO1S7^g02FnS7!%/H'g02HAS7`!u6%Q7Y!#{{$O1O3S7ag02ISS7b!t:,?!s-&;!s-&7!t:+f1O3!#:V&pB11!%bu$!$7YU>O2S7cO1S7d!sA3:O2S7eO1S7f!sA36O2S7gO1!ur,!$7y27c!#a>/7Q7e!s70:Q7gO3Q2@O!#vI'f0Q!xO1Q!xJ2@!s-&!yH-!xJ0Q!x$&Q!w{4A!s-&!y4-!s`+S7h!w~%7^Q7aQ!wF/B!s-&!xb-!s]&S7i!wI<!u4-7h!tf;7i!yE'!tE5C!s-&!xm-!tE+j!tE5!xfXBO2S7k!s>+!xl+7f!xB>k!xB3c!xB3e!xB5!x<57j!wvCE!w~5!|s2!vT5F!w{5!|;<g02J1S7l!#\3&!&#f-eQ46!$Qo$7mO2S7n!xE/7n!zS3E!$I1$7oO2S7pO1S7q!uP&S7r!uS8F!sX&sO2S7tO2S7u!uH'!%;R+!#3'$!t=$!#3'-v!ui0G!sp&w!uX5S7xO2!%J,T!%Vj4!s/$48Q!%d\$!%Vu27y!#Ub2Qf1Q4<O4S7z!%97C!%bgC!%``D!%`3h!%Uh'7{!#TkH!s^&\!s2$l!#QV&dQ4U!}]%|!#Tf'!#M9X!w\03h!z<$?f1O2S7}!s3$zf4O2S7~Q4I!{'+f4!z|$L!#Jo%O2!#JPR!%wv+!#f{'y!%^L+{p+01K!%^M-!#H%$!%96H7lQ7rQ7x!%9?H0G[Q7ZQ7[O2S8!$ac%Q7ZO2S81!uf&7[O!%EA&7!$/#'S8!s/+3!sN'!s\$4Q5kg00IX!s}%f1O3pB0000i3:2HapB013:S85Q!sP$!sa'!$0#/3:S86f1!#cJ$Q!#cE$7ZO2O2Q81eO1S87Q82!#Qa9!%S'4!|g+!s/%9!|p&!|r588!%$k>m!%S?=3SO4S89!%S5_3^Q2jQ!%R3+8:!}ke!#Y'9!#Vn98O6!#\uC!$t|+!&AMX!s%5R!s%]5OO1!s$7S8;!s?9!s$OS8<O2!#[C'S8=!#5x~!#_[+c!s/'X!#dS$!%cO18>!#c{I!sk$7|Q7S!si$g02JLQ!#^R'!}b%?Q1`!#H^$8@O3S8A!#6K1!#\`e!#\@:5Q1Gf0f4O!%wb$8BQ7}Q14f8Q15f7Q!wB$2S8CQ!%np%GQ4J!s+$Kf6O2O!%2#$8D!sB&!%V$$eQ3k!#[&'!%>h'!#3b/!#7LO!s+$!#Zv-h!#BD%!{a~!{a$7Q!{#g!$I80S8E!s7/!%X07!%e=++01Fp+01N!#\]&S16f|O<!#9~,9!#:+4i3;!&6O$20pB213;i3<!s7&1!s7$<!#:N55bQ7u!#CF7H!#BT$8FO2S8G!#Ee+!#Bz0I!sL&H!#Bz$i3=2HipB113=f1Q7]Q3@!#G5&wO2S8IO2f3Q3@!#;f4g00bHS8J!s[&3B!#;>'4RO2S8Kg00D[S8LQ5b!|S$]Q7YQ1Ng02JoS8MQ3@Q1E!&B|$!#~s$8NQ3BQ4R!s:&!sm%OO<g00CVS8P!tm0!uE%K!#Gt$2S8Q!#<e+YQ8QO1S8!sf$SQ!tP4Q!tK+8NQ8QQ8!t@'8RO2O<f3O4Q8Sg02KQS8T!t>0L!t>+UO!#>0'YQ8UO1S8VO2!%SDu4C!%SDE8K!$4n<i3>4cstr!yj$>i3?3Hi!z0%?O4!yy6!w+5H!s-&D!s-&@!y[&WO3O3S8XO2O2e!z0,!#JM2!#M{$!&-p$O1O3!zO&8XQ3@!#7Z$!#BZ3!x[+8U!xF+8VO2S8Y!x>CUQ8V!x>'V!x>$4O4Q8YQ!x92M!u;&ZO2S8[!x<0[O1!x99!#At@!%G9'8O3!#|B%!#Ai1\!xt,T!%{,f!%v5&S8]!#<^C!%zBC!%^wP5YQ2oO3!#x{,!%1S&!&+P5]!%x^$8^!%x^$8_!#KX%!si$!#<5/!%k4iBQ!%x6+4O2O3S8`Q3{Q3|!#Ul%1!%&3&4G!%+j$!#3t$aQ!%gQ$!&'g&!#p`&7Q1zO2S8b!sS$S8c!#<$'E!#q`+!#;lLf0!#96/!%$t4p+01Cp+01Q!%a8%!#LB?3>!~,%!~'6!ud+4S!#6c%d!#Tp%!s4%eO3S8feQ8f!&D$%8d!v_&!~$3f0!{&%gQ6@Q1bfK!uo%012>f1Q8ef0O!%%^$T!#V5?!~f6H!~f&ei3@3YB!#4J$@pB013!#;7$]Q3?f0O1!}v&8HO2S8h!#VG7!#3?%?f4O1!&;n+Q1N!tO$Y!s=$!%Xf,!#{3'8i!#3^9!sp%!vb$f0!sW,!uo$wS8j!s{&O1g02L6S8k!$xm$!zG&3?Q7YQ7YQ8jg02L[f4!tS'!#4P$!sc&2O<!t{'!$>''!#;_%!tp,l!#:9$S8mQ8iQ8T!$_m$!#4c%!$_9$S8n!#4e4!#E&&!%k+7!%O301!s642_!%P'&!%kFJ!#WGE5QO!$'me!#46%Q!#I'$4CQ7S!s}3!#Ny93!#~i$!#3rEhS8o!v^&2w!y\%f!yW8f3!~\:hS8p!$R$$!{y>?f:O1O1S8q!|$0!#:G$SQ1qO3!sK'3O3Q7Yf:O1f4f5!#=W%!~vT!|k%!uY${f0O1!%$Q%102011112Xf0O1!sK/O4O!#fG/7nQ7oO4Q!#c3=!#ML$rO2S8!$X`/8s!#c32B!#<y%tO2S8u!#KN'S8v!#Fh7C!sU&wO2S8xO2S8y!v~;!t:$!#c0,8z!vy0D!sp&{!#c058|!#c0U!#bW,!#bG~!#bGN!#arb8?!#Cl$}!#arq7}Q!#a^9!#]T$!#a^r|p+01L!#a^]8vQ8|!y$H80Q83Q85Q86Q!#_d=!#_$,!#^LD!#]wf!#Z4f!#YIP8}!#YI&Q!#X~~!#X~1!#Xn$!#X]$!#XD6!#dM%!#XD{!#V;RGp+01Op+01S!#V;%}!#V;BpB213!za$!#U}:8y!#6;'7p!#N['!#5W'7s!#5J'!#UR48{O2O2f4!#?{'!#BG5!#UO$!sF&!#UT'!#@K%!#Gt$~!#B2:!#@x08l!#UN%8OO<!#Oa,G!#U%/GO1S90O2S91!#OiBGQ90!#Av%90!#U%'91Q8TQ8h!#OQ/hO1S92!#Tgt7S!#TgI~!$bW@!#=Y&!#TX;!vj&!#;f-IQ!#xR'!s-$A!#;+$9!#}B$94!#T]H!#Gb%1S95!#?{/9!y++!#TjCh!x/+92O2S96!x#ChQ92!x#'2!#Tj'96!#Tj2J!uH&7O2S98!x?/98O1S99!#TmF!#T<O!#Sg~!#Sg;7S!#Sg=8_!#=1%!#SKz!#S848a!#Fy-!#S&+8c!#6Q'!#Rm|D!#e3,!#Rmh!#Mq'9:!#DZ%1EO2S9;O3S9<eQ9<!#Rr%9:!s\$!#6?$!#R^&H!#R^/9;!#R^D!#Fw$!#R^37s!#R^+A3YB!#f{$!wg$!#R^27t!#RS8!#Ox-!#Oi6Q8oQ!#KM>8sQ!#KA7P!#KA~!#KAZ8sQ8t!#KA@!xI-=O2S9>!#KF-9>!#KF2?!#3U%?!$1w,S9@!#KC18WO2O2S9A!vd;!t#$!#K3,9B!#61&!$1b5S9C!#J~~!#J~~!#J~p7S!#:5$D!#J~~!#J~/!y4+!#K't}p+01M!#K']9@Q9C!#K'~!#K'~!#K'~!#K'=9D!#K'~!#K'Z!y|-!#K0~!#K0PHp+01Pp+01T!#K0%~!#K0d9A!#6$'8u!#E-'!#5T'8w!#K0=93O2O2f5Q3A!#K'<A!#J~'7Z!#Jy$9E!#Dy9AQ7Z!#e2&ZO2!#Jw7!#L}$!#Jw$qO2S9F!#EnA7pQ7q!s|'q!#Jo+FQ8TQ7t!#EV-7tO1S9G!#Jot8?!#JoH9E!#JoaA!#H82!s-$FQ8t!#7N$H!#J]HA!#@t19HQ3A!#JPB7t!#JP+GO2S9I!w`CtQ9!'C\%!sX$!#JP&IQ8TQ8I!#OQ/IO1S9J!#J8~!#J8~!#J808?!#J8@!#<C$!#J8~!#J83!|}$!#J30!#5Y/!#J8|E!#Y0,!#J8g7ZO2S9K!#CZ%!#J3$LO3S9MeQ9M!#J3&!&$o$!#J30E!#J30L!#J3D!#Ed$!#uk4w!#J3+B3YB2!u/$!w\$!#J328x!#J3x9>!#J328Z!#J%~!#J%U9>Q9?!#J%%!$V%RHO2S9NO1S9O!sA3DO2S9PO1S9Q!sA3@O2S9RO1S9!#qM$!s$&4S9T!$VS/9NO3S9U!$VV/9PO3S9V!$VY/9RO3S9WQ2!t#$XO2S9YO2S9ZO2fZQ7lQ9TQ9ZQ72Q!$0V$b!uYEf0!u'3EO2!uv5A!s;%qO3S9[!u='!w,$[!t=&D!t=I!#\]&0Q!sn:@!snQE!u=,!w#-!sx&2]g02M?S9\O1Q1_Q8@O1Q7^!#3R$S9]Q12Q!&$M+if4f3f2g02N>S9^Q1bf1f0!$[H'if5!sG%O!s3'Q1Gf3!#P,'f2!#Ow$f1O4O2S9_!t5%!t%/f1O!s3'Q1Gf2!sb$h!s[$0O4O2!t3+Q!tM%2!'Nw$!t~'`Q9_Q1if6!tK$!sI%3f2!sI,g02N[!t9'f0O5f0!$k@/!s-%0i3C3bs2!|:$Ci3D3bs!|G%!#FG$ci3E1m!s7$Ei3F4segs!s4$FS9aQ2]Q!vm$!v\/9`pB113C!s+$!#EL$c!s2$E!s+$FS9!wg$!x@,4O!u5%Q8H!s/&7oQ!#bQ&c!}X$!xp04OO!&qQ3g!#TG+4O!#T:%9cO4S9dg02P7S9e!&pk24N!ss%fW!$[\T!#>#Q!#=0@]!#<}+2l!&lq-S9f!#T5p!#>_D2lQ3f!#>_%b!s=,8^Q3XO3!&rY$9g!$66{!|T$0!%z:%9!#T8&!#<O&f3Q4!|#$eQ1GQ8bQ42O!'=B%9i!#>`Vp,1B!#LeAA!#po$!#>`E!#>T7!y{$O3eO8Q9aQ!{`1!zu$95O2S9jQ97!{b'sQ8tO3S9k!{`2!sK$!{`49jQ99O2Q9kO4S9lQ!{N57n!sa%f4!#M=8!tw%7n!t_$eQ2F!vp&m!tj&n!%'{&!sJ&9m!#^c-oO3Q8L!x3/O1Q12f!$uq$w!s9-!%Kp$Q_!xY&!#6L$1i3G1ypB013!%-l$wS9pQ7nQ7n!#ML&nO2Q9nQ9og02R=S9q!yQ4!#Dk$!tB-!s19!%>X$!#m<%g02Rc!td+SFQ1G!$x5$O4!$6a$3!#Tq$XS9rQ9mQ9m!#JJ&mO2Q9!%-3'Q!$6u$!tX+!$6r$!tP95b!$6z+0O!$7q'!#u+5O<S9sOBS9tO<!#4:q!#3Z~!#3Z27|!#51+9gQ7SO3S9u!#3Du!#3161eQ43!$Ac'GQ9i!zv/v!#36yB!#Xu$!#36A!#SI7!|s+9j!#38;9j!}L&wQ7wQ8w!#3&2wQ7w!#3&4wQ9JO2Q8wO4S9x!#3&58s!sa%!#3&@8s!st$n!tQ&y!~w+!s?&o!w#/z!~wJ9pQ8sQ8s!$MO&sO2Q9yQ9zQ!~H_9r!#3:$Q9t!}c/!|c%{!|c~!|c~!|c&8}!|c-u!|c&|!|c~!|c5!#wY&GQ9v!xb/}!|cz!$KV0S9~!|fV!{I$!|f&!{f49>!|6'5O2S:0Q8wf3!{q?!sW&y!sW&1!{q+!s?&z!v5-:2!{qM9>Q9>!#9`&>O2Q:1Q:2!{qd!|^%{!{q3!{n~!{n~!{n&9D!{n-!$j^$!{k~!{k5!#]9/GQ9}!s8-!{mTQ!{:X9>Q:0!{:&xeO4!#[x'9l!s40d!s40Sg02SjS:3!{l&f@O2O6Q9QQ!s9,D!s9%O!s9-H!s9$7lQ9UQ9Yg02UOS:4p,!'nY&p,1oQ22p,1rfH!+<1&UA!'mK+!#M}V!'LR,!'KlD!&pnD!'J_f!'J#NQ!'Iz]!#ev,2l!s/'iQ3sO3O3S:5!$s$%20O2S:6O3S:7!#lP'!t,?:7Q!'JO~2Q4EQ!'J1$4HQ!'Ic/!#u;&GQ1zQ4KO2O2S:8!u8&9!#l-$:9!'IW~!'IW%~p+01N!$p<&!'IZ%S::!}9;!}77!%}P2Q22O3S:;!u=&;!'uG%!'c'R!$Xy74W!%2b&:<!#rRH5YQ3[Q!y$-!xGK!tY-!s2%!$bf&!%ge$Q4DO2S:=!&`\%!s@'!x@%D!x@%>!x@$!#w\$!wk1!$%86O3S:?!w?O!#GL$mQ21O3!#jo%7m!vD$ZQ!&Q\+!#Pl$!uJ$>S:@f=Q4R!wQI!#viA!~0W!%\~$!#w$'S:A!sVA4U!%]%3!#wZ91!%XO-!#{#$:BQ15Q4R!#Li%f!'EjMO2Q21!#n7,!vp/0!{M-Q:;O3O1e!#Vl8!$5k-21O2Q8Ff!%<$U!wN2!$3{-!#Q&J!#66'!s+&Z!#6E,X!#6E$CQ:6!#gM$!|7R!#5X$!u%1!#>a&0!|E,!&%9$Q3gO2S:D!#QE+!|D&!sG$!|L$3g!|L%E!|L%!|N8!#5;$!$2f?O4S:F!x`N8!#dx2!x$':;!x$$O4eO!$2}$VQ9XQ!#>/46p,1rfD!#>/~!#>/~!#>/~!#>/V!#=n+4O2S:GO3S:H!#=nHH!#=n~!#=n@:8!t~&I!#;E%I!#=\dQ!#<~b6O3S:!&$D%:J!#<~h!#<nJ!'&`'!$&M&!x3-!#<y]:=!$%c':>!w9&K!#306Q!#<BU8rQ25!#<B'8rQ:@f=Q7Z!#;}~!#;}E8?!{eH8?!#;zX!vn%5!$8-&!#;wT5!#;wB6O3Q:J!#;w:!#^z$!#;w+5O2Q8{!+8LV!#;wY!#\>-!#;w':CQ!#4&$L!#;av:D!#\1+!#;O$:E!{4&M!#;@>Q!#:yiJ!w&$!#:y+WQ2@!#:y59p,1rf@!#:y~!#:y~!#:y~!#:yWH!#c3$:N!#:nHN!#:n~!#:nAI!#`N-O!#9:%O!#:s~!#:sI9O3S:!&kY%:P!#:s~!#:s=!$aT&!x8-!#:s`!$Kl+1GQ:K!#_01!#:ze9=Q28!#:z'9=!#:z$!#8R&!#;#~!#;#D!%+k+:A!#:UK!vP,:B!#:RT8!#:RB9O3Q:P!#:R:!#i[$!#:R+8O2Q8W!'qJJ2!zH=!#:RJ!#fz-!#:R+L!$ES%!#:Ow!#fm0!#:T%M!s=/!#:V~!#:V$P!w-$!#:V'2;Q2?fxQ7lQ1AQ2>p+01G!s?$<Q!'zeP!s%-!+@F-!+?wC!+?4D!$KHP!sH:!+='Pw!+<Y+!+<Kh!s+$E!vJ7z!$KT%!+;H'43f5O2Q!+:n~!+:n&p+01@!#cO/!+:tO2<e!yO$MQ1Uf~fz!yEW!$`p,!+8Rh!&>z$W!+C+$:!%<ZJ!#A@D!tJA!+E[$W!t<J!zAG!%`k&:Q!'_M$!zL$!+Rv'!t0C!$iNM4C!s},!#AVr!#?a%{f3!+'z$Q4F!%`4,!&Zr%f6f5!+7L$O2!+_>$5Q1E!+Cd$N!s0&!#Ag^!#l:,!{d-3idx!|0%!#l:8!{nN1OeO1!'ln$!s$/i3H2Y!$uf$Hi3I2Y!$Re$Ii3J2Y!vs$3Ji3K2Y!$Rw$K!s+$!&4b21!&4bG1!&454L2NG!t2$L!t\%!s^$!'Aq0!'@u4!&0x5j!$K>+!s$%!'A:=!&0V5j!$JV+!$Lz%!'DK5!&/z5j!$Jk+!tE+!'Dh0!s1Dk!'KI3!'EB3!s7E!vO$!'EdEi3M1l!x0$Mi3N2b!wt$3N!wn&10113M!$Ur$2112[13M!sS%!sd$0!sMI1!sMI2!sM>!sA%!u//!y`+0!z->U!sL7!&=^0O3WR!{;%O!sY$yi3P2Y!z5$3P!{;+0!zm8ci3Q3WRs!se$Qi3R2H!{z%Ri3S3HWr!s3$S!{[Boi3T2SH!sR$Ti3U3_H3!s3$U!uZH}!sLH~!sLG!&B$3!}|C!v59Ti3V4SPAN!v6$V!s+%i3W2SK!s2$Wi3X2CB!s2$XQ2DeQ2Dei3Y3RI!$Dn$Yi3Z3RI!$SS$!&>n'!#3`:i3[2RC!sR$[!w1?!sR%\3RAL!sS$\!sSE]2R!xx%]!x2BTi3^<CEIL_RANGE__!uS$^o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+|\p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g002hp,4CE__O1g004P!s4-2WAg01kDS10p,2stp,2LBp,2MFO4g02Xgg02ZOS11!sD$O1O1f!sO$cp,1gp,3ACTO3g00KJS12Q12g00FaS13g00G=S14!sR$O2S15g00HCS16!s8$g007cS17g00=8S18Q!s%'g00<3S19g008AS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%62S1?g000nS1@g02[hS1Ag02]GS1B!uJ&1gO2S1CO!u<$cO3S1Dg00KeS1EQ1?g02^gS1Fg02`?S1GQ1CO1S1Hg00]FS1Ig01cJS1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00mMS1MQ1J!s%$Mg01lkS1NQ1N!ts$2aXS1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g011TS1Qg006iS1RQ!s%$g00f`S1Sf1!x3$7FS1Tg000PS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00@CS1Zg00B8S1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2O2g02c:!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g01iDS1dQ1J!t%%eO3!x+$1b@S1fQ1N!sJ$bbS1gQ1UQ1Ng01c6S1hQ1Ug01e@S1ig01fSS1jQ1NO4S1kg01gOS1l!sW$iQ!s?+mg006LS1n!s?$@f1O3g01nGS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q1Fg00=]S1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g02daQ!#428fFQ!#4,11gf3f!st$Cg02gmS1u!|u%iGS1v!~R0w!uQ$2Q13Q14g02jiS1xf0!zq%6Q!s2%g00H_S1y!zK'!|D&zQ!zK%{!#3v$|!sq2lDS1}!sq-!s2$Q!sT'~!sT2m_S20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3t%?Q1@g02o=S25!sg+:O1O3!#5c$m3S26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq-30[S29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yE%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg01`fS2AO1Q1gQ1JQ2AQ1hQ1Jg01db!~-'@g01eYS2BO4S2Cg01f2!~I-@Q2Bg01g1O6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g01ghS2G!~]02Ag0327S2H!{L%!z5&2I!{U$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$LQ1?g00_`S2Mg033QS2NQ1xf3O1f1O2g00`@S2OO3S2PQ13f2f3O2S2Q!#6b$!#6h&51i!}E$5!#49$62ai!}t$6!we&!~e/?Q!#68%Q!#63&Q1kQ1mQ!#5P'5O3Q!#5K/pO3S2R!sd%g025VS2Sg0271S2T!|\%28KS2UO3S2V!zG-T!sw,S2WO2S2X!{:-0h:S2YQ2WQ1YO2!y'$S2ZQ13g0342S2[f1Q1R!vO&!{]+2S2\!v6$hZS2]g00j9S2^!y[$1S2_!#4s&!#4u+!t^%g035XS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g0370S2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=s$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=x'S2h!#60$!#7}'!#5@$2i!sX1}!#>R,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#Cv$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BiO!#Am%7O2!#BqBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?w$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$E<$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g038N!$RT%!$05+!$N@$2K0p,3LBKO5Q!$0Y4!$M#$!$0[$3]fZ!sZ+f0!y,$p,1kfcO2g01<@S3^!yW+p+01K!yZ$!#f%$!|V%YO2S3_!s4&!z,-p+01LO3S3`!sJ$!zX'g00G[S3aQ!$Eb&3b!$3P%1zO2S3c!s~'bO2!s?'{!sc'S3d!s/'e!sN'!s\$fg00I<S3gg00IXS3h!t,%f1O3pB0000i282Ha!vc$8S3iQ3fQ3g!si'{O2S3j!#GX,8S3kQ3^!$02,!u]%l!sX'!$P4,!ur0!sV2mO2S3n!#H_-S3oQ!us$!$QM%3pQ!ui'!s8'q!um'y!sM-rO2S3s!sj't!s/'u!u?&!ug$!x#$!uh+!ub'v!ub0!so%w!ub1xf1Q1sg00L>S3yg00Ld!vy'O2Q3ceS3zO1S3{Q3tf5Q!s3%|Q3dp-0p-!#V%$!s%&g00MES3}g00MeS3~g00NQS40g00O=S41!sI%OfS42!s1%POS43Q!s%'g00PnS44O1O1S45O1S46O1S47O2S48Q!sf$Q!sa$Q45O2S49!s:13Q!sb$2S4:!s9'4O2S4;O3O3O3g00S5S4<O2g00SaS4=Q3~O1!s?$TAS4>!s5$g00TaS4?!se$?!tu%U]S4@Q1@O1f4Q!sA2?S4AQ1@f!t8$Bf2Q!sP&O4S4Cf4!s5,O4f1!sc/Q!sy-!sh$3O2S4DO4!s[/S4EO4g00V;S4F!s:$g00VYS4Gg00W=S4H!s;'WhS4Ig00XGS4JQ4Jg00XgS4Kg00YGS4LQ!sQ&Q4IQ!sG$Q!sB%kS4M!uA%[9S4N!x7$:O2S4Og01=1S4PQ!s<&9Q1;!v}%Q!tb$\fS4RO7S4SQ1IQ4JO1Q4G!t57Q!tL9Q!tG+\S4T!t1$YO2S4UQ!tB,8Q2!tB$O4Q!t:%V!t:Bg01ReS4W!sB92ERS4X!sB7f6O6S4Y!ty@Q4Q!ti,2dO2S4Z!tg&O7!uzD!ta8Q!t\:7O6S4[!t\BZ!t\$!vX$2!z=$\!t\6!sh@Og01SIS4]!sm&1b!w1-^O8!s$%g00^!sm-KO2S4_g00^nf0f2Q1sQ2MQ2OO!#GN$Mg00``f0f2!#9^%dg00aL!t,$4f1O3O4S4`i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;]$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4aQ13Q1Y!~5%bQ12f6Q13f4!#^i$S4cQ12f8!#^\%!$Wv%6f!#:X$!#Yz1!#Z-0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$JU$14fmO!$C_,fm!#[A+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat53!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$Fi2G!s7&2!s7$G!sv'H!s=&4!s7$HQ1cg02J1S4dQ3sQ13Q3r!$N,/4e!#;B+Q3^Q3`Q1YfIO3S4fQ!#?&:MO3S4g!#?&/S4hQ3bQ3eQ3iQ3kQ3lQ3oQ3pQ3uQ3vQ3xQ3{Q3tQ3|Q3dQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$iQ!|4,zO2S4j!|7&Q4_Q4`!{-%!zz%!zq%Q3cf!w2%B!vQ%!w#%!w3/!w$%!vu/!vj&4fQ!u\P1@!u_5AQ1@f!w?$k!ud,!#7FTQ4iQ4PQ4O!~v+l!#3c+lO8!uu;!}`%S4mQ!#c&$3J!{k/S4n!$mH&2K0O!yq%BS4o!vISO4g03:5!#G252AVO3Q1!#rc,2L!#HD&@g03;]!sT,g02?a!zl-!vU$p!#Bc$f0O2S4q!#Fr$4q!{:/!~i%ri2I1k!uf$IS4sO!#t$&4sQ4e!#pZ$4rQ12Q3J!tN+Q!t++!t9$t!t+&t!t+1!sf&!~k$3O2S4u!sg6!z\$v!sg&v!sg2!sU55O2S4w!sU&w!sU/!t<&!sU17!#Y\$3!s5&8O2!sY/g01=XS4x!sY'@!se%f0!sU&:O2S4yO3i2J1z!v@$Jf1Q3r!#Kg%6!t<&3r!sV&9O2O3g008fS4z!s{$yQ!#7=%!tE/!sp-f0O6i2K2E'!x~$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$sQ4eO2Q3^Q4gQ1YfJO3!#5T;N!#Tb%!#5Q&!~pM!#:w23}Q3~Q40!#GW06O2S4{!s:'9Q4;O3S4|O3Q4<O2!#3Y&O3!#3[+!#F=-!s+%D!#F,-!#GE0Q4B!#FJ0}!s51~!#G9$AQ1@f2O2S50O4!#4YCV!#EC^Q4Og00\?S51!#E8&WO2S5!#A'&!#CKZ!#DfA52!#93,=O2S53!#6L&54!tDF!#7EE!#Hq'!$]Q$55!t/+6!#D:JQ4]Q!tg-7!#D,&!#80@!#Bb$!#BZ$!#BR$!#BJ$!#B94Q1Yf3O2S58!#3+%1f3O3!#B9%6f4!v9&9O2Q3LQ59!#A}Xf0Q15!#Am+p!%'b%k!$^r+fJp+01[p+01_!#9u$!uM%!#==T2of:f0O1Q30Q26Q2sQ2v!#[CYR!#[CEsQ!$f&$2pQ2r!t6ZT!t6ES5:f0!t3%g03<;!$ze4p,1gp+01Up,1k!s|$!vf$g03=eS5;Q3]!#\h,}Q1B!${7+!$sW%5<!#\y/f;O3O:Q5<Q1uQ1QQ2[!#>\$O2g03>?S5=O!%+~$QQ1RQ2[f!sc'!$me$O2Q!sH+2g0000S5>!#6E$O2S5?Q2A!u~$!$%M+!s:%!$%M$1Q2G!$}$-!$%R&f0O2S5@O3S5!se%U!#nQ+2O3S5B!s6+!yg$O3S5CO3S5DQ26!{V$R!#eU+3O3S5EQ17!#R/%S5Ff5O2!#J_$5E!#82+!s+%i2R2gh!{8$Ri2S2b'!s2$Sg03?US5Gg03A6Q5Gf0!w\$O3S5H!tr2g03AM!v<$3S5I!ty0ZO3S5J!#AT%!#xOLp+01\O3S5KQ1o!vP/S5L!#uz&!up'g03C1S5Mf3O1g03DUf3!um%N!v5$Sf0O1f5!#@2$3!s9-4O2Q!s\%!z[3!v;/T3blk!v0$TO2i2U2hi!}I$Ui2V2l!#Ds$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5F!z=%Q5<!#_c%5O!yr$S5P!ty&!zA$5OQ1[Q5<!z:+S5Q!x5&S5R!#4\3R!x+%Q5GQ!wn+!wZ2X!tT$!wWI5JQ!w83!vv/Q5P!vw4Q5Q!vx0S5S!v{9!vt%!#3dYY!#4tE0!wU,5DQ!vKM5C!zoX]O3S5T!vN-!uoB4x!uH$G!#fJ'FQ!#3GF!#z<+!#38$U!z&9^!z&4!%:n%T!}k+F9S5VQ5?Q5?g03FTQ5?O1S5Wg00c3S5X!sO+G0Q14O4S5Yf4O5O3!$sh%\O2S5Z!zS$!zp0Z!#i//5=O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5T!uU@Q!uP'Q5WQ5Y!s{,^O2!u93[!u95[!u9Sg03GN!#:^<[!#:^&ZQ!#oP1[!#oP$X!#Hk=\!#Hk?a!%&0'5\!#lS'!s7$!$|%&!%&G'S5]!s/'^!#l@-Q24!#l?35_!#l?/2aO2S5`!uo-8S5a!tL'=O2S5b!tL-=!tL,>!tL,c!s/'d!tL1=!tL5e!tL1>O2S5f!tL1g!#K_>5cf8!#mX$5hQ5]f;!s3&i!#KyE8Q4|O3S5j!#Kc1S5k!#Kf8!#K/$f2Q!#K/&E!#J}E!#iBDV!#JCy!#h'-!%/-&2S5l!#fR'S5m!tID!#Z:,!tT:l!#I}DPg00ZVS5n!}h$l!#L#&!%%N'5oO3S5p!tg+!#JGp4aQ4bQ4cQ!#X<$!$Dq&1Rf5!tR/q!~V6!~b1!#JA?3Q14p!#}v&!#JK'+01D!#e=1Of^f{!#JE/i2X!#d%%7!s7$Xi2Y!s7&5!s7$Y!#JC,!#JgG!s\%i2Z!sm&6!s7$Z!t+'[!s=&8!s7$[O9!%I\$JDS5rg01KaS5sg01M>S5tp,2stQ5CO2!#@W%1C!#@W&u!#6O%g01N\S5vQ14!#U3$!#;841?Q5rQ5sQ!sw+T!sw%!#7u?f0!#7j'S5w!%,=$!%PJ$5x!tS'yO2S5z!#8%&!tS+!#9]%0!#8`+\O2S5{!#72$6!t_6K!t_FQ5{!#9L+5y!#9&%!tF/!us83Q1RQ5wQ34O2!$/J%g!#aK$!tu&U!tu,]O2S5|!u#%!#Ik'!t_>|!t_,!t,-f!t,%g01^hS5}!#BYV`!#BYBp+01^Q5}!sz-!%T0,p+01_!%T3-!sG$!$Tt$3!w/-RQ!%Sy$!#;Q/`O3S5~O2!$3#%\O2S60Q!%S'660!%S'7Q!%Ru&!}W$0!u[<_O2S61Q61O3S6!#D0J_O!$>=/S63Q1pO3!vD1fgg03I!sy%uQ1B!v8,O2S64g03K5!u:$!%>,'3rO2!s2%2S65O3Q4d!vp6h!vpIiO1Q!v`36!v`96!v`8S67!vc2S68!vf,!vK163!vq$NfhO2O3S69O2S6:O2S6;O2fGfA!#k`'fEO4!t}$ZQ1YQ!%8y2!|L$!%>4-!#[-%!sS$2b!%MQ%6<!%9U0012J!%^s&+01e!|F&!s[&!s>$!s^%=!s^/fHfCO1Q35g03LT!w,1bfk!w,'Q4zQ1uQ65!x5$!yT%G!%Mm$!y['cO2S6>O3i2\1m!t]$\p+01a!sU+Q65!sV/bO2S6?O3eQ64f3O6fg!z7JbO3S6@!z:$3st2!$ER,kO2S6AO3efcQ!$B:'k!$HW&6Be!#Ef2!sq$CQ1Yf_O3S6D!#El;cO3S6E!#v/06F!#Er6fO2S6G!#DL,f!#DL+!%GO'S6H!s/'I!#DL0f!#DL36J!#DL0!|H$K!#DL/6LQ5\Q5^Q5_Q5aQ5bQ5dQ5eQ!#DdBQ5hQ5]Q5iQ6Hf>!#Dc$6MQ3dQ4mQ4nf0!uz/24O3S6NfqO!#s]%i2]!#<0%!#=X$]!#<G$!#=B^!#=7-!#=+$!t$%i2^!t9%6!#xI$^!v'&6CO2eQ6DQ!wR26GQ6IQ6JQ!v8gQ!v1%1!#x[5!#xQD!#hI\U!#j[3lO8!#klaQ51Q4i!#hZ&6O!su+6O!#E@DQ1@Q3_!#yh'!}d$@f!%K?&!s3$!$FE$!#Da4f0Q2YQ6!$`K$S6PfAfmO!$%y$!#gE$!yR~!s+$^!to%!tT$!%#v,e!#5-02Q3q!$BK%!%[|%!#:h'\!y|~!y|-!#I+2!#NC:~!$:p/6Q!#NF%S6R!#NIe!yZ@!$8U-XO2S6S!ye+T!t$C!#N$~!#N$/Q!#OF'S6U!#M`~!#M`+f5O2S6V!#MSfNO!#MS1N!#MS1Yfhp+01F!#pu4!|V~!|V%S6W!|63Q65O1S6XO2O2!#=c&!|f16!%eZ'b!|]~!|]=!#7^U!$>UO!ug$!zSE!$>G7^!zUH!zC+2f1!%ZA%!$:|'1!$:|0!y{'@!$:R$!yP,+01a!#6s~!#6s66Q6X!tm$!y/9!#O>&!#B9%S6Y!%bk%!yC$R!%n}-:O!$]n&!#OB$l!#PI,\!#>A~!#>A0!~d,!yj3!#7?$Cf1Q4D!#^PE!$$g?n!s+,4OQ4UO3g01Q_S6Z!s?$l!sH'5Q5o!$M\$!#7<,VO2S6[!#5V'\!#={+\!#5YT!uj0!wv'f0!#<1%Zf1Q1Rf2!wh1f3O!#p4'Rf1!sR+2Q1Rf3!#\\,6]!sU$4!z|6!#5y/f0!xc&}O1O!%#],!$U2,6NfFO!#[n$!{C~!{C1!z|+!#?8$S6^!#Z;%!#5g$_!sB$X!z|8kO1O1S6`!|#>!%m7&!{J~!{J:!#6,U!#>qE!$@8'6a!zP,a!#EKF!v+$f0O2S6b!s3&!yT$c!#E91!$Hc+h!#Kj&!ww-!xy~!xy$YQ6_!x=;!#ER&!#50&!#EV&!xH%fR!#Et,_!#Et-!#<;81Q!s%$!sr&^O2p,1nO2!#ob%!#F'~!#F'@!#mq0g01[4S6!yh%8Q4{O3!$[^37O1S6eO2S6f!sB&!sV$g01[]!s{$YO2!s`&|!#5>&!$;IED!#GD0g!$[$+!s;%f4Q4}O4!#7La!#73$4O!#7O&!$8:&2!#Y^%h!#7C%Q4]g02JLS6i!sN$jg00nJS6jQ2eO1O3S6k!$;-I!|H-!#@FQ!#P~D6h!tS'4Y!$;Bg!#HQ,l!suf!#:p,!#Jd,!s^>g01RBS6!wb$6!#<9'!#q&$^O2S6oO3Q5l!wf$Q!wa'Q6j!&+s$!$<_&!#JY&!$<^k6Q1Zf0Q6]O2Q2gO2Q6cQ12Q3Mf6!$<P$13Q14f6O2S6p!~L+f5!#c<$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6_!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$q!#<<~!#<<?!s%+!#Tz3!#4G8B!#4GjU!$dA&1O2S6rO3S6s!}O0!#U_e!sri!#Fh'6oO3S6t!~N$s!#5kJ!~mIQ!s}%!#~7+!~5Z!xA01!#k#%f3O2S6uf1!#Fw%Yf2O2S6v!zE%f!#mf$!sQ&!$<L$3M!sB&4!~7%5!#V7Tf0!#lF+p,1k!$H+-1nfCfhp,4NFI!$D4$O!#{,$!#AH~!#AH16q!#AH<!$7bH!#lM'5@O3S6wQ!$7c7fO3S6x!$57?p+01gO3S6y!#KS&!&52%!#|-$O2S6z!#rR%!w]$!#rq$z!&5W'!x-%!$5'@!#CR%7!u>&!t|;eO3S6{!t|D!uK$|!t|+6_!#~$%6}O2S6~!t{5~!w3$!twG!#Ey:!#~H+3st2!u'0cO3S70O!#~Y&!#TU-!v`+71!tc'!$#e0\f5!t+66@!st,^Q!uL$72!sg4!ty9!&3U$!#~R'Z!#J/&73!#8v%1^O2S74Q1[f2!x,%6g00JmS75!sX'[f3!$LY'!sh%!u:$6O!#xz&!&QX1!s%8aO1!s$9S7!%MU1i2_3off!wG$_!#9x%!u>+7!%$K1!#tR0eO3S78Q1Yfb!$;=1!y6&O!$;06!#:k~!#:k750!#:k33Q4BO4S79!#X]m!#:z'55O3S7:Q6rO3Q6o!#XP%!#Ps'7;!#Gse!#ElEr!t?+<!t?Dl!#:GH!u_0O!#Ey$7:O3S7=Q4]!s?-pO3S7>!#:nr!|c$76!#Zc$!$%`&6cQ3MQ3LQ16!|P%!#ig%7?!|L&6!#4=$Zf4Q!$8RXf0p,1nfD!#:h0fBfk!#E\,!#:b~!#:b5!ub%\Q!~u%!&<M-1Rp!&[\&!#]a$7@O2S7AO2g03N6S7BQ7@Q2z!sY-3^!}g%fcO3S7C!~$1y!$#A07D!#[-~!#[-\!|B/!$skD7E!{/$b!$sk27F!#ZK/l!#ZK~!#ZK57CQ!v~~!v~&!#wo=!#wJf!#vjr!#HlG5!#6d%!$E:+!#vV|!#GB&!|o,GQ5qO!#v\eRO!#v\1R!#v\1]flp+01J!#v\~!#v\9O5Q13Q7AQ34!#3P$d!#40%!#6c$!#rQ%YQ77Q3^!#3<$fdO3S7H!$4$;h!$Rn1S7I!#3b~M!%'dd!%'Y$!$-}'!%'N:!%B/%YO2S7J!%'Y/!#3I~!#3I%HQ!ve~!ve'!#=0/!$x{:3Q6eO1S7KO2S7L!#dt&fQ5j!#d]K!#C;/5!$xH%5O2S7MO4!#dy-f1Q!#CSc7>Q4P!#dj9<O2!#db%S7N!#UUI!#CoD!t]ANQ4]Q!#eXm!#D6l!#Cu/U!#cA%77O2!#b{5!#7&Ti2`4__x5!s4$`Q!z&213!#c,$!#wf$!#to+!s<%7G!#Q3'!#uW$uf4!#D\&!#N,$!#x='6!sd02gO2Q58Q3OQ!#cc%RQ1Zf6f7O2S7O!#5=%8!t8&!#5@$!#D{A!#8PH`f0!#84/nfF!#E?3DfGfm!#EC,;!v_$!#8H~!#8H/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$CY$c!s+$_Q!#PN-!#UR$6Q!#R?$6}Q!#R$+7!%wp6_!#tV;fQ5>Q1JQ1@O2S7PO1S7Q!#Z<%7P!&nx$!&n1%7PO4S7R!&nE/!s:%SQ!$j-&Q70Q71O4g03OPS7T!$HA07P!sO$JQ1@!''-$1kO4O2S7U!#V:&g03Pk!$gP<bp!$gP%aQ6WO9Q1?Q!t|/7RQ!tZ/6@Q5OO4Q7T!$u|/7VO6Q7U!$Yi;!sx>!#Xr-dO!$WG&1\O2O4Q!s~+!uA$Wf0Q6>!u'$!$Y/$!s}>70Q1!$WV?6>!$k]0!t</f0i2d2S!z:%d!s+%!v7E7!sj$!wf/7U!#Yv+p+01[Q1v!$T,-!#k61|!ww%!#yp~!#yp/!$hfA6fQ!%5HD!$A-$!$0|F!#H29!%1;JiQ4]!#hI-!#:QC!%4?Yl!#XS/!#:mET!tX[!%Q{BO!#vT21aO1O3S7W!#Y#'X!tnE!w#/!#zx\!#L-'lO3S7Y!#E/'!#<k?YQ4]Q!t|+!#xWeB!%QS;Q14!#b\$Z!#FS$f!#`a+12f5!&+3$1O2S7[!#<d%Y!%,{$2f8Q16f3!&tc%Q6!&s-,1Qf5f6O2S7\!#8i%\!sM&!#<5]!%R+,hQ3s!#n0/k!%P$/f5fW!#y<$i!#<<~!#<<9!u}-x!$6L$7]!u|&]!u|&!#;G8~!#4t~!#4t2!zU$!$E1klQ7XO7S7^!|A+7^!$5tG!%MX$6f0!y]'!%LB%6f1!yH3!$5~%}!#SD,e!#Z\~!#Z\5!xH,}!xH&!#A1&_!xH@!s]'!'3W$!sY%!'3c&zO!$TU~!$TU5Q!#:U9g00QMS7`!s1%R6!s-&W!#XS'aQ49O3Q4;!#OAO!$5+&3!#O1,!s2-S7b!sA01Q!%I%F!#92E!#8pA51Q5o!#N7I!#8XE!$U/E]Q!%Z~'!#7x&!#7tL!w{,6v!$]S+!':7'!$T|$4u!#78%z!#6i;!#6]1!#d:-!$Rp$!'+h&!#6>$]!#6>$!$ys$!|t~!|t925!|t&c!|t&c!uQ&!|t;!'<@98Q2eO1S7dO1S7eO2S7f!}'@!$j+$7eO2!$j%+!s4$!#[=$7f!#]f+g!#;r%!$i~-7e!$i~2!$i{/!se,!wJ$8!~Bu7gfAQ3zO1!#86u!#BXQ2<!$:--7!|Vi!t//7d!t/0!#9kQ!'3{$!#9k-!y1'!#9k/!'3Z'fR!#9h&i2e!$lD%!%iK$e!{%-!|'~!s+$ei2f!tK&!t\%f!|B-9!|B&h!|B&h!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W28!#}h$!#8d&!zm]57O7S7i!#K0Y6l!$^t:4O6!{4,g01\FS7j!sj87i!sj;5O6S7k!#8Z$!#8XK!#IB7!#A|,!%@n%2Q7Zf3O!'=G&7ZQ16f2!sE&!$7W5!#8f0!#H9,v!$BN/!%X@,Pp+01a!#8i~!#8i5!&^=%!#Bb$A!{P&l!{P&l!ut-!$QJ$7lQ!'L}06X!$rP%!#7o$hO!%'w%!|'7g03RYS7m!#9C$!%'''!$$1$8!$72-2!$3P-n!%&|27n!$2&,!%-['!$3[4x!#cG%!$40,!wc+W!s2'!}[$7m!up&og01^IS7p!tn3!#q;-dO3S7q!#nk%r!%+w$7s!tt4s!$1~/!tw?{!tw3S7t!tz/!%+16!%Tr%=!tE&!$^;-<!#<z'!%+1-hO6!s[+!$>f$!s^3!xZ%3^Q!uS$fa!$3g1!wi&O!$3gkg01U]S7u!$&h-!xr$!'Ye$@Q1Y!ys$O1S7!#C&%!$';/!#g{&5!sg2O2Q3mO2!x^'g01V>S7w!sL0Q1sQ3yg01VeO2Q7JeS7x!{>%3nQ16Q3m!sq&g01WKS7yg01WgS7z!t:2S7{eQ7{Q7u!%%T/3!#wN%Q!u/+6N!u$0!${D%O2Q6P!ty,Q7w!s@%Q!t\'!wD%6P!ws%6P!s\'7yQ7z!tA05!tA&S7|eQ7|f0Q3gQ3ff8f0f!$LW&!#B5$w!yl$0f9!#@a%tf3!sR&>!sR35!$:C$0f?!sR%5cf6!sR&C!sR4`!sR&D!sR&]f9!sR&H!sR36K!sR&I!sR%6Hf<!sR&M!t~4j!sR&N!#Ba&!#Yn2!$kD9!#4`$bf3Q4k!#M:$!#ur/3Q50!$MtF!#9}9!#`J@3!$8^/!sSA6S!#ry0!#v=$;O2S7}O3S7~!#a8K!#^C@~!tb$S!#NbI!#=X97k!uCBr!%na/!t6/Y!#_XW!#_R9!#5V'!#UT$f!$C?&!'V5%Q13Q73!$:U$2f5!#O,%!#=C$7!#O/F!#=M0g00akS8!%nu5!$N4+fRfUp+02O!$:75[i2g2z!&1n$g!#<{,Z!s8-!#=A$H!s8-!#=_$G!s8-!#>7-gQ80ei2h2H!&1T$hi2i2H!$wy$ii2j2H!#FJ$ji2k2H!#G{$k!s+$!#t@%!sr-!#?'_i2l4AZ__!s4$l!}q&lQ7oQ!#<3-7r!$IO$81!#;p281!$Kt+!#53$t!#=@4!#?7&ONi2m3S2!#vZ$mi2n1U!s1$n!s+%Q4dQ68Q6;!zK$7Q!%Hw/!%I$1M!ye'!%FB'GQ!'v}%f3O2S82O!'lw&2O2S83!#A0+!%fr9B!&]Z/3UO3S8!&#9$V!#E'&!#Dp$!&Nr+Q82O!v1%2O!%5Q$!%qJ'!s@0!{0$!vm'Sf1!%ka$Q16f!$L5$!%Ih$3XO2S8!%kz%!$Ox,!sE&2[Q82!|2%S86Q5=!#F:$!sl&!wT%6Q1[!tI$!%NI'!s$1!xM$5!s-&!%g[,i2o1g!s3$op,1gQ!%M95!w75HQ!vt'!vFD1CO1S87!vI9!sC%8!vL-S89!vO4!%`h$f4Q!v@@1Cf0O2S8:O2S8;!%mP$8<!sc,!vF&;Q5x!vA&S8=!vDI!#z|$!%OF+!v/76>!y}C70!y}4!vZ3!us6!yX$6f3!us18<!s?-!u<Bfj!u1$!u$5?!u$C!%H0%!u$'6A!sW%6B!u$<kO1f2!#8%'R!s9&Q6`!tg%S8>!x+3kO1Q!wz%?!{?%!se,!ww%?!ww,!u^9p,1kQ4d!uO,!%J}'aO2S8@!u\C!$##-!&tt3dQ1NfjO2O3S8A!sn&!%Jr$j!%Jr&8!v,$3qQ!{c287p!&Zp,8C!s@-8!s@0DO2S8E!vf0j!'e0%!#lo$R!s9&!%#_%j!%/]$!vo%F!vo3jO1Q5uO2S8G!vo%!sn,!vo%G!vo3S8HO2S8IO2S8JO2S8K!%nF$`Q4dQ8AQ8Kff!s1$BQ8JfbQ4dQ3qQ8Ip,2K0!s?$EQ8HQ5;Q8CQ8DfGO3Q4zQ1FQ8@!wY$2Q!xf95zO2S8L!xf9L!tu3!x\$W!#?2+12Q7[!#:E$f3!u\%R!#wK$O!#bv&8!$ex&!%UB%R!&8b$O2Q13f3!#8m$N!#I;%8N!sR&4!tY%R!sG%!sr'g03T9f2!sg$3f1!&9H/!s-%0i2p1p!tt$!s+%\i2q1n!s1$q!u,,8MpB1!sI$112\!s+$qf0!$DO&!#Km'!'#3,S8O!s?-7B!#hp$!%/g6!#]L3!#]@a3dQ7EQ!$OR1!#st0!#X5qS8P!u=w!$O1~!$O1t6UO!$NT{6V!#Gn7!#Gt<!$N=5KO!$N=1K!$N=1V!&R]$C!$N=4!yErO5O!#Gm$!~G&!|U$!#Z^-RQ!|K/O!#Uq$;U!#J,-1kQ!z3yQ!&MJ%!ujs!%am$4Q1\!#[?$6EQ1Yf`!#[?2q!#[?<!uQe!yu/!s%+!$LL:43Q7KO1S8Q!w[$!sD%7L!%2/%!#|3$!sb88Q!sU+!%2|'4{Q!&g]&!#|m1!#|o:Bf2!$M#%6O2!&fj,7M!#V\37!sO&7O2O4!$}[c!$4j%!#Uy$!$}^$cO2S8RQ7}O3S8!#U'K!#W[?n!vH$SQ8R!$Zy%!$hJ,8R!tG'2O2S8TO3!sM$!#VK`!#VH@!$lW,!%FB16[O3Q4UO3Q8SO3S8U!$lb'!%#i+!$;bC]!t008U!um%6o!#v\7!wzWUQ4PQ8R!wam!wV&[!uq$S8V!wa,!u:&T!%I8/!&J>'!#9kCm!u_a!z[$7}!t<4W!xzO6U!wyG!$b]+5!wn/!yvc!$Vz'8V!yi$O3S8W!ykfW!yk6!$TX0!#=0Y`i2r4__x6!s4$ri2s4__x7!s4$sQ!#6R7!#7v$7?O!#o='Z!$>S$!#UX$!s6&7!s6%O!#R{1R!#Fz$!sP$YO2Q7OO2S8X!$U<$!#PO'!#H?%Xf6O!#oX-3Q1Y!++B$!#p]%f7!#rL&f8Q1Rf:!%OY16!sR&4!&\z$!s0$!+&8&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&:!t:+;f<!sN%S8Y!u0%!sl,!u0%Y!t5%!u0&O!$ViJ!#A&B!#j8$r!s+$s!$V{1!$Vu,!#l>/2O3!#Nd%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#AL$>!yF$!#ALw!s+$!#ae%Q12Q!#P381!#uy3aO3S8!':u%5y!w9%[!$[Y-!#PS+[!#N\$!w:,e!t7C8Z!&+[+O2S8\!#QT8\!#O]2e!u8K!$Sg28@!&,x0O2S8]!tC9]!tC6G!#F^,`O6Q8He!#>Q$!s$/!}p$8!s+$0Q4dQ1cQ6:fCQ4dQ62Q69Q1sQ1FQ61O2fd!s['i2t2E!#MZ$t!s6%u4SPAN!s8$ui2v2K!#FS$v!s+%i2w5NOGRP!s5$w!t<$N!s+$w!&d>&11100001!&do-x2F!y>%xi2y3MP!&eJ$yi2z3GS!#|2$z!&d~11!&d~2f0O1Q2vQ12Q2tQ2uQ!&W#$!s1$!%-b1UO3Q1YfR!&Bv=VO3!#EjH!#E^>]Q5h!#O82!#Dk2{Q7`Q1@Q7aQ4:!$jbP50!$A~17b!$BH0!#D@B54!#=,C!&dW`52Q51!'#C&?O!&dOJ!$i%,7k!#:dY!#Ph1!|P$=!$g5$!$B'$3!$,?$4u!#qe9!#6q<@f0!&R8P6>!&R-B!#7I-A!#QU-CfUf=!%,d/i2{!$8X$7!#n`${i2|!$8i%!sH%|i2}!s7&!%b@$}i2~!s7&!}c%~!s=&30!s=&6pB2130i31!s7&7!s7$!#r1$|i32!s=&!w?$3!~n%{i33!tW&!sN$3!$bW$Ni343E6!s3$34!}kG!sD-2!~z$!s'$i353S!tP%35i365GSC4!uW$36i373P!#sq$37i383K!tb%38i393KAI!s3$9i3:3TB!sM%:!&W2Y!'yuEe!s/$mi3;3UND!un$;!unC!sL$5!sL+1!sL9i3<4SMO!sz%<!sTE=3S16!sS$=!sSC!s+$ui3>3B!sY&>!u&Ci3?2B!s2$3?!sRE@2Hk!sR$@!sREA2Hr!sR$A!vVG21!uS7!&v$$!sL%!#9a<!t@'B4AVAI!tB$Bi3C2!s2&C!tzED3Hgh!sS$D!t{H6!t{eE3ML!w>%E!xrEF3SC!vk%F!t$EG2FB!sR$G!t#EH2L!vC%H!sREI3FR!tS%I!sSEJ3AV!sS%J!sSEK3MSL!sS$K!sS=i3L2FG!~V$L!s+'012!#4O$!#A?$2!$=z$?!$q81!+jZ&!+jp,!s9%Q!+lj/sQ1f!s=1!#ql'!s;-!su-7p!#4-Q!sh'!&d5A1!$\L$i3M3Heq!ub$M!ub/n10112W!#6Y$12001!'9Q$pB2!v$$212W!sV%i3N3GSC!vy$N!{mEO4!#75$013O!sT?2120i3P2FA!tk$Pi3Q<CEIL_RANGE!$'Y$3Qo").
Qed.
End FASTFACTS.
End WithCeiling0.
