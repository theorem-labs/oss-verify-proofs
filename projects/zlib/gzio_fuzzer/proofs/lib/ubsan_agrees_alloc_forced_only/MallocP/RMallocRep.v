(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocRep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 10 of its 704 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Export MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Export F_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%YdC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t6y;!t6-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive03!tK,4Init5Logic2or!tG>3add!t&G!tOH1C!tO78eq_ind_r!tm29Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00K!t,A2!xkj5ImgOS:ReproOSegs6roseg0!t,~seg1!t,~seg!v;~oseg3!wbB1!zx9eq00!yK<6option00C!yMJ>Riscv!sE+<find_s!yT%K!t4C2K!tp;1!|j<4of_NC!{;W8seg_base!|_86!|_%!|]=bool00C!sF<andb!~p=leb!u']size!vkD!vQ=9leb_spec!xf=7reflec!~O@!uw$1I4!t4&9micromega:ZM!s1';!tI%!{R$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!|%@uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op2!spG1K!v=A!uuG6!sJF3!wl<8B!sJ&!sH6!zy-CZ!sT$Checker_sound!sXA=!sX0C!zQ<4find!#BP?!#@Z83not!upF7!#:n75False!#4fC2C:!#<zhWorldJSrc_zlib_!sd-_repro1M?loade!#;L's!#>Dz9rosegs_eq!t0j3Lib5Image5pseg!u/k4Spec!#IT%;ranges_free!wXj7!t$%P:R!s/%Rep<WithCeiling0<ref_reserved!z>9iff!#=n;3orb!z783and!#>N-7Classes9MorphismsDiff_impl_subrelation!|M+4Bool!s'$=andb_true_!tX0!sx5NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!ttHF!t//!u$8!sY4@!sY1f!sS@Fr!v_,!u5$_proxy!sY?I!sY,!sc0!s\7?R!xT'!s6%=iff_!wz+!xi6<or!xh?!vi2?or!vh1!#Cx:6leb_le!#6SE5I!~Cu6mstate00I45stdpp9bitvector;definitions2bv!#7]-!#8}3N02!#UO=N00!#3G~!#3G,;rregions_wf!#X:p9!t?+5wr_in!x>=of_nat!#4S;6length!v/~!v//9rmrep_ctx!#9om4Step8rw_cells!u@~!u@/4RCTX!t:~!t:/?rctx_head!uY&!vZm3Arr6u64arr!z_{7actives!t-{6usage!v3s5u8!v2~:unmap_seq!v5|8bounces!t/|>ctx_tail!zS&!#[=Ywrite_to_mem!x2oMem2wa!#DX~!#DX/wr_in_image!#Zi<p!#h_-!#V:6!#DC,5Lists7ListDef3seq!#>C'!sA%4List:!#7e$_!sE$!sa:map!xr{2pw!#Iau6!#38$!uf?!uJ~2wz!uJv5usage!u&|b8!u&v9!#4T'!t'v7!#4N%!#fG73and01!#>br>!#>b&_frame!#W55;Zify!#Gh%7rew!#H&$!sM@5mkrelC!u<77iff_sy!#H;34Znat5Nat2Z7inj!t3$!sI=9is_nonneg!#3_;>pow_po!sND2lt!#QG74True!#tD=:pow!t&&!#4n;:comparison!sp>7!sL%e!#^TD7!w>B;!we&_rev!sQB8or!#Lg$!wl88!sk%fl!slB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!ylEapp!t`Ceq!yR$!|5m5Cells:!|3%size!#B4q<!#EA$!}6&!#;n;mul!y7E5!tjr;u8!ti,!#5Ft4aptr!#S9u4meta!#R0~!#R0/5rmre!#<i{9meta_slo!#4U82ex00!vawarea00C3!#Vr$4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_decC!#W`%7n!#Vu$1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!u2$;gmap_!uP%!#=ivs_area!#f|v6NSLOTS!}Nxadd!s~v8AREA_HDR!#BwvMETA_SIZEI!#8Jr4cell00!#9Js7cell_at!#3Az:meta!#Cd$K!v2y2!|@wm_freed!t%yavail!x8t8!x8$up!|Cxupd_meta!~Gwconc!#>rnMem3le4!#<h~!#<h,=!#di$globa!#cl~!#cl/;!tC%!#7|$!#YA~!#YA-!u^%roup!tB~!tB7shadow!tB~!tB/:rarea_conc!#pWv!#n7$!$9+=3fst!#:9vs_!#oZ%!#>Dvr!$<46!uJ-sn!#4Dv;round_up_pg!t,v5r_le!#qx=modulo!y;v5rkind!#>'k!wp2kindK!u'|3!#7pm7!}J&=!sD%c!s4%!#6a~!#6a/!~f$lr_lo!#ASz5!t+~ep9conc_aadd!#MX/7is_Some!$H89x01!#X,A9and!#ZV&!sO49SatDivModCZ_mod!#]5%!s,&!$<JC!$C0%5!sOK7!$=DH5!#?Fq!#ie&!#?M~!#?M7ctx_ext!#WVwctx!#3zw3ctx!#}$~!#}$/!vD+!#[v$!tE~!tE-C!#D2/!#]A|optr!#8cvm_prev!#N^y1!u$ynex!#A^v5m!#{7m!#794meta_word!$1O~!$1O/area_rep!#_+0decide!s:0:!s:%_rel!#`t16Specif7sum!$XA7!#pd%f_equal!w[v7a_checkC!$94?;bv_unsign!#Tgk1P3Rnd9rr_secre!z/w6a!{1{8a_nslot!#Ihv<get_!{3$rec!#3?y5!#BU{zeros!#?IJ4!#oY=3Pol!$U>-!$R?53!#@0H!$`:<7div_mod!#qM<div!sC<=mod_pos_bou!$T9-!#xt=!$eZ8!#z&$!#~:n9LiaTuning9zify_don!#yv6!$_J:3!|Axptr_eq!$f5<!#m2&!u}m!$%91writ!#x,n!|`%5c!#y+m!|_4=!vU'!$N+1!yU-6eq!$&Q6!{',!w;?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!tg'!$[W<pro!$-Vl!v=4@!#6'-_upd!ty<!yt&!#NY8or!$Lm-!u98!#=088eq_trans!#3+@neg!#3+$!sM+5!}+$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!$/g-3N!$00A3N!$0--!v,<1!#N;~!#N;/!#A|&!uI$!t]75proj2!xG<!{$+!#Lv~!#Lv-!u#+!$5iF9not!#U$%!$B6~!$B64othe!$&[wghdr!#R'w8s!#iy~!#iy4>r!t=$!z:+!#^;~!#^;-!tD%conc!#k>~!#k>/!u_+!#7-z;lr_lo!x-%!uL~!uL/@!x,-!}@&!#3C59False_in!#O}~!#O}-?r!#pb$!ym'!#oPv!t0%!};x:get!#rt~!#rt4A!vO/!#Z~n3Lib5Frame3ivl!s{t5munch!s}uwmon!#i/{6W_high!yOws!$rV+!u3z?!u3%_disjoint!wBt=!t$'_from!t,tB!#KP'transpor!u9o3Arr@!$D[%!t-{?!$Cw$!t,,!#3%~!#3%+6RMLOCK!#=8~!#=8-RNEED_LOCKS!#Yvy!#oA~!#oA-:RPAGE_SIZE!t@~!t@/8RGOT_SSP!uX~!uX1SSP_GUARD!{Rj!#bw$8rr_guar!$&;v6g!$7W$!#PA:4la!$'[w<g_!$a]$_id!$sTn3Mem5wr_a!#@{v7cellval!#@|w9cell_rea!$'=v!u0+1!w2r8bytes_a!#Ky~!#Ky0!#C$+!#;[s?!yO$!#:Pw!#<d%!vL'!t2,".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Export Rnd.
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
Definition RCTX : Z := 0x5edd0.
Definition RMLOCK : Z := 0x5edc8.
Definition RLIBC : Z := 0x5ed58.
Definition RNEED_LOCKS : Z := 0x5ed5b.
Definition RPAGE_SIZE : Z := 0x5ed88.
Definition RAUXV_CELL : Z := 0x5ed60.
Definition RSIZE_CLASSES : Z := 0x13ac6.
Definition RDEBRUIJN : Z := 0x13aa6.
Definition RSMALL_CNT : Z := 0x13b26.
Definition RMED_CNT : Z := 0x13b41.
Definition RGOT_SSP : Z := 0x2d758.
Definition RSSP_GUARD : Z := 0x5ed38.
Definition RATP : Z := 0x3ead0.
Definition RERRNO : Z := 0x3ea2c.

Definition rget_meta_entry : Z := 0x24b28.
Definition rmalloc_entry : Z := 0x252e8.
Definition rfree_entry : Z := 0x2495c.
Definition ralloc_meta_entry : Z := 0x25010.
Definition ralloc_slot_entry : Z := 0x25658.
Definition renframe_entry : Z := 0x25efc.
Definition rnontrivial_free_entry : Z := 0x24c38.
Definition rmmap_entry : Z := 0x261c8.
Definition rmunmap_entry : Z := 0x262fc.
Definition rmprotect_entry : Z := 0x262b4.
Definition rlock_entry : Z := 0x2c158.
Definition runlock_entry : Z := 0x2c3e0.

Definition ref_reserved : list (Z * Z) := [(0x10000, 0x6000); (0x16000, 0x17000); (0x2d000, 0x1000); (0x2e000, 0x32000)].

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ 0x60000 <= z) ->
  find_segment psegs z n = None.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$o?p%1p%2p%3p%4p'2g0000p,4CE__O1g001X!s4/3:S10Q10g003XS11g0044S12g004RS13O1f0O2g0057S14Q!sG$5QS15f2f1O2S16Q!sS$5nS17Q!s%Q3O1!s$9S18!s3/9O2Q11Q12Q!t1T7g006SS1:!t<+S1;!tC;<!s3/=f2O2!up$78g007VS1>g0086S1?!vX$95S1@Q1?g009US1AQ!s4';4S1B!s4+<SS1C!s4+>2S1Dg00?QS1EQ1?O1O3!s$%S1FQ1>Q!t'&@1S1Gg00@KS1H!s;+mS1If0f4f3O3g00B1S1J!sk&i201lpB0120g00BSS1KQ10Q!vZ%G!s1%g00BmS1Lg00CKS1MQ1A!ub%NO3S1OdQ1Og00DIS1P!sW%!s+$GQ!tP,DeS1Q!s6-EES1Rg00EcS1Sf0f5O2Q1SQ15f5f4O2S1TQ15f0Q!tB$F@S1U!tB+VO!v~'G>S1WQ1?Q1AO2S1XQ!t1,Q1R!sv$LQ1MQ1B!s`%Y!t5+TQ15Q1Y!sF$U!sF+ZO2S1[O2O2Q!s~&BO2S1\!s~<C!s^%]!s~2]!s~'!sF&^O2S1_!s~/CO2S1`!s~<D!s^%a!s~2a!s~'!sF&bO2S1c!s~/DO2S1dQ!xK&n010!s#$20000!s4>!sP11Q!y3-11z!y3$1Q!y-&2Q1<O1S1e!y6,eQ1VO3S1fdQ1fQ!xr&e!xr1!ub69f6!xd+6f5O2S1g!u^$9f0!xR%Q!xB8Y!s^+gQ!wu'!wj7]!sN/!wE&!w:7a!sN/!vm&!vbn!v]4!#40I:!s%$!#5D+S1hO1S1iO1!s$;S1j!w[,jQ1YO3S1kdQ1k!w['j!w[F7!w[+7f6O2S1l!w[%Q1eO2S1m!w_;f0!sa+l!}s&Z!x5'!we9!sU-!we@!sN-!we~!weO:Q1h!wN?nO1S1o!wS,oQ1ZO3S1pdQ1p!wS'o!wSF8!wS+8f7O2S1qQ!wH=Q1j!sW+q!w{$j!|X,!wI9!sU-!wI@!sN-!wI~!wIR!{q>O1S1r!wF,rQ1]O3S1sdQ1s!wF'r!wFF9!wF+!wR$S1t!wFB!sW't!wF%Q1oO2S1u!wJ;f0!sX0f0Q1^!wx'!wP9!sU-!wP~!wP'8O1S1v!vg,vQ1^O3S1wdQ1w!vg'v!vgF:!vg+:f9O2S1x!vgB!sW'xQ!v\=Q1r!sN/5Q1r!{W,!v]9!sU-!{/~!{/-n!zK%y!vb,yQ1aO3S1zdQ1z!vb'y!vbF;O2S1{!ve&;f:O2S1|!veB;!uf&|!veB!sN-5!|%$vO2S1}!vi;f0!sX0f0Q1b!w?'!#<&~!#<&L;!~{?O1S1~!wX,~Q1bO3S20dQ20!wX'~!wXF<O2S21!wX&<!wg$22!wXB<!vV%22!wXB!sN-!wM<Q1y!sN/5Q1y!{g,!wNG1!wNOg00G`S23!zJ&g00HCS24Q11!s8&Q1{O2Q2!vJ$!s>+=!w-&!ve7f!vZ'?f>O2S25!vZ$S26!v]=?!ue&5!v]B!sN-!v]@!sN-5!}=$~O2S27!vatf1!v-&!u_$8Q23Q!ue+9!vL&!s7&Q26O2S2:!v:&@!tr%!sP$;!vy-5fAf@!s@+<!w'<g00HfS2=f1O2S2>!vw;CO2S2?!tB&CfBO2S2@!w'BC!v[&@!w'B!sN,!vx^S2A!v{B5fBfA!v0+Bp-0!}z$0Q1@g00IFS2Cg00J2S2Dg00J^S2E!#Wh$KGS2F!s1%L0S2GQ!s%$g00LOS2HO1O1S2IO1O2Q!sX$Q!sS$!sK$H!s<%!s6%HO2O3S2JO3g00LnS2KO2S2LQ1@Q2CQ2D!sd1IO2Q2JO3Q2KO2Q1EQ2CO1O3S2MO3Q1>!s5$g00MZ!tg%N8Q10f2O2f1g00NVQ10O1O4S2Ng00O4S2O!s8$g00ORS2Pg00P6S2Q!s;'PaS2Rg00Q@S2SQ2Sg00Q`S2Tg00R@S2UQ!sQ&Q2RQ!sG$Q!sB%dS2V!tO%SOS2W!s1%T2S2X!vw$!#Kf%2S2YQ!s9&3O2S2ZO3S2[g00TUS2\Q!s_'U<S2]!sL$9O2S2^Q!s4&eO2O3O4g00U_S2_O7S2`Q1JQ2SO1Q2P!tk7Q!u&9Q!t}$Q2^Q2\Q2YO4Q!su%a!suBg00V?!t6V[!t6$^!t6&!sSB!uc%=O2!tk0O7S2b!uda!t#%2!wS&!t+$Z!ta'!t#&g00Vc!sj7f4O6S2cO8S2dO8S2eO8O8g00WG!sT,TO2S2fg00Wif0f2Q1KQ1QQ2!#8&&Qg00X[f!z]$Q2=O3dg00YG!xb%Yff1O3O4S2gi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__p!sB%7!~I-!~f$1f0O2S2h!~i&i!#6z%2O2S2jQ1!#6?&3!u#$!#a^'=f3O!sI$k!#am&3O1f3O2f6pB1000!s+%S2l!s5/pB1125!s+$6!s+$7f!#>w0X!#4W,DfCf1f5fAfBO7i287__arith!ug$8!#?V<2=!w4$S2mQ1XQ!#5`<ei292l0!v4$9f!~Y%ZDS2nQ2BO1S2oQ23!#8<'p!#9A&!s6$Q2?O2S2q!#8^%DO2S2r!#9f,jfEO2S2s!#=dDGfFO2S2tQ1uO2S2u!#97<G!#8g%t!#97A!sN,!#97]!vD,S2v!#9%%j!ty%wQ23Q!u#+x!#<~&!s7%Q2!s<$y!uT&H!t\%!s:$z!#<~/IfH!s@+{!vE:2>!v&;KO2S2|!t3&KfJO2S2}!v6BK!v6&}!v6QS2~!v9<30!#<<'JfI!uF'31!#<<-Q2CQ2L!#:R,32!#:P&Q2NQ!#:%%!#4yX!#6O$W!#5,,jO2S33!s4'o!#8y$!#7}$34!#7}DZ]S35!t@9`O6S36!si,eO8S37O8Q2fQ2g!#4T$!#4H$!#4?$!#47$!#4/$!#4#52h!vK&8!v_$6!#4+$39g00[AS3:!#3E%3;Q!#3H&S3<!#3KI\!wi/=fLfKf1f9fIfJO7!#3C?2mQ1\Q!x_?>ei2:2l!#6I$:f!vD$nQ31O1S3?Q23!z['3@!{Q'!s6$Q2|O2S3A!z}&LO2S3B!{v-rfMO2S3C!#36DOfNO2S3D!{S$S3E!{V=O!{V%3D!{VQ!ud/F!{E&r!tC%GQ23Q!tI+H!u3&!s7&Q3EO2S3I!tv&P!tN%!sP$J!~X0QfP!s@+K!~X>!uL9SO2S3L!t3&SfRO2!uUCS3M!uX=N!}w+RfQ!te+O!zi,!}d~Q1rO2S3P!s4'v!}d0Q!|y+!|tb!uH$RQ!|LL`!v>/SfTfSf1fAfQfR!|LF`Q!w4?Tei2;2l!#?}$;!|L+OO1S3U!|L$!xO&V!yE'!s6$Q3!|?$W!xq&TO2S3X!yj-yfUO2S3Y!|LEWfVO2S3Z!yJ$S3[!yM>!u-/\!y<&y!se%]!{n$!sk'^!{n'!s7%Q3[O2S3_!t@&XfW!za&S3`!{n0YfX!s@+a!{n>!tnFb!{++ZfY!s{+c!{+~!{+/yO2S3d!s4'~!{+0e!{+j!uH%f!{+Md!v>/gf\f[f1fIfYfZ!{+F!w9Fhei2<2l!#[5$<!{1+cO1S3iQ1K!t%,!sZ&2S3j!#F2>g00[^S3kO2S3l!tQHmei2=2n!tQ%=f0O1i2>1bi2?1ri2@1nn11212>12?0002111201112@!uv$>!s+$?!}A2]O1S3nQ3^Q3_Q!zo+!z^<1RQ3kf!uS$o!u&Hpf1Q!zW/!#AM%!z\N!#@-:!zs?3d!#R@03qO!#@X,!t6:!sHD!#Q?-cO8S3rO8S3s!{M\1y!vh%tQ!#A5&Q3;Q2kf5!#A7&u!s/'v!{lJJ!zB13S3w!{q$5fIfYO6!{o%S3x!xM?!#Mc$3y!xNHze!yg-3iQ!t%B!{U%{!t%H|ei2A2n!vd%Af0O1!{FL!|'$n10!sT'1!sT;!t{:3l!#:xB}ei2B2n!#:x$B!tk21!tk@!#Dt+GO1S3~Q3HQ3IQ!#Al'!#A[;3o!tdB40f1Q!#@[-!||~!||/P!||141!||-!|-_r!|-$42!|--!{oK!z71X!#=3%TfS!#DnD!vo/3fTfSf5fAfQ!|L+44!wf;y!wfC5e!xp-3UQ!sq={!sqC6e!{P/!z9JB!{~f!#MF?47ei2C2n!#MF$C!tkP9!{~'2wO1S48Q2xQ2yQ!#VF'!#V5;3o!tdC9f1Q!#TT/!{~~!{~-3!{~2:!{~jj!{~%;!{~dB!{~&LfKO2S4<!#YHAL!#Pp$4<!#Pp[4!#TL$5f9fI!|_,>!|_>!xGA?e!yQ-3?Q!sq={!sqC@e!#7rUC!|_f!#c9AD2n!#c9$D!thP0!|\+8O1Q29Q2:Q!#uy'!#uh;3o!t^Af1Q2BQ2pQ2qQ!#d/'2sQ2vf1Q2w!}i630!}222M!},N4:Q!#BsB!#or,dO8S4A!|fOS4!#u`,4;Q39!|o$!#iT%2O2!#Bj&!#Bg%4C!|v;S4Df0Q3!{F,J!{F'Q3>!#8E/?Q4BQ!sT$4!sT747e!#6;[!#637!#5T%Q3@Q3AQ!#\u'3CQ3Ff1Q3G!#?g53N!#?01!w|Q1!wZ+!wUSE!wU-2Q!w5?Ff0Q!#WU%5fAfR!w5,T!#Ej/UQ4EQ!sT$!#=d,!sT-}!~VW!x9&!#CB6!#Bc%Q3VQ3WQ!#W^'3YQ3\f1Q3]!#N'53b!#M=1!w5P3q!w5\G!#V1,t!w5@Hf0Q!#S^%5fIfZ!v_,h!v_%!#Rr$3iQ4GQ!sT%w!sT7m!#@F8!#QfF!#Q^7!#Pp%Q3jQ!#KS2!#>-u3e!#PWE!#>i9a!#><-rO8S4I!#>AX3f!#>7+2j!#>C,!#P=&4J!#>L=!w]&1fM!#Ox+Q3|!vY%!#M}z!#Fx2!wawQ!v~-!vy\R!vm,!vd@!#3R%1fE!#J8+Q!#Hc~!vd$!#@}1!vdw4!vdg8!vdK!#qc&=!#D=+Q!#Bh~!#Bh=y!#BhA!t4$!#B4%o!w@`!w#e2i!w#J!#Iq;2r!#Iq%DfCO2S4K!$:+AD!#Iq%K!#JAA!sN,!$#sg!$+B+!y5+!#IV<!x,E!#B2PD!yiMbf0O6i2E1H!s8$EQ1af0!u%&EQ1^!s3/]!s3/Z!s3/Y!s3/V!s3/N!s3/!uw-IQ1Ff3f2O3!ua-g00\>g00^8O6!sT1g00_Z!sV4i2F2H!$bi$Fi2G2Hn!s2$G!s+$@!s+$1i2H<CEIL_RANGE__!tZ$Ho").
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

Definition rsec (d v : Z) : Z := if d =? 0 then v else v + bv_unsigned rr_secret.

Definition rctx_head_cells (st : mstate) : list cell :=
  let c := ctx st in
  [C8 (wz (rsec (c_init_done c) (c_secret c))); C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
   C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
   C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
   C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].

Section MREP.
Variable st : mstate.
Variable m : word -> option byte.

Definition rmrep_ctx : Prop :=
  rw_cells psegs m RCTX (rctx_head_cells st)
  /\ u64arr psegs m (RCTX + 80) (actives st)
  /\ u64arr psegs m (RCTX + 464) (usages st)
  /\ u8arr psegs m (RCTX + 848) (unmap_seqs st)
  /\ u8arr psegs m (RCTX + 880) (bouncess st)
  /\ rw_cells psegs m (RCTX + 912) (ctx_tail_cells st).

Definition rmrep_globals : Prop :=
  rw_cells psegs m RMLOCK [C4 (wz 0)]
  /\ rw_cells psegs m RNEED_LOCKS [C1 (b8 0)]
  /\ rw_cells psegs m RPAGE_SIZE [C8 (wz 4096)]
  /\ rw_cells psegs m RGOT_SSP [C8 (wz RSSP_GUARD)]
  /\ rw_cells psegs m RSSP_GUARD [C8 rr_guard].

Definition rarea_rep (a : aptr) (ar : area) : Prop :=
  rw_cells psegs m (conc st a) [C8 (wz (a_check ar + bv_unsigned rr_secret)); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)]
  /\ (forall k, 0 <= k < NSLOTS ->
        rw_cells psegs m (conc st a + AREA_HDR + META_SIZE * k)
                 (meta_cells st (get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k)))))
  /\ rw_cells psegs m (conc st a + 4064) [CB 32 (zeros 32)].
Definition rmrep_areas : Prop :=
  forall a ar, (s_areas st) !! a = Some ar -> rarea_rep a ar.

Definition rgroup_rep (b : aptr) (gh : ghdr) : Prop :=
  exists w8 : byte,
    rw_cells psegs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Definition rmrep_groups : Prop :=
  forall b gh, (s_groups st) !! b = Some gh -> rgroup_rep b gh.

Definition rshadow_rep (rid : N) (r : region) : Prop :=
  wr_at psegs m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) ->
       cell_read (get_shadow st rid) o = Known v ->
       bytes_at psegs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
Definition rmrep_shadow : Prop :=
  forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> rshadow_rep rid r.

Definition rregions_wf : Prop :=
  s_reserved st = ref_reserved
  /\ (forall rid r, (s_regions st) !! rid = Some r ->
        0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r
        /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
        /\ ranges_free ref_reserved (r_base r) (round_up_pg (r_len r)) = true)
  /\ (forall rid1 r1 rid2 r2, (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
        r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1)

  /\ (forall a ar, (s_areas st) !! a = Some ar ->
        exists r, (s_regions st) !! (fst a) = Some r /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0
                  /\ r_kind r <> RKGroup /\ lr_lo r <= r_base r + snd a)
  /\ (forall b gh, (s_groups st) !! b = Some gh ->
        exists r, (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0).

Definition rmrep : Prop :=
  rregions_wf /\ rmrep_ctx /\ rmrep_globals /\ rmrep_areas /\ rmrep_groups /\ rmrep_shadow.

End MREP.

Definition rmrep_W (st : mstate) : list (Z * Z) :=
  (RCTX, RCTX + 928)
  :: map (fun kr : N * region => (r_base (snd kr), r_base (snd kr) + round_up_pg (r_len (snd kr)))) (map_to_list (s_regions st)).

Lemma rmrep_shadow_read : forall st m rid r o v,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o < round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v ->
  ov_read_bytes psegs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r o v (WF & _ & _ & _ & _ & SH) Hr Hk Ho Hc.
  destruct (SH rid r Hr Hk) as [HW HB]. destruct (HB o v Ho Hc) as [Hm Hv]. split; [|exact Hv].
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ [b8 v] 0 1 Hm); [lia|cbn; lia].
Qed.

Lemma rmrep_shadow_read2 : forall st m rid r o v0 v1,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o -> o + 2 <= round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v0 ->
  cell_read (get_shadow st rid) (o + 1) = Known v1 ->
  ov_read_bytes psegs m (wa (r_base r + o)) 2 = Some [b8 v0; b8 v1] /\ 0 <= v0 < 256 /\ 0 <= v1 < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r o v0 v1 MR Hr Hk Ho Ho2 H0 H1.
  pose proof MR as (WF & _ & _ & _ & _ & SH).
  destruct (SH rid r Hr Hk) as [HW HB].
  destruct (HB o v0 ltac:(lia) H0) as [B0 V0]. destruct (HB (o + 1) v1 ltac:(lia) H1) as [B1 V1].
  split; [|split; assumption].
  assert (B : bytes_at psegs m (r_base r + o) ([b8 v0] ++ [b8 v1])).
  { apply bytes_at_app. split; [exact B0|]. cbn [length Z.of_nat Pos.of_succ_nat].
    replace (r_base r + o + 1) with (r_base r + (o + 1)) by lia. exact B1. }
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ _ 0 2 B); [lia|cbn; lia].
Qed.

Definition rsize_classes_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RSIZE_CLASSES 96 with Some bs => bs | None => [] end).

Lemma rsize_classes_ro : forall m, mem_inv psegs m -> ro_cells psegs m RSIZE_CLASSES [CB 96 rsize_classes_bytes].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute; reflexivity | unfold RSIZE_CLASSES; lia | unfold RSIZE_CLASSES; cbn; lia]. Qed.

Lemma rsize_classes_read : forall m sc, mem_inv psegs m -> 0 <= sc < 48 ->
  ov_read_bytes psegs m (wa (RSIZE_CLASSES + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m sc MI Hsc.
  destruct (rsize_classes_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite (bytes_at_read psegs m RSIZE_CLASSES rsize_classes_bytes (2 * sc) 2 B) by (cbn; lia).
  assert (Hn : exists n, sc = Z.of_nat n /\ (n < 48)%nat) by (exists (Z.to_nat sc); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  replace (Z.to_nat (2 * Z.of_nat n)) with (2 * n)%nat by lia.
  Ltac solve_bytes := vm_compute; f_equal; repeat first [ reflexivity | apply f_equal2; [apply bv_eq; reflexivity|] ].
  do 48 (destruct n as [|n]; [solve_bytes |]). lia.
Qed.

Lemma rmrep_meta_chunk : forall st m g,
  rmrep st m -> meta_slot st g ->
  rw_cells psegs m (conc st g) (meta_cells st (get_meta_rec st g)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR (a & ar & k & Ha & Hk & ->).
  pose proof MR as (WF & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (_ & SL & _).
  destruct WF as (_ & _ & _ & WA & _). destruct (WA a ar Ha) as (r & Hr & _).
  rewrite conc_aadd by (rewrite Hr; eauto).
  replace (conc st a + (AREA_HDR + META_SIZE * k)) with (conc st a + AREA_HDR + META_SIZE * k) by lia. apply SL. exact Hk.
Qed.

Lemma rmrep_group_read : forall st m b gh,
  rmrep st m -> (s_groups st) !! b = Some gh ->
  ov_read_bytes psegs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes psegs m (wa (conc st b + 8)) 1 = Some [w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b gh MR Hb. pose proof MR as (_ & _ & _ & _ & GR & _).
  destruct (GR b gh Hb) as (w8 & RW & Hw8). split.
  - rewrite <- (Z.add_0_r (conc st b)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (pw st (g_meta gh))) 8 _ RW); reflexivity.
  - exists w8. split; [|exact Hw8].
    apply (rw_cells_read_at psegs m _ _ 8 (C1 w8) 1 _ RW); reflexivity.
Qed.

Lemma rmrep_area_check_read : forall st m a ar,
  rmrep st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes psegs m (wa (conc st a)) 8 = Some (le8 (wz (a_check ar + bv_unsigned rr_secret))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a ar MR Ha. pose proof MR as (_ & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (HD & _ & _).
  rewrite <- (Z.add_0_r (conc st a)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (wz (a_check ar + bv_unsigned rr_secret))) 8 _ HD); reflexivity.
Qed.

Lemma rmrep_ctx_secret_read : forall st m,
  rmrep st m -> ov_read_bytes psegs m (wa RCTX) 8 = Some (le8 (wz (rsec (c_init_done (ctx st)) (c_secret (ctx st))))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m (_ & (HD & _) & _).
  rewrite <- (Z.add_0_r RCTX). apply (rw_cells_read_at psegs m _ _ 0 (C8 (wz (rsec (c_init_done (ctx st)) (c_secret (ctx st))))) 8 _ HD); reflexivity.
Qed.

Lemma rsec_init : forall d v, d <> 0 -> rsec d v = v + bv_unsigned rr_secret.
Proof. intros d v H. unfold rsec. destruct (Z.eqb_spec d 0); [lia|reflexivity]. Qed.

Lemma wz_mod64 : forall x, wz (x mod 2^64) = wz x.
Proof. intros x. apply bv_eq. unfold wz. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_mod. lia. Qed.

Lemma rsec_range : forall x, 0 <= x mod 2^64 < 2^64.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.

Lemma rreserved_disjoint : forall b n, ranges_free ref_reserved b n = true ->
  (b + n <= 0x10000 \/ 0x16000 <= b) /\ ((b + n <= 0x16000 \/ 0x2d000 <= b)
  /\ (b + n <= 0x2d000 \/ 0x2e000 <= b) /\ (b + n <= 0x2e000 \/ 0x60000 <= b)).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$EOp%1p%2p%3p%4p'2g0000p,4CE__O1g001X!s4/3:S10Q10g00@1S11g00DeS12g00a1g00bPf1f0O3g00HfS13!s0$dDS14Q11Q!sN$EES15g00d]S16g00EcS17g005QS18f2f1O2S19g0044S1:g005nS1;Q!s%Og004RS1<O1!s$9S1=!s3/>O2Q17Q18Q1>Q1:!t3M6SS1?Q!t6'S1@!t=;AO1S1BO2S1Cf2O2O2S1DQ15Q16!tG$9!tDMQ1?!s%$;!tE-EO1S1F!tJ9!sH%G!uX,G!t:L?Q1E!s{?HO1S1IO2S1J!uK%!uHX?Q!u1?O1S1K!u3,K!s}$=O1S1LO2S1M!tG=H!sc%N!sc,N!w+R@!te?O1S1OO2S1P!tQ'3O!xH&Q!s4%3g00e:S1R!{`%Q1D!s<$!s4'Q!s4$O2S1SO2g00eUS1T!sC'!uE+8f3f!s{$UQ!ze+Cf!t9$S1V!sO-UQ!xS+J!sF'W!sF1!vf'M!sF%!sC1!vF'P!sC'!sj&XO2S1Y!uH&Q!uC,V!s7$S1Z!s7'Y!s7&[O2f0O3i205lemmapB0120g00fFS1\!u|$Q!sI$2Q1SQ14Q1[!s}-W!vB0X!vB+]!vB$fgS1^p-0!s%%i211BpB1121Q14g00gbS1_!sB%!s7%hIS1`O4S1aQ1Rg00hgS1b!sf+!sa%pB1000Q!s_'!s>%!s8$4Q!st-Q14O4S1cO4S1d!st%iVS1e!s_2!tZ%Q1aO4S1fg00U_S1gg00jHS1h!sP74g00k;!t3%O2S1iQ1cQ1aQ!sT'!sK%Q1i!s+$`Q1TO8O8S1jO7S1k!vH'!yD'4f!vM$l!yD/4!x?'3S1mg00khS1n!vB+l[!s1+mQO3S1oQ1mO4!zH4l!yw/!sy$S1p!sF1!yw,!sF&q!sF1!yz,!ta+2S1rO2S1s!yx5p!u%&t!s7's!s7&u!yU$;!yo%Q1\!yL$X!yj'RQ1ZQ1]O2!vN$u!sw-q!yr0r!yr+vO2Q!ym-!x4/!sd$!w'45f!wp$w!w'/5!w'-xQ!v~'Q1oQ1xO4!tT-!sk%w!vl/!sb/y!w?4w!vw/!sQ$S1z!sF1!vw,!sF&{!vz&|!s~+}!v:&y!tY-z!sB&~!s7'|!s7%20O2S21!v5<c!sj$e!ss$!u_/yO4Q1}Q21f0O;!wg0qQ1r!wg-m!s+$tQ1v!up%4Q20!tf-{!wo03!tc&2O2S23!wrS6f5O2S24!wr$S25!wu&6O2S26!v<'27!u?027!wx524!wx/6!wx,28!sQ7!wx,!sQ/9!xK324!x'/!sQ$S2:!x'$!sY&;O2S2<!vV%!t9%29!t?,!sR%3Q!v;%=O2S2!u]$?!x$B28!ug18O4Q2<Q2>!s^C9!s^19O4Q2;Q2=!x`%!xb0!zB%!xb+x!z=-~Q2!#;t%!xj$7g0057S2@!uL'5!xo/26Q!}`&2AO2Q!#7g3i221A!s1$2S2BQ1d!z\'fQ1gQ1j!y$37!xk%C!y$&D!y$&7O2S2E!w>&Q!tZ,!#=L/2E!tZ+Ff0!xg4C!y:$S2G!y=&!sz$H!x:+I!sW7!y@,7!y@+!sN7!y=,!sN-2!#?Y$2JO2S2KQ2K!we1KO4O=!#<o'nAS2LQ25Q26!w^,2AQ2?!wN&I!um-G!um0H!um+MO!}7C!sj+!w5%8!u|%N!#6'%!~7-!w=$8!s;&O2S2O!u41O!}<6N!w$&P!w$&8O2S2!#BO&S2R!sW7KO2S2S!w'&!sW$T!sW+U!sW7!w1,8!w11S2VO2S2W!vY&!vK+P!vK0!#C`'2XQ!sR%eQ2RQ2Xf0Q2WQ2W!u]1WO4O6!|H+2LQ2GQ2H!wh-F!s+$MQ2J!|@+U!tK-S!tK0T!tK+Y!wpS9!v;%Z!wp:9!wp-[!u91[!wp%!sv/2Z!#6-%!sm1J!sm0\!wD4Z!wu&]!wu&9O2S2^!wu+_!sW7NO2S2`!wx&!sW$a!sW+b!w~&cO2S2d!vo&\!x+1]!v_0^!tl+eQ!s]%fO!#;OB2\!v-1\O4Q2dQ2f!sC$_Q2ef0Q2cQ2c!sN1c!xi%!xk0SQ2T!xk-O!s+$X!s+$YQ2V!#65,b!u:-`!u:0a!u:+g!xsS:!v`%h!xs,S2i!xv0:!s>+jO2S2k!uI1k!xy6h!xy::!xy-l!s\7K!s\5M!s\0m!x~4h!x~&n!x~&:O2S2o!u%+p!x~&qO2S2r!w&&!tJ%m!y+1n!vp0o!tA+s!sh&tO2S2uO2S2v!y4Cl!vA1lO4Q2rQ2u!s^Cm!s^1mO4Q2qQ2t!sC$pQ2sf0Q22Q22!sN12O4S2w!yo%!yq0`Q2a!yq-[!{s-e!s+$g!#9G%!yy+ig003XS2xQ!y$&S2yO2Q1bQ!#<X7!yb2;!wD%z!yb/{!yb0;!s>+|O2Q2@Q2xQ!sV&S2}Q2|O2g00naS2~Q2{Q2}f0Q2|Q2|!uh1|O4O6!yW4z!z5:!tC'O2!sY7!z28!sYAN!sY5P!sY/!vs'S30Q30!u1030!#=9/oRS31!w2'!wo+@Q2yQ2jO2Q2v!w_&|Q2x!v_&S32!wYA2xQ18f<!sR%3!v{%34!wN0<!wN'35!wN%34!t/&<O2S36O2S37!zm<2@Q2~Q34!uP14O4Q35Q36f0O;!vU333!wc,S38!wf0!t[,9!w6533!wi:<!wi<33!wi:<!wi3S3:O2S3;Q3;!uB1;!wl,Q31!w?&!wf/}Q!wL$3!s9$4Q38Q2x!u['S3!t7$!#7+B!wm%=!w8%=!|B%!wJ%=!tj%>!tb1>!#6h43=!vt/?!vt0=!s>+@O2S3A!sb7!vw8=!vw==!vw:=!vw5B!vJ,x!tv'S3CQ!t\%DQ!sG%eQ3AQ3D!ye$?Q3Cf0Q3@Q3@!up1@!~M$3BQ3B!s?1B!#B%/31!wH'!wp'37!tR&3<Q!ys$3:!#5A&3!wG%!vF$S3E!wwM>!sX%F!ww/>!uj%G!tl1G!ww+2xQ3F!uy&H!wl0!#6#'3IO2S3J!w94F!wl,S3K!wo0!sb,L!wr6F!wr:>!wr1S3MO2S3N!sh+3H!v7&>O2S3OO2S3PQ!sF%eQ3JQ3P!~vCH!u}1HO4Q3IQ3O!~v$3NQ3N!sG1N!x43!w\%!x3+>!th'CQ!wo$3B!x3+K!vy'KO2S3Q!x4M?!uU%R!x4/?!x4%S!tl1S!x40R!}#%!v@%!sW&T!wB4R!w{/U!w{0?!s>+VO2S3W!sb7!w~8?!w~3XO2S3Y!vB&T!tr1!v,$ZQ!t2%[Q!sR%\O!#FVB3T!ur1TO4Q3YQ3\!sC$WQ3[!xO$UQ3Zf0Q3VQ3V!sW1V!}`%XQ3X!s?1X!#Fx131!w}'!xU+G!s+$P!x['QQ!{=$3M!#@,+3V!w?$!vc$S3]!x\M@!sX%^!x\/@!x'%_!tv1_!x\0^!x\/!sW&`!sF1!w0$a!xQ0@!xQ+bO2S3c!xQ4^!xQ,S3d!xT0!sb,e!xW+fO2S3g!vD&!tM'3a!v&&@O2S3hO2S3iQ!sQ%j!xVE`!ul1`O4Q3gQ3j!sC$cQ3i!~BCa!sg1aO4Q3bQ3h!~B%fQ3f!sG1f!xn5!x6%!xm+S!{-03ZQ!xO$3X!xm-d!w;'NO2S3k!xnMA!vD%l!xn/A!x=%!#HB03m!xn0l!xn/!sW&n!sF1K!sF&M!sF'o!x]4l!x]/p!x]0A!s>+qO2S3r!x`&sO2S3t!v7&!t?$!s}+!tE&!ux$uQ!s]%v!s]&wO2S3x!xlEn!uj1nO4Q3tQ3x!s^Co!s^1oO4Q3sQ3w!sC$rQ3v!y1$pQ3uf0Q3qQ3q!sW1q!~|$!#L0$!#Kw331!xI'!y%+_!{X,3i!y/'kQ!|%+!y1-q!wK$!vo$S3y!y0MB!sX%z!y0/B!x7%{!u31{!y00z!y0/!sW&|!sF1!y0,!sF&}!sF1!x1$~!x}0B!x}'40O2S41!xF%4!s'$!#Bn%!t4%!sr+3~!uo&BO2S44O2S45!s\&6O2S47!x|E!#Mr03|O4Q43Q47!s^C}!s^1}O4Q42Q46Q1eQ41Q45!#3JB~!sg1~O4Q40Q44f0O;!y<>!xT%!y;+mQ!|353uQ!xs$!y;,!t6$!$-G%?Qg00IFS48O1g007VQ!s0&MZ!sG%N8Q10f2O2f1g00NVQ10O1O4g00O4!s2$g00ORg00P6S49!s8'PaS4:g00Q@S4;Q4;g00Q`S4<g0102S4=Q!sQ&Q4:Q!sG$Q4<g00V?S4>!sB:R@S4?!sB;dS4@!t~%SOS4A!s1%T2S4B!u`$<O2S4CQ!s4&!$+m%2O3S4Dg00TUS4Eg00U<S4F!sH$>O2S4GO4Q1gO7S4HQ!tH9Q!tC$Q!t>$Q4GQ!sd&BO2O3Q4EQ4C!si&O7Q!uj9Q!ue9!t>BD!t'$!t;%GO2S4I!ty+J!tyHI!sd'I!ty~!ty4KO2S4K!ty+L!tyHK!sd'L!ty~!ty4NO2S4M!ty+N!tyHM!sd'O!ty6g00Vc!sj7f4O6O7!s$%g00B1Q4;O1!uPS!zaCI!vXb!ynCK!t-b!x{CM!t-4!so:!wqC!wh%!$4z1A!$4H,4OO2!t;2!s$&8g00WG!t',<O2g00Wif0f2g00BSQ12Q!#z]$1!$=E$X[f0f!#pT&dg00YG!#4I$Yff1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!#82'!#<V+18f0f1O2S4P!#=x-0!#>v$!sL'4P!#=d-!sC6!#=a+!sC6N!sC&P!sC%f!#@#,!tU-1f2O2S4Q!tU,Gf1!ss2Q!tU,K!sC7!tU'N!sC&!s@,!tR&4O!s@%!#;:%B100!#<h$6!s+$7!s+$8f0Q22fBfCf1O4i297__arith!w6$9i2:1H!s1$:!s+~B012:i2;1n!s1$;i2<1b!s1$<i2=<CEIL_RANGE__!sX$=o").
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x60000 <= b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x2d000 \/ 0x2e000 <= a) /\ (a + len <= 0x2e000 \/ 0x60000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  destruct (rreserved_disjoint _ _ RF) as [_ D2]. pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r). lia.
Qed.

Lemma rwr_in_other : forall st rid a len rid' r',
  rregions_wf st -> wr_in st rid a len -> (s_regions st) !! rid' = Some r' -> rid' <> rid ->
  a + len <= lr_lo r' \/ r_base r' + round_up_pg (r_len r') <= a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len rid' r' (_ & _ & DJ & _) (r & Hr & H1 & H2 & H3) Hr' Hne.
  destruct (DJ rid r rid' r' Hr Hr' ltac:(congruence)); lia.
Qed.

Lemma rarea_lr_lo : forall st a ar r, rregions_wf st -> (s_areas st) !! a = Some ar -> (s_regions st) !! (fst a) = Some r ->
  lr_lo r <= r_base r + snd a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar r (_ & _ & _ & WA & _) Ha Hr. destruct (WA a ar Ha) as (r0 & Hr0 & _ & _ & _ & _ & LO).
  rewrite Hr in Hr0. inversion Hr0; subst. exact LO.
Qed.

Lemma rmrep_ctx_ext : forall st st' m,
  ctx st' = ctx st -> (forall p, conc st' p = conc st p) -> rmrep_ctx st m -> rmrep_ctx st' m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m Hc Hconc H.
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (E1 : rctx_head_cells st' = rctx_head_cells st) by (unfold rctx_head_cells; rewrite Hc, !Hpw; reflexivity).
  assert (E2 : actives st' = actives st). { unfold actives. apply map_ext. intros. unfold active. rewrite Hc. apply Hpw. }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hc. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hc. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hc. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st). { unfold ctx_tail_cells, brk_word. rewrite Hc. destruct (c_brk (ctx st)); rewrite ?Hconc; reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_ext : forall st st' m a ar,
  (forall p, conc st' p = conc st p) ->
  (forall k, 0 <= k < NSLOTS -> get_meta_rec st' (aadd a (AREA_HDR + META_SIZE * k)) = get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k))) ->
  rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m a ar Hconc Hm (H1 & H2 & H3).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (Hmc : forall mr, meta_cells st' mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  unfold rarea_rep. rewrite !Hconc, Hpw. split; [exact H1|]. split; [|exact H3].
  intros k Hk. rewrite Hmc, Hm by exact Hk. apply H2. exact Hk.
Qed.

Lemma rgroup_rep_ext : forall st st' m b gh,
  (forall p, conc st' p = conc st p) -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m b gh Hconc (w8 & H1 & H2).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  exists w8. rewrite Hconc, Hpw. auto.
Qed.

Lemma rshadow_rep_ext : forall st st' m rid r,
  get_shadow st' rid = get_shadow st rid -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros st st' m rid r Hs [H1 H2]. split; [exact H1|]. intros o v Ho Hc. rewrite Hs in Hc. eauto. Qed.

Lemma rmrep_ctx_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_ctx st m ->
  rmrep_ctx st (write_to_mem m (wa a) bs).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$_Lp%1p%2p%3p%4p'2g0000p,4CE__O1g001X!s4-10Vg0122S10g012US11g005nS12Q!s%1g004RS13O1O1O1S14O1S15O1S16O1S17O1S18O1S19g00@KQ10Q11Q14!sT%:O1pB1000g003:S1;g007VS1<Q1:!tV$33g013Qf4!s4$5Df5f1f3g016bS1=g017BS1>Q1:f2O2O1O4g017bS1?f6f5O2g00e:S1@g019SS1Ag00_ZS1Bf6g01:lS1Cg01<XS1Df7O1O4Q!sQ$>OS1EQ!sL%05QS1FQ1Cg0044S1G!us26SS1H!s4$!uy$S1I!v$%!s3%JO2S1Kg01?eS1L!t2+Q!t,&Q!t$$Q!s{1Q!sv&H!s%$!vw+M!s~,O1S1NO2S1Og01AES1P!u4/BdS1Q!t,H2!t0,S1RO1S1S!t3/O1S1TO2S1Ug01D9S1V!u7-!t0CHQ!ss5WO2S1Xg01E\S1Y!ss'A!tzEM!sp3ZO2S1[g01G=S1\!sp%O2!s$%Q1?f8g01HdS1]f7g01IhS1^f6O1f5O3O2f0!tC&8!t@$Df9!w]19Q1KQ1Lf:!s=4OQ1P!s=-Q!s=&UQ1V!s=6XQ1Y!s='A!s:&[Q1\!s:%!t},!t/':!tF&;!tF1:!tF&;!t/1:!tF&!s=5!tF$;!tF-:!tF&;!tF,Q1?f<Q1]f;Q1^f:O1f9!v9'!tC$<!tZ&=!tZ1=!tZ&>!tC1=!tZ&!s=5!tZ$>!tZ-=!tZ&>!tZ/!t,'>!t,&?!sn1>!t,&!s=5!t,$?!t,->!t,&?!t,'Q1?f@Q1]f?Q1^f>O1f=!u_0@!tA&A!t&1A!tA&B!s=4!tA$B!tA-A!tA&B!tA,!sU'B!sl&C!sl1B!sl&C!sl-B!sl&!s:$!u,%DQ1]fCQ1^fBO1fA!u,'!si$D!t$&E!t$1E!t$&F!t$-E!t$&F!t$'!sS'F!sS&G!sS-F!sS&!s:&?fHQ1]fGQ1^fFO1fE!tS0H!sg&I!sg-I!sg&JO!#73$K:fKfGfIQ1=Q!#7O$HO2O1S1_fFfEO6!t]$@g0057S1`g003XS1aQ1FfIQ1_O2S1b!~s4!s%;!#5%'IO1S1c!#3;0!s$3S1dO2Q1a!t+L!t%%cO1S1e!t#AffI!xv%`!t-$bQ1f!t9T!s%+R!s|'g!tCAh!tC%!xO&ag00YfS1ifI!tI&bg01Ln!tQ'!#8C%j!s6$7O1S1kO2S1l!si-@!u6'FfJ!x+,IO2O1O2S1mQ!v_+ffJ!uf/m!uf,h!s@%!tc'Q1ifJ!sA&mQ!t<%Q1?fMQ1]fLQ1^fKO1fJ!y{'!tP-L!tP,K!tP'n!tP/L!tP/n!tP/L!tP3M!sA&FfM!s|,L!s|%!tc+!sS'N!sS+N!sS,M!sS-Q1?fQQ1]fPQ1^fOO1fN!u6'!sg$P!sg+Q!sg,P!sg-g0078S1og01MKS1p!sI$pg01MjS1qg00LOS1rg00L0S1sQ!s%~!s%Vr!zS?!yz%t!sIEu!sIEvO2S1wO2S1x!v<$0@1S1yQ1pf0Q1vO3i201npB0120S1zQ1oQ1pQ1vQ1zg00BSS1{!s7%O2Q1xg01NFS1|!sG$rO2O6S1}!w>$9g01NeS1~!sT$9!wO%OAfUg01P\fUQ1=f0O1O2O2i211i!t@$1S20Q1wO4O2g01R6S21!se&!s>'6Q!tz$!t1%Q1LfT!xm%vO3S22eQ22!u$'xQ1zQ!t['Q!tV1RUg01T0fV!tT,1!tO'3!tO&Q!tJ,3!tJ8PfU!tJ-4eQ24!tJ'>!s+$qQ1rQ1uO2S25O2S26!s<$!w1'uO3!w+&27!s^'uQ27Q!w#&uO2Q26Q1|Q1u!vz'28!{]%!uE':!uE%UIS29g01VdfW!uH6:Q25!uH/:Q!s9'!uH/:Q1VfV!uH%uO3S2;eQ2;!th&26Q27Q!tM7Q!tH$XAfX!tH6<!tH5<!tH8YfW!tH-=eQ2=g01Y\S2>!#;U$Q1]fWQ1^fVO1fUO3S2?!#Id?!s2/!s/%e!|#B2@Q1DfX!#>E'EQ1BQ2?Q1FQ2@Q1JO2S2AQ1L!sI%S2B!sL7NO2S2CQ1P!sL'D!#>d'!sL-TO2S2EQ1V!sL'F!sL7WO2S2GQ1Y!sL'H!v%&!sI,ZO2S2IQ1\!sI'!tt$KO2S2LO2S2M!|V$Z7S2NQ1BfWQ!u[+fVfUfNg01[VS2O!wS3XO1O2S2P!wV$!sC$;Q1=Q2PO1S2Q!w?$6O1S2RO3S2Sg01\=S2T!si$;!sr%O1Q1=!s`%O!xj%pg01\b!ss+f1!sI$!yH$!t1%pf1f0O3g01]?!s1$2O3i221y!yd$2i231x!s1$3S2UQ2PQ2Q!|:$;Q2Q!yQ$Q2R!s7'RO2S2VO<f0O4S2WQ2SQ!u\3VfY!u\%X!u\3XO1S2YQ!uT%ZQ!uO?2UQ2XQ2Y!tF'Y!tW+!tL$2O4S2[Q2Z!tL19Q1PfZ!tL%\Q1v!tL0\O1S2]!w&$gO1S2^O3S2_!tTD\Q2]!tT']O2Q1vQ2^!s7'^O2S2`O<f4O4S2aQ2_!t_4Lf[!t_%b!t_3bO1S2cQ!tW%d!tWDbQ2c!tF'c!tW+!tL$6O4S2eQ2dg01]bS2f!#=[%YO2S2!uc$h!#>&$!tF$g!t^%iQ!sN&!vT$]!s;%jO1S2k!sS-j!s>%l!sS'!{,$^!s;%mO1S2n!sS-m!s>%o!t$-Lf_!s;%pO1S2q!sS-p!s>%r!t$-Vf`!s;%sO1S2t!sS-s!s>%ug01^GQ1jQ1kO2S2vg01^oS2w!sN$jO2S2x!s\'kO2Q!s?&lO2!#Zc$S2y!s/'z!sN'!s\${g01_KS2|g01_g!t/%f1O3pB0000i242Ha!|2$4S2}Q2{Q2|!sf'!t'+pB1!sF$~f1Q1{g01`Kg01a1!t4'O2Q2xeO1S30Q2yQ1;g00?QS31g00IFS32O1Q1<Q32O1g00N8S33Q1;f1O2g00O4S34!x{$g00ORS35g00P6S36!s;'PaS37g00Q@S38Q38g00Q`S39g00R@S3:Q!sQ&Q37Q!sG$Q!sB%dS3;!t[%U<S3<!z@$i!tB$TUS3=g00T2S3>!s>$3O2S3?O4g00U_S3@O7S3Ag00B1S3BQ38O1Q3AO8g00WG!t>,9O2S3Cg00Wif0f2!v;$0DeS3Dg00HfS3EO2Q1yQ!s6$X[f0f2O2Q3EO3dg00YG!ta%f1O3O4S3Fi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#<&$8!sr$aQ1if0!#Fu%if1!x008f0fcfBO2i297__arith!sp$9i2:6__sat6!s6$:i2;!s6%5!s6$;!s<'<5cstr3!s5$<i2=!s5$2!s5$=i2>!s5$1!s5$>i2?!s5$0!s5$?i2@4cstr!s4$@i2A2L!s@%A!s+5S3GQ!#7$%!#5`$!#4,$eQ2dQ2hQ2iQ2kQ2lQ2nQ2oQ2qQ2rQ2tQ2uQ2vQ2zQ2}Q2~Q!zJ'Q1;Q31Q!zC2MZ!s>$!zF$2O2f!zW$V!xE$O4S3HQ!zR&Q35!yu7Q!z49Q!z/'SOS3I!t0$?Q!yx&!#O`%2O3S3JQ3=g01aR!sI$!zX%jO2Q18O3O4Q!z=%KQ!z8+KO8Q3CQ3F!y0%!x|%!xs%!xk%i2B4__x2!s4$B!ul&!#Li$0f1O2S3L!#MH%!s:$1f2O2S3M!~B38!s+$Bf0!#ME+bO2O1S3NfcfAO!xh%9!x}%!y1/!y$%!xw%!xn%!xe%!x]%!xW=Og01b5S3P!#P}'Q2@!tK$s!s%~1sQ1v!#Cc@!s$ES3QO1S3RO2S3SfVO2S3T!v}&V!v],U!#S8%3UQ2@O2S3VO!#S1&2A!s\%WQ3VO2g01b`S3XQ3TQ3VQ!s<$Q2T!x9-;f0!#@[$!s4%!z#$1cHQ1a!#A2%!~g%!xr%3S3YQ3SQ2Ag01cfS3Z!sp'!s%/F!s|0!s19F!sS'{!t@%dLS3[!tN+doS3\!yi%0O2O4O2i2C1m!sc$C!#Kt%3]Q2@!xF$!#=z$@O2Q3RQ1Jg01eSS3^!#>]&!s%%=!s%$!t[9p!sj&!#JW&!ub'_Q3QQ1J!sD'JO2O<OBfVfV!s9%!w0%`O<g01f8S3a!w&$VQ1{p-0!wF$O3O6!#3|jp-0!uC&!#4#1Q!#3_Cg0102!#:o9Vc!s?7f4O6g00V?S3b!#4YSQ3JQ3=!#41&fO2!#4+%!s[B!sU%hO2!sc$?!s[&O7O7S3c!#4e+!t^WI!t/,!|?%d!t='J!#6:$e!tB0!uTHd!to,!#6FA!#6>$i2D4__p!|^%D!x<,1@f!}s'3L!#]~-0!#]~$S3f!~:,1!sD%3M!u>$!#6e6!s+$Df0!#_Q+cQ3NO2!#_B-cO2O2Q3NfcfFO4S3g!#7$$i2E!#=7$8!s6$Ei2F!s6%7!s6$!uV%E!#7<XO4!#731g01f^S3h!#RL&1O1O2fVO2!|G$eO:Q2>Q2BQ2Mg01h:S3i!#PI%!#R[&fVfUfJQ3GQ3O!#[e,p!t6-Ag01iVS3!#dD$4O1S3k!~D+S3lO2fW!#:]'W!#6^+V!#6^&mQ2A!w,%0120Q!#9H/AQ3jQ!sv$Q1vO1S3nO2S3oO2S3p!~x%q!wq$U!sj$S3rO2S3s!sg62^O2S3tO2S3u!s_%vQ3rO2Q3XQ3qQ3rQ!s7$!#7^=3YQ3pQ3uQ!#77^3]Q2A!v}$!#6O$AO2Q3oQ3t!s|93j!s|E!sJ$!s%$!sy$!#80&Q3\Q3j!#8'+!#7~-Q3k!vs$!sW%kO2Q3nQ2^Q!#7vM3_!#OS,OBS3w!#7[%3`O<Q3a!vp$r!#7L&r!#7L~!#7LOQ!#5<heg01j3Q!#5G'!vc%!#5R$^!#5D$xO3!#5FTe!#5FQ!#5>2!#4u'3u!#4u-A!#4u>Q!#4I&!#4%,!#45b3se!#St+XO1O2f3O6!#3v%DQ2LQ!#3q'!#_$&fVfUfF!#3q?CQ!#3U-3mQ2C!#3?:CQ!#3+$y!~K%z!#3+&CO2S3{O2S3|!sT1!~y$}!sT%~Q3{!~y&zQ3{Q!s7$!~yByQ3}!~ydC!v,$!~y%C!~y,!|j4{Q3{!|j'{!|j~!|j~!|j=!s+%!#>{'N!|]$40Q!|`X40!|`l}!|`/C!|`~!|`9|!|`+!#h?$2f2!|`+FQ2Kg01jVS41!|e&!#hA&!|e$B!|e1u!|e1E!#=E'!|i/E!|i;EQ1=Q1uO1S42O2S43!|C$44!|q'EO2S45O2S46!s\02RO2S47!sT%8Q45!|q%44Q45Q!s7$!|qA43Q47!|qdE!u7$!|q%EO2Q42Q2R!#;@R!#ft'S49!}R245Q45!}R&45!}R~!}R~!}RLT!}R%:!#;A&!xP$;!}]W:!}]k47!}]/E!}]~!}]846e!#g`+!}]%1!}]+HQ2JQ!}X+!#rM&!}X$>!}X@G!}X8G!}X;GQ!}P%<!|z%=!}P'GO2S4>O2S4?!sT0!w~%@!sT%AQ4>!}P&=Q4>Q!s7$!}PB<Q4@!}PdG!u^$!}P%G!}P+!|o5>Q4>!|o'>!|o~!|o~!|oLW!|o%BQ!|dYB!|dl@!|d/G!|d~!|d9?eQ2Pf0!|X%!#z~&!#{S&!|O$=!|O&!{o0!$;G$tO1S4CO2S4D!{I%E!{w'IO2S4F!#`f'!sY&GQ15O1S4!|=$H!sY%IQ!sN$3XQ4EQ4FQ!s7$!{|BDQ4H!{|dI!ta$!{|%IO2Q4CQ4G!#:NRtQ4!|i'4G!#_H,!|b+FQ4F!|b'F!|b~!|b~!|bLZ!|b%J!s6&!v/$!|jVJ!|jlH!|j/I!|j~!|j8!|<23h!$,9&!#[s+4FO2eO:O4!s$'Q1@!$,v,C!$/s9K!$/h'!s>1O!$/Z'!$/10U!$/L'!s>1X!$/>'!tC-[!$/0'!#`P$O2O2eQ1?fXQ2?O2ei2G2L4!u\$Gi2H2L!#oh$Hi2I2L!#uO$Ii2J2L!#uL$Ji2K2A!#an$Ki2L2A!|N%L!#Y8$n20010!s#$12!s/&i2M1H!sK$Mi2N1D!s1$N!sV'1!sV6O2a!#v9$Oi2P2H6!sX$Pi2Q2H5!s2$Q!t<=!t7'R2H4!s2$R!sR+1!sR;S2H!$9-$S!sRET2H!#?2$T!sREU2H!vH%U!sREV2WI!s2$Vi2W2WF!s2$Wi2X3rid!s3$Xi2Y2bs!s2$Yi2Z1!$$d$Z!s+$Ci2[2st!s2$[i2\<CEIL_RANGE__!vj$\o").
Qed.

Lemma rmrep_globals_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_globals m ->
  rmrep_globals (write_to_mem m (wa a) bs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs rid WF WI (H1 & H2 & H3 & H4 & H5).
  destruct (rwr_in_image st rid a _ WF WI) as (D & A0 & A1).
  unfold rmrep_globals. unfold RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H2|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H4|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H5|lia|lia|cbn; lia].
Qed.

Lemma rarea_rep_frame : forall st m a bs ar0 ar,
  rregions_wf st -> (s_areas st) !! ar0 = Some ar ->
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st ar0 + 4096 <= a \/ a + Z.of_nat (length bs) <= conc st ar0) ->
  rarea_rep st m ar0 ar -> rarea_rep st (write_to_mem m (wa a) bs) ar0 ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs ar0 ar WF Har A0 A1 D (H1 & H2 & H3).
  unfold rarea_rep. split; [|split].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - intros k Hk. apply rw_cells_frame; [apply H2; exact Hk|lia|lia|]. unfold AREA_HDR, META_SIZE, NSLOTS in *. cbn. lia.
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
Qed.

Lemma rgroup_rep_frame : forall st m a bs b gh,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st b + 9 <= a \/ a + Z.of_nat (length bs) <= conc st b) ->
  rgroup_rep st m b gh -> rgroup_rep st (write_to_mem m (wa a) bs) b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs b gh A0 A1 D (w8 & H1 & H2). exists w8. split; [|exact H2].
  apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
Qed.

Lemma rshadow_rep_frame : forall st m a bs rid r,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (r_base r + round_up_pg (r_len r) <= a \/ a + Z.of_nat (length bs) <= r_base r) ->
  rshadow_rep st m rid r -> rshadow_rep st (write_to_mem m (wa a) bs) rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs rid r A0 A1 D [HW HB]. split; [apply wr_at_write; exact HW|].
  intros o v Ho Hc. destruct (HB o v Ho Hc) as [Hb Hv]. split; [|exact Hv].
  apply bytes_at_write_other; [exact Hb|lia|lia|cbn; lia].
Qed.

Lemma rarea_conc : forall st a ar, rregions_wf st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar (_ & WR & _ & WA & _) Ha. destruct (WA a ar Ha) as (r & Hr & A0 & A1 & AL & NK & _).
  destruct (WR _ r Hr) as (B0 & BAL & _ & BC & _).
  exists r. rewrite (conc_region' st a r Hr). repeat split; auto.
Qed.

Lemma rgroup_conc : forall st b gh, rregions_wf st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st b gh (_ & WR & _ & _ & WG) Hb. destruct (WG b gh Hb) as (r & Hr & K & B0 & B1 & AL).
  destruct (WR _ r Hr) as (R0 & _ & _ & RC & _).
  exists r. rewrite (conc_region' st b r Hr). repeat split; auto.
Qed.

Lemma rmrep_wr8 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p < round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> ~ (snd b <= snd p < snd b + 9)) ->
  0 <= v < 256 ->
  rmrep (wr8 p v st) (write_to_mem m (wa (r_base r + snd p)) [b8 v]).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p v r MR TK Hr Hk Ho Hgrp Hv.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof (lr_lo_group r Hk) as LRr.
  assert (WI : wr_in st (fst p) (r_base r + snd p) (Z.of_nat (length [b8 v]))).
  { exists r. cbn. repeat split; auto; lia. }
  destruct (rwr_in_image st _ _ _ WF WI) as (D & A0 & A1). cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat] in D, A1.
  assert (Hconc : forall q, conc (wr8 p v st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [|split; [|split]]]].
  -   exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|]. eapply rmrep_ctx_frame; eauto.
  - eapply rmrep_globals_frame; eauto.
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & _).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra) as LRa.
    apply rarea_rep_frame; [exact WF|exact Ha|lia|cbn; lia| |exact (AR a ar Ha)]. rewrite Ca. cbn.
    destruct (N.eq_dec (fst a) (fst p)) as [E|NE].
    + rewrite E in Hra. rewrite Hr in Hra. inversion Hra; subst ra. congruence.
    + destruct (rwr_in_other st _ _ _ _ ra WF WI Hra NE); cbn in *; lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _). pose proof (lr_lo_group rb Kb) as LRb.
    apply rgroup_rep_frame; [lia|cbn; lia| |exact (GR b gh Hb)]. rewrite Cb. cbn.
    destruct (N.eq_dec (fst b) (fst p)) as [E|NE].
    + rewrite E in Hrb. rewrite Hr in Hrb. inversion Hrb; subst rb. specialize (Hgrp b gh Hb E). lia.
    + destruct (rwr_in_other st _ _ _ _ rb WF WI Hrb NE); cbn in *; lia.
  - intros rid r' Hr' Hk'. cbn in Hr'.
    destruct (N.eq_dec rid (fst p)) as [E|NE].
    + subst rid. rewrite Hr in Hr'. inversion Hr'; subst r'.
      destruct (SH (fst p) r Hr Hk) as [HW HB]. split; [apply wr_at_write; exact HW|].
      intros o v' Ho' Hc.
      destruct (Z.eq_dec o (snd p)) as [->|NEo].
      * rewrite cell_read_wr8_same in Hc by assumption. inversion Hc; subst v'. split; [|lia].
        apply bytes_at_write_same; cbn; lia.
      * rewrite cell_read_wr8_other in Hc by exact NEo. destruct (HB o v' Ho' Hc) as [Hb Hv']. split; [|exact Hv'].
        apply bytes_at_write_other; [exact Hb|lia|cbn; lia|cbn; lia].
    + eapply rshadow_rep_ext; [apply get_shadow_wr8_other; exact NE|].
      pose proof (lr_lo_group r' Hk') as LR'.
      apply rshadow_rep_frame; [lia|cbn; lia| |exact (SH rid r' Hr' Hk')].
      destruct (rwr_in_other st _ _ _ _ r' WF WI Hr' NE); cbn in *; lia.
Qed.

Lemma rmrep_wr16 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 2 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 2 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 65536 ->
  rmrep (wr16 p v st) (write_to_mem m (wa (r_base r + snd p)) (le2 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p v r MR TK Hr Hk Ho Ho2 Hg Hv.
  rewrite le2_split by lia.
  change (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256); b8 (v / 256)])
    with (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p) + 1) [b8 (v / 256)]).
  rewrite wa_succ. unfold wr16. rewrite (wr8_mod st p v).
  replace (r_base r + snd p + 1) with (r_base r + snd (aadd p 1)) by (unfold aadd; cbn; lia).
  replace (Z.shiftr v 8) with (v / 256) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  assert (Hd : 0 <= v / 256 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  apply (rmrep_wr8 (wr8 p (v mod 256) st) _ (aadd p 1) (v / 256) r).
  - apply rmrep_wr8; auto; [lia|]. intros b gh Hb E. specialize (Hg b gh Hb E). lia.
  - apply ticks_ok_wr8. exact TK.
  - cbn. exact Hr.
  - exact Hk.
  - cbn. lia.
  - intros b gh Hb E. cbn in Hb, E |- *. specialize (Hg b gh Hb E). lia.
  - exact Hd.
Qed.

Lemma rmrep_meta_store4 : forall st m g (f : meta -> meta) (off : nat) v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  (forall mr, cell_at (meta_cells st mr) off = Some (C4 (wz (match off with 24%nat => m_avail mr | _ => m_freed mr end)))) ->
  (forall mr, cell_upd (meta_cells st mr) off (C4 (wz v)) = meta_cells st (f mr)) ->
  (off = 24%nat \/ off = 28%nat) ->
  rmrep (upd_meta g f st) (write_to_mem m (wa (conc st g + Z.of_nat off)) (le4 (wz v))).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3uyp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000p,4CE__O1g001X!s4-10Vg0122S10g012US11g005nS12Q!s%1g004RS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00@KS1;Q10Q11Q15!s\%<O1pB1000g01l1S1=g01mIS1>Q1>!s?+MKS1?g003:S1@g01ncS1Af5f4O2g020Pf6!s1&22S1BQ1=!s%$Bg022LS1CQ1CQ1BQ1@Q1@g00e:S1Dg00@1S1EQ1;Q1CO1g023fS1F!s`$Cg024:S1GQ1=g024Ng0133S1Hg024lS1I!so$25ES1JO4S1Kg025^Q1HQ1Ig026?S1L!t=$Jg026]O6S1MQ1CO4S1Ng027;S1O!t7$KQ!s?+Pf2g027TS1Qf:O1O6g00G>S1RQ1Cf1O2S1SO3Q1DQ!u2$3XS1Tg00YfS1Uf0O2S1Vg01^oS1Wf0g028oS1XO2O2S1YQ1EQ1=f8g02:IS1Zf2g005QS1[g02;aS1\g01iVS1]g02==S1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g01LnS1bg0044S1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g02>ZS1g!wg$@2S1hg02AKS1if:f0O2f6O2Q1RQ1gg02BnS1jg01RUS1kQ1?Q1@f6g02DFS1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g02EaS1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g007VS1oQ!#3;%G<S1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g0057S1qQ1EQ1?f7g00L0S1rQ!s%gg00LOS1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag02HVS23f:f9f<O3g01HdS24f;g01IhS25Q1[g02J2S26f<f:O2g016bS27f8!vN$1g02KJS28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5!sg%5!sg1EQ1Zf=!sg05O2S2=O2S2>!tT+!sh$C!sh%C!xN?J!wK$F!xN8F!xNaK!t%$G!xN&F!xN,KfH!xN;G!xN/G!xN1JfIfL!xN%K!xN,LfJ!xN%H!xN0G!xNGDQ!#;,'!w&/HQ1Zf@!w&08!wk'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!z>$g013QS2?fPO1!s5%7bS2@fPfO!sF&2L]S2AfO!sF&2NRS2B!sF/PES2C!s7%g02R9S2D!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2?fR!tL$Q2@fSfR!|G%2A!s<+B!s<-C!s2&2D!s/%!tS,!se$TfS!se+S!se+!s<,C!s2&2D!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/@fVfU!tG+V!tG+WfV!tG+!s2%2D!s/%!u+-AfW!sW+XfW!sW+!s2%2D!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/AfY!t9+[fZ!t9+!s2%2D!s/%!th+Bf\f[!sK+!s2%2D!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Bf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Cfbfa!sw%cfb!{9$SmS2EfdfZfVfAfNO5!#`1$U_S2FQ2FQ!#=u'2F!#91%H!s=$G!#_?$Q1LQ2FO4S2GQ1O!s:3Hg02W;S2I!s?$@f[O3S2Jg02WXS2Kfe!#9k&2Ff0O2S2L!#4B%EQ1@Q26fe!wG%[g02Y5S2Mf0O1g02ZOS2N!sy/O!#4|/Q2!}u%!s4$[Q2OQ!#]s%!s%28!v9$!s$+S2PO2S2Qg02ZlS2Rg02\KS2Sf0!sD%T!s{&E!#bF$]dS2UQ2OQ!s]%VQ1U!tR$g00ZDS2WQ1Eg02^DS2Xg02__S2Y!u5&a9S2ZO3S2[!zM%1W!u'$!uT$O2S2\!uz-!s>'!t4$!t1&!uL%!s=&TO2S2]g02bTS2^!#gX'O2S2_!{3%S2`!}$'O2i2N1!#aX$NO2Q1BQ!xT@2GQ2HQ!x,+\O3S2aQ2Kff!x$$!wv4ff\!wv$!tl+N!s`/b!wl2b!wl0b!uY%!w,0!uv$!s?%S2c!uu%!uD/!u?%!{}&dfcff!{}%e!{},ffd!{}%b!{}0a!{}/!uvK^O3S2dQ2Kfh!uv9h!}|$!uv6!s`$e!uv2e!uv0e!uv;!s?%S2f!uv5!u-J_O3S2gQ2Kfi!}$-!y:$h!u82i!#3n$!u8$1!u8/!sj$i!u82i!u80i!u8&RQ2Sf!|a&j!uD3!sK%S2k!|>'Q!|9$Q2XQ2Y!tA%!|&$l!|&21!{:%m!st1!ts&!|&5!s=$jO2Q!{z2n!{z'o!vb,!yT$hfgfj!yT%i!yT,jfh!yT%f!yT0e!yT-!wFFaO3Q2Kfk!wC-3O2S2p!wC2lfb!wC+4!wC/bO3S2q!wC2q!wC0q!wC/4!wC%r!wC3!sK%S2s!wC84!wC+t!wC24!v[%u!wC34!wC9!s=$rO2S2v!wF3w!wF'x!{&3!ux$mfc!ux+5!ux/cO3S2y!ux2y!ux0y!ux/!#tw$2z!ux3!sK%S2{!ux85!ux+|!ux25!u5%}!ux35!ux/S2~!u{,!s@$zO2S30!u{231!u{&3!zA1lfkfn!zA%m!zA,nfl!zA%j!zA0i!zA2!v]$ofe!v]+7!v]/eO3S33!v]2!sC'fO3S34!vj/34!vE%35!vm&8!vm$36!vm2!sN+7!vm88!vm'38!vm28!v#%9!vm38!yg98O1Q!tK$!vg2:!vg';!yb-!uS1gO3S3<!uS0<!y?/9!uP%=!uP3!sK%S3>!uP89!uP+?!uP29!th%@!uP39!uP99O1Q!tK$!uP2A!uP'B!y7-pfofr!y7%q!y7,rfp!y7%n!y70m!y7/!v21iO3S3C!|K0!sA'jO3S3D!v?/<!v?%E!v?3!sK%S3F!v?8<!v?&!v<2<!uT%G!v<3<!v<9<O1Q!tH$!v<2H!v<'I!xd/!u=-kO3S3J!u=/=!u=%K!u=3J!tF/!u:1=!u:9=!tR%L!u:3=!u:9=O1Q!tE$!u:2M!u:'N!xN+tfsfv!xN%u!xN,vft!xN%r!xN0q!xN2!ut-mO3!uq/?!uq%O!uq2!sU+n!sU'!u{7@!u{9@!u;%P!u{3@!u{9!s=$!t[$@!t[%Q!v/5!#R-%S3S!tw;o!tw?A!tw+S3T!tz0A!t-%U!tz3A!tz9A!tz+A!tz%V!tz5!#QI%S3X!x%&xfwfz!x%%y!x%,zfx!x%%v!x%0u!#7b4!u\-q!u\?D!wU9D!te%Y!uY3D!uY9D!uY+D!tY$!uV4!#Rf%S3[!tO3E!w,-\!tR0E!so$!tO2E!tO9E!tO+E!tO7!tJ%]!vz&|f{f~!vz%}!vz,~f|!vz%z!vz0y!vz-!u-/G!u-&S3^O1S3_!u10H!u17H!u19H!u1+H!u1%S3`!u47a!t00I!t07I!t09I!t0+I!t0'b!t03!v9%p+01Ap+01@p+01C!vB$p+01B!vE+!s>$!sM$!vK%~!vK0}!zG/!ty'K!ty7L!ty9L!ty+L!x69!sn3M!sn9M!sn+M!sn7!ud,Ep+01Dp+01G!ud+F!ud0G!sM$!ud$!v3%!ug-!v:$!}38MfO!th9P!th+P!wS'c!tk1g02d5S3dp+01J!wS$f{fQfffsfMO7Q1Tg02ehS3efQO1!s|&QO!#B{+!sY$O3O2O2g0078S3fQ1=Q1Z!w}$Q!#f8-x!yq%gO2S3h!sK$!u7%!uo$Lf0O2!u~,L!uc%2S3i!sj0y!z_'jO3i2O1gpB012OQ3fQ1@!se,Kp!yK&!t<%k!sC$EQ1@f0Q!sa%P1z!sa$Pg00BSS3lQ1@Q3kO2!sh'Q3h!v<$gF!vL&!s~,Q3g!t?$!#MO&RQ2FfRO2S3m!s;'g02hh!#[`%i2Q1o!t;$Qg02i=S3n!#W_&E!sk2SO2S3oQ2LO3i2R1x!s\$RfRQ3l!sP+3mO2O4!#Nm:!uo%3Q2!ty$KO1O6fNO6O5O!uM$IfoO6!w?0!sN$IO2Q3kO3Q!ti,D!tl0!t;=C!t;+MO1O6S3p!#VX+TQ3e!#jw$!w_'M!td%!{F'I!zR%!#Os/3qQ27g017BS3rQ1<!{c,!#4a%O1S3sO2Q2]O2!sZ$UQ3s!y-%!#YK&fS!wg$?Q1v!s+$!uC03p!w4&TO2S3t!tz/TO1Q!t\6!#]r$!{d&T!|b+T!|b'u!tW+!sR'!t[-Kg01Y\S3v!voJBO3S3w!vr&LO1O6Q3oO3S3x!tv,S!vr/!|:$JO2S3y!vu&H!te%z!u?0zQ27Q1vO1S3{!uC+S!uC+S!#>m$|O2S3}!vw,{O2S3~!}&$40f!|w-!}O&c!$HI-6SS41!$A}&42O1S4!s2&4!}v$!#cO,41!$BP,45O1S46O1S47!s7%8!~H'Q!#~5%!we+1[f0!yT049!u]/49!u&$Q!wZ$!u/%!~F%!#3%,!um&N!w:0!t98!t<%1[Q!u7%48fz!v%%:!{%24;!tS0;!tS;!#r_&!wl$!#rb,!s6&2!zK3!tQ$!z7/N!}00O2Q!tY5!#P>/4<!tY4fl!tB,I!tR%!#7[-D!uf0{!uf%=O2S4>!#7[2O!#7[0Op!#:[%!sg/|!{s&!uO-W!uO2W!uO2F!wT%!sk-}!x{&!u^%L!u^%?!u^0?Q!{=-W!{=+W!}Z&4@!uv+i2S2HGpB112S!#95$S4A!uN0NQ4>!uO/N!v6$O2Q4=O2O3S4B!#3e%2!$E=$!#yf4p+01Qf0O2S4Cf1O!#yl61!#ylCS4D!#yo>p+01Rf0O2f2!t#%p!#7'%!#yu$!sE$!wl'1!#y{-!wN'Y!wN2Y!wN2HO3S4!x>2p+01@!wT+f2!tv%F!wQ0F!wQ/Y!wQ+Y!#7e%!wN,T4Hupd!te$Ti2U3Hat!s3$U!w]$LS4G!vz;P!vz%!|Q$!v{2m!#oY$O1S4IO2S4J!vb=4C!x0$!vZ'L!s\%K!v]+Q!xk$!#o@%4L!$Bk+1b5S4!vh-X!vh2X!vh2GO3S4N!{;2!u{$O2S4OQ27Q2!tJ$PO2S4QO2S4R!vo-Q!#7-$4S!t,/!vr$X!y@'TO2S4U!vx$S4VO2S4W!tm44OQ44O2S4XO2S4Y!t/-XQ1cQ14O1S4ZO2S4[Q!sw%\!#8U%!s<%]O2S4^O2g02iWS4_Q4RQ4VQ4YQ4^g01\=S4`Q!$;4%TQ1@f0!#@N$!s4%Q1@g01cHS4aQ1Tf1f0O2O1i2V1y!sM$V!sS%S4b!u%'!s,'!#Bz$!s3$O2S4cQ4QQ4Xg01cfS4d!t@'!s%/[!tL0!s19[!sS&!t,$g01dL!ts+doQ1[!tp&4O2i2W1m!s]$W!#=h$S4e!vk$O!tj&4OO2S4fQ4PQ44g01eSS4g!~E%!s%&27Q27!tX;?!sm&!#>{&!v#'hQ21Q44!t3'!x%$iO<S4jOBS4kO<Q4_Q!xc$Q4\Q4]Q!wE=4bQ4SQ4[Q!vN_4e!w@%Q4kQ3{Q4ZQ!u\N4hQ1vQ4Z!uD'ZO2O<S4lOBQ4TQ4T!s>'!z6$mO<!uCA1UQ1U!sY&1UO2!t^'lO<S4nO6O6g02j@S4oQ4NQ2PfLO3S4p!{5&2!|u$q!s4'UQ4E!s:&r!$3m&S4sg01^GS4tQ1dQ1eO2S4u!#Pv%1dO2S4v!sf&1eO2!s?'f!sf,w!s/'x!sN'!s\$yg01_KS4zg01_gS4{!t,%f1O3pB0000i2X2H!$]Q$XS4|Q4yQ4z!si'fO2S4}!$5T'!sI$~Q4oQ2Mf[!#Oj%S5!#db'!s;$O2Q!ub/2Mf]!sP&!$6R0S51f2Q3lg01`KS52g01a1S53!u2'O2Q4veS54O1S55Q4w!y]2g0095S56g00IFS57g00J2S58g00J^S59!sI%KGS5:!sW$wO2S5;Q!s?&2k1S5<!s1&ZS5=!x|$8O2S5>Q!sX&tO2S5?O3S5@!s9'sO2S5AO3S5BO3g00LnS5CO2Q56Q57Q58!t,%!sT'uO2S5D!s:'<!s+$!t++rQ1sO1O2S5EO3Q!s{%FO3Q5CO2g00?QS5GQ57O1O3O3S5HQ1o!s5$g00MZS5I!st$!$e^$0N8S5JQ1@f4O2S5Kf2g00NVS5LQ1@O1O4S5Mf1!sT%Q!sO%5O2S5Nf3Q!sJ-OO4S5Pg00O4S5Q!s=$g00ORS5Rg00P6S5S!s;'PaS5Tg00Q@S5UQ5Ug00Q`S5Vg00R@S5WQ!sQ&Q5TQ!sG$Q!sB%dS5X!u%%T2S5Y!v#$3O2S5Zg00TUS5[g00SOS5\!ty$!sG%!#I/%2S5]!s9&!#Im&2S5^O3S5_O4g00U_S5`O7S5ag00B1S5bQ5UO1Q5R!t]7Q!tt9Q!to'U<S5cQ!~O&S5dg02lCS5eQ5]O4Q!t7%fQ!t2^Q!u[&^Q!t6%!|[%gO3S5hQ5[!ua'!wp$i!tA+j!tABg0102S5k!t]Vd!tD,1!y_$l!tD+m!saBlQ5e!u=&1c!#N+%41Q!#NN$O1O1S5nO2S5o!sx+pO7S5q!uC,!u#WZ!u#$\!vj-_!s/'!tY$4!u<$rg01j3S5s!s?-!~G$tQ5l!|k%uO3S5vQ5rO3S5w!tr&!tbY!tM%w!t7'ZO2S5xO3!tx-]Q5iO3S5y!t6+!w\Fx!vW+zO7O7O8!s$%g00WG!sd,VO2S5{g00Wif0!#6\%0DeS5|g00HfS5}O2Q1EQ!s6$X[f0f2O2Q5}O3dg00YG!x-$Uf1O3O4S5~i2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#?E$]i2^4__x3!s4$^i2_4__x4!s4$_i2`4__x5!s4$!#<u'!s%+Tf0!#AV$2O2S60O2S61!#;G$!s8%!#V;$[f!#|N%63f6O2S64!#EG&U!s6%5Q1Wf6Q5nO!s\$6!sE%f4!#Gp'f5!sO%7!#G]/7!sU%8O2S69!yh%6:!#KF-6:!xT$!sg%!sM$;O2Q4]!#;62!s+212\!s+$]!s+$^!s+$_!s+$`f0!#H=%^O1O1p+01E!#IU/MO3Q2Mf^!#F2$^O1f<fBfNf|O9S6<i2a7__arith!w]$ai2b6__sat4!s6$bi2c!s6%2!s6$ci2d!s6%3!s6$d!sL'e!s<%5!s6$eO4Q4We!wi$T!s+$Up+01Kf1fqfpO8!s9$Sp+01Lfrf2O7i2f1H!s<$f!#Q,$!#UZ,2!#UZ'4>Q4AQ!#R?+2Q!#NC64HQ22!#N72l!#N7'6=O2S6>!#N7@2Q4KO3Q!#Mm+Q!#Mh5!#M2%2O1S6?O2S6@O2S6A!x[-@!#M2$6B!#Di$6C!#Lr$6DO2S6E!sw7!#\u'41!#:V'1S6FO1S6G!s2%HO2S6IO2S6J!t9-I!#3D$6K!t9&L!yk$S6MO2Q4_Q6AQ6DQ6JQ6M!#F;@!#LM04cQ6@!t'$!#HiaO!s%$fQ6?Q6H!#HiQ22Q6H!#Gv%!ut%NO<S6OOBS6P!#K/$!vx$Q!uk$!uUA6BQ6K!uDc!v1%6P!#IO+!#JF&!#J;$nO6O6Q4pQ4sQ4uQ4xQ4|Q4~Q50Q51Q!#Eu6Q!#C8+Q5PQ!#B-%!#>f;a!#?0C!#?RD!#>YBQ!#<^nv!#;$%!x,%QO3S6R!#<#d6RQ!#;t'!#;f+!#;9/Q5{Q5~!#:1$!#9}$!#9t$!x>$\!s+$]!s+$^!s+$_!s+$!#9L361Q62Q64Q!#8W069!uG&S!#81/S!#81$!#8$cQ6<!#7:$!#6b$!#6~$!#6t-!#6j'6E!#6jM!s7$ff0O1n2001000010211000!s'$Q3ifKO6Q3yf0O6O4Q1DQ3xQ40O2eQ!#o\1!#4A%TO2S6Ug02ljS6V!sB/O6O4g015DS6W!tR$Q3w!#l]%6UO1O4Q1=!#V`&6!#]h&2S6XO2i2g1q!t{$g!#fZ-!#zM%Lp!#r~&NO3S6Yf0O2Q6X!#7V%gQ3vQ2?Q6!$VV&@Q6Y!#zs%M!#zs/N!ss$!#f='JO1O2S6Z!#zv-I!u[%[O3S6\O2S6]!sy$AQ6\O1S6^!s4$BQ6YQ!sE%_!s7$C!s7,`Q2D!s4,aO2S6bO2S6cO2S6dO2fjQ3vQ6]Q6dg02n!sR%YQ6\Q3lg0309g031S!uC$O2f0g032jQ6Y!uC%6ZQ6[!#q[/DO3S6efjf1ffO8O6!t'$^Q6cg034a!uk+!sa'!sQ&bO8!sO$_Q6b!$hT&!$hh;1Q1Q!wO&!sr%p+01PO3S6f!$h},!x8$gO3g036\S6h!st$!x8%:g01OAS6i!sl&Q!sg$p+01SO3S6j!x=%i!s7$f0O2O3!${U$3lQ1:!s?&T!t5$=!sE$!#o+&gf0!#_|%!sL'RQ5bQ1=!#f\$n10112Q00021012200i2h2q!#8,$hQ6h!tk%Q!tf+!ta$O!sn$O3S6k!tf-R!tf%!z-&1>Q3f!tD,Sg0384S6!#?^$2S6mQ1:!#?O-56Q1gg039NS6n!u'$!s8$Q6n!tK,R!v8+TO3S6og03:fS6p!$N1$!sY2!sE$<@S6q!sE2!#hI'!#Ms%!s=1l!s=26nQ1kg03=YS6r!sB,G!u+$O3O3O3S6sO3S6tO3O3!tQ/!wZ%6l!tN'S6u!sE6!u4+S6v!sE6!u4,6s!t='wO3i2i1b!wl$i!w-1Q6p!w%'x!w%7Q!tS-!w,$!u-&6wO3!sv9q!sv'y!svBv!t#2!t~&!t%0l!sd3nQ6m!s40x!s40y!s4+4I!s='=!wa/Q6r!#FI&!w\1!s$&2!xz$j!u=+f1!s1'1O6!sB'p!sB,p!sB3l!sB,!#G[&6!#GH/iQ!}U&1!}U/S6z!#9z$MQ1>Q6z!#G]%2E!sJ%4f3fof2O5!$]pR5!$'I'T!$Zx7!s@$!$tt$[Q!$Z{25O3S6{!$Ms06{!#=C/{!#On%|!$Z~4!sB&Q1UO3S6}!$]v5O!$`7S6!uE+U!uE+S6~!uH3U!%BG$!uH56O3S7!w7%71!uK,70O2S7!uN-70!u2%!uK4!s?'!uK$7!$`C6g03?;S74!#43%S!#48'U!$7~'T!#<1/U!sM$!#<1'Q!|L$75!#<1-PO1O1S76O3f6f5O4!$`jN8O3S77!vT&W!xs<Wf8!vQ9!sf$8!xs178!xs/78!vK;8!$9o,!$`mU9O3S79!u1&XO1O6S7:Q!$`i2!sC$f9!u4+!$`l/!si$;!u42!$'W/7;!u4&!$``2!s?'!u4%!$_=+!xI+Wp+01Vp+01Y!xI+X!xI0Y!w:%!xI'!$qy/p!}J&1O3f:f9!xC$!v2F;O3S7<!v2&Z!x=%p!v/5[f<!v/+!$_X/<O3S7=!v/2=!v/0=!v/&!$_L2!s?'!v/%!$]~7p+01\f=O2S7>!tL&!$^+/=O3S7?!tL2!$'s/7?!tL&!$]x2!s?'!tL$3!wS4[!v-$p+01]!wS+\!wS0]!sM$!wS+Y!wS3!$ts%f>f=!wS+!uJ'^!%0U$!uG$!$\n/?O3S7@!$\n9@O3S7A!uT0A!u;%!$\_3!s?'!uT%!$[<<AO3S7B!sy0B!sy&!$[02!s?'!sy%B!vM1_!uL$p+01a!vM+`!vM0a!sM$!vM+]!#4E$C!vP/!$w%%fBfA!vP%!tz1CO3S7DO2S7E!t},!sD+DO3S7F!u2&!$Y{2!s?'!u2%!$X[:EO3S7G!si&!$XO2!s?'!si%N!us/cp+01bp+01e!us+d!us0e!sM$!us+a!yB3`!up&FfE!up+!tg-GO3S7H!tg&!$WE;HO!$Rn-!$Ut<IO3S7I!sQ/X!uB,gp+01fp+01i!uB+h!uB0i!sM$!uB+e!uB3d!uB&JfI!{^/!tO-K!tw1[Q1DQ3\Q3]!tU,!sp$jp+01m!tU+l!tU0m!sM$!tU+i!yf%J!tX/h!#;,$KO3fNfM!t[$3_Q3aQ3dp+020fQfPfIp+01MfOfEO7Q!#a6$IO!$KE&I!}R/Q!$KB&3@!$:u$=fR!v&%3S7Lg03A@Q1=!#Mi&=O1Q1K!sH'6!s^$AXS7MQ7LQ2WQ7LO1O2Q7M!sq&S!u$%3S7N!sE$NO1!v,+21!t~$p+023!v,'22!v,/!sM&!v,+o!w\3n!w\&TfS!w\+=fT!vY%3S7!$BM$=!w=$!u9'!#P{80Q1Qp+025!#Pi,U!#4`$!#9eD1O3S7P!#9e$26!$rF,O!sh+!#5z%27f!}\$!wN$P!wN/2O3S7Q!sV%!#3$03O3S7RO2S7S!|Q34O3S7T!z5$S7U!#kj%R!y7%VO2Q6}Q!$AA/!$A;%70!#5>/2:p+029p+02<!wO+;!wO0<!sM$!wO'28!wO22!$EL$7WO3f7f\O4i2j4LRa'pB112ji2k4SaL!s4%ki2l4Sa1!s4%li2m4Sa0!s4%mi2n3C!s]&ni2o4Hr!s4&oi2p3H!s3&pi2q2a'pB012q!xD=!xf&!xG$4!xG-T!xGJ!}C%3S7X!xJ&5!xJ-N!xJ4!}x$l!xM+OO!$:b0lO3S7Y!xP6!~W$O3S7ZO2!xP2!{K%3S7[!xS&\!xS&Q!w7%]O2!#494!|9%3S7^!#4?,!$Lf0!$I8320O3S7_!~i%0DIS7`!vs=21!vs&;!v-%!sN'!wN+f0!w0&\O2S7a!#Qa%Qf!wG&!ug%2S7!#9U%6!x1/7b!sb&[!wl-!t-%!sb'nO2S7c!t>/!sC&f^O2S7dO3!{B,=!z}+?!{B+>!{B0?!sM$O2S7e!{E&;!{E3!%S}%!xq$f_O4!%An+!u--cQ7a!u#:oO!#s1$Cf]O2S7fO3g03B8S7g!sR,C!s1,;!%X7$f0f0!w4$!#\@6r1!#Ri$r!t4+20O2Q7df0!vn&!s:%f^!tb&!s5$1f_!#]|$!s7'2f`!#uQ%CfaQ1C!vW,@!v:+B!vW+A!vW0B!sM$!~s+>!#:K$h!vW/!$q-$7i!vZ%8fbO!#|P$2Q7`!tP&3!#a<2!uE'4O2Q6g!x:/A!tf+!$cs'2!$cs/2!s_$A!ta+?!x73>!x7,9f1!x7$12pi2s3ar!#3U$s!tZ83O2S7jQ7jO!#Qf'28!ts$!~8&!%DO$9SS7kg00_ZS7l!tY$!vI/8O2S7m!#Y_/1[g03BUS7n!uh%1g03D0Q19g03DZp,4RN!$k[%7oO2O!#_%/6i!t$$g03F1S7p!sg&!#_{2g03GKS7q!sE'!#`'3UO!#[,/S7r!#[+%!$$=$@Q1YQ7kQ!uF%CQ!$Hq%!uL$Dp!#8d%1\O2Q2;O!#ZN%2Dg03HgS7s!s3$!$Rv$2:Q2<!#L}%4!#nY,0!t+,AQ1[Q7m!%<_5!#zH$!s%%6FO1S7t!uB%S7!$p]$!s$&S7v!$:Z$1gg03JG!%d_02!sM,wg03K_Q7wO1O2!ut/xO4!#Go&!tf+B!yt/9O2S7y!x42Q!x/%5O1Q!wo;CQ!wj%5!wj5Q!we%5!we&!wH@D!wH0Ep+02;O2S7z!wK4EQ!wF%E!wF&;!wFDB!u@$yQ!vc$!v$%!}3,!{%$!}8$D!}3+C!}30!x}$BO2S7{!}6&@!}63!%\V%p!#?[&6O4f!tO-DQ7z!vx97!vx>E!vx&7!vx<7!vxGG!vx0Hp+02>!{B6H!vu&H!vu&>!vuDE!s|,Fp+02<O2!w%0!tY5H!tY0Ip!vX$2S7|!t\4I!t\&I!t\&?!t\DF!t#,Gp!#;@$!t\,!x],!tx$!yu$H!x]+G!x]0!v@$F!#6j'D!xZ3C!xZ,>p+02:!#Hq$!u`1J!u`0Kp!#7e$S7}!u`4K!u`&K!u`&A!u`DI!t#,Jp!#:I$S7~!uc-!$cX$7}!tc$!~N&!ua&K!ua0L!sj$O2S8!$di%2!$gH$81!ug/!#zG$82O3S83f0!{/9>!{/-S84!{2/!w@&!tz$!xb$LO3!{A&>!{A<>!{A-S85!{D8!uJ&!#z3/2N!t0%!x,'J!x,3!%Y>%S86!wi%f!{q1!t{&!v8$!w}$NO3S87Q7sQ87!wi&D!wi$S88O2S89O2S8:!wr7Q83!$gN$!{{-!$hD/!#pG%2K!v+&=O1O2Q1:!w{,83!wp/BO2S8;!vK&!w&-f0O1Q!vB;!u^'!v=/DO2S8<!un-!u73S8=!u:/Q8;!u;$S8>!u>$S8?O2S8@!uD&iQ7`Q1?!$$o12F!xz%AO2S8BQ1?Q6W!uA$!#KN-2BO3Q81!$X1&!#A|$KfnQ1vQ!$%D&!so%O6!sf&K!sf0AO3S8C!|y2I!xm+G!{6%DQ3{O4Q3v!uL,!vg7!wV&L!z\2!vy%S8EO4Q8@g01Z7S8F!}D&KQ8;Q8EQ81Q82f6g01]bS8Gp!|[%!#M%&!|k,Q4o!#Kg/CO3Q2PfEO3!$T<0!sI-DO3S8!#\@$!$/6&!$52/4oQ2Mp!#cL$!#M1%!$U=%!s;&!$U@3p!#gf$!sy0!t#&55Q4wp-!#5$$!$6#1!$SB7xO2S8I!s:'!$Tf'3M=S8J!s1&f!s-%NG!$Ot&8K!se'!ym$LO3S8M!sj'!$T7&!se$Q8KQ5?O3S8NQ5F!wO%O!#;5$Q!$U$$!$T'&!$7l+!$Sy+!$SQ/6O2S8P!$SQ-f2Q5KO4!$Sy+!s?%f6Q5NO4O4S8Q!$8_C!$J2E!$Q>'8R!$Q>`!$O_-5O2S8S!t$+T!t$aZg03NeS8UQ!$U$-42O2S8VQ5uO3!t8+W!u:de!t,&6FO2S8X!t$+Y!t$`8VQ!u5+8XQ8S!u&-Z!t$D!$;P9mg00VcS8[!sE7f8O6S8\O7!t+,!x,F!v~%ZQ5]O3S8!y2'O8O8S8^!$<'`i2t4__x6!s4$ti2u4__p!$OM$uS8_!~592:Q65!#Ye$f!$M4$Q!$Mn-4O!xs$`!#W]$W!&+m&8a!sY&7Q1[f8f9!#on&29!&#Y$TQ1UQ1[f6!sU%b!$b318c!$=&7!$=0C!s+$!$rm$uS8df0Q1Wp+02AQ5nO2!#66/IO3S8e!#5E%[O1!#8q%S!#8q%S8f!s_%!#7D$O!sG1QO2S8gf6fKfwf~!#R|'9O=!$>WFi2v4cstr!s4$vS8h!%,N0T!#=&/Mp+02!%-{'2!$}E$8i!$lf'S8jQ1bQ!&Dn%8O1S8kO2S8l!#<n%KQ4M!sz&81!$Le$8mQ8lO2S8n!s?,4ZO2S8o!s?$!$Hx@8mQ8o!$Hxb81!t\$lQ1@Q81!$kQ-BQ8lQ8l!sB'!tv$pO<g01[VS8q!%%C-2!%%C$S8r!s902O3S8sO2!sQ'@!#<P+Q44O3S8t!s>46HO3S8uO2S8vg01b`S8wQ8rQ8sQ8tQ8u!v1$!$M0$EQ1?O1Q27!sk%O!$}d$?g01\bS8x!t%+!$#U$!wl%!%vs&1f0O3g01]!s1%2!#a[%!$tt&8y!u9&!tf+!$rB&p!#HM+z!$r?%4i!$oV%!te;!st58z!$Nr%6NO<!%7B$mO4Q8vQ!#?z$I!#?z1I!#?z&8HQ2PfF!#?m=EO3S8!$1j%8|O2S8}!#?s6tQ1dQ!z_%~Q!$os'8kO!$os&!zv%!~c$9!~l'91!$o6%!$o^$8k!$o^+!vW$XS92!$oX/!yL$93!#38,XS94!#AA+[!#AA6[!#AA9!$o^&S95O2S96!#4<-g03OLS97!sQ&\!s~'!%Gm$1@Q2P!$2/$98O1S99!s<'!t#+1[Q1]Q2Pg03OmS9:!tB2O2Q95!y=%!t=&PJS9;!sL0Q3lQ52g03Q1!vd+!t~%<eS9=!#6v$96Q1WQ95!s|&g03QWS9>g03R3S9?!sw&^!ua+@eQ9@Q97!xR0MO3S9!$#u%!uB,!sG-NO3S9B!uK+Q9:Q9B!u?'2U!s3'S9C!uJ,Q9;!s>%Q!tz'!wF%9!&-=$Q9C!v$+>Q9?!t>0OO3S9!%YL%9EeQ9Ef0!y>$yf9f0f!${\&2S9FQ4yQ!y$$!s5$Gf:Q54O1S9HQ90f3!s[&>!s[1I!yk$}!s['Jf?!s[&K!#G+$!#;x8!s%556Q57g03SRS9L!#GF0~O2S9M!s:1}O2S9N!s:1|O2S9O!s:1{O2S9P!s:1zO2S9Q!#GI&I!#G[,AO3S9R!$?w,3!#H{,!$u'$=!si$c!&]&$2!sY&S!#H>3!t8$2!$;2$9T!sE39!y<$U!s=4!wr$V!s=&!tq,!s|11yO2S9WO3S9X!tj';!ts1>Q5DO3S9YQ5?O3O3S9Z!uK1CO2O2S9[!#KX%9[Q!$w$-9\!#J$>!#J-,;O2S9]f7!#J-,4!#J:0!sS-9O2S9^f5!$w-,9_!#JY-!t,4<O2S9`f8!sy-<!s2-3!sS0:O2S9af6!sG,O4O4!#KCC!$s`90Z]S9b!#HkUgQ8UQ5d!#Ej&6S9c!#FZH8S!#HK+!$qw%g!$xR,!%m@$9dO3S9!#It&46O2S9f!#Ht'O8!#HsC!s=9!trLX!tr<1!tZ$gO3S9h!u,,45O1S9iO2S9j!tuMg00V?S9!$_AV]!to$r!$svH!sS$6Q!te'7S9l!#MV_9f!xk0S9m!suC!#Oqb!#Ni&!y>,4O1S9nO2S9o!$b;%^!t]+p!uTaj!uT2q!uTDY!uTgSQ5g!uA%9!$|B&!tGD!#QdZ!#Q\9>O6Q5p!tFE!s|Q?O6!uwB^!x/$!%#R&12!s%f!#v/-!s%J!#vH0O1O1S9r!s93!s$US9sO2!}2+!#UWI!y%%]!$jY&g01aR!s?$!vC%dO2Q19!#3p,!s$%S9t!s1'!s5%u!#Ux\!s+$ti2w4__x!$h^$wi2x4__x!$h}$xi2y4__x9!s4$yi2z5__x1!#HU$zi2{!s5$!#VR${i2|!s5$!#B-$|!s+$ui2}4__p!s:%}!#A{M98g00[AS9v!#J4&w!#Vb,!#EG$!#<D$x!#Vm$!sM'yQ!sP19xf;!sF/z!#P6'f3Q44!$4N&f3Q6HO3O2S9{!s8&;!$2t%!s3$4Q1[f8Q68!$4K'[f:f<O2f7O!$3f%f?!#Is%|!#Xi%<!#K9%[f>Q2PO2!$Ir$!sQ$=!s<$f!$L0&fFQ1Wf=!%$v%Q1DfHQ1Tf=Q!yo$!$5H&1[f<f=O2!$o>$!#MQ+!s+5S9}!sA;!s+>!#Y`Hw!s+$x!s+$y!s+$!$\S${!s+$|!#Z+$!s+$}S9~!$FR%!~Q~Q!%4#$!}~g!%rC1:!$KP%!#KB$2Q9:!#KU/WO3S:!#Oh%!#O1'i!#Mj&:2!#Pb+!s;,3Q2UQ!s['2RQ!$rp$i!tK$:1!sU/6p+02a!t6%2!tP$!tl/!#T`%]!sP1_O2f9f<fDfWp+01Fp+01Hp+01!$Fj$p!$VH&!sS$Gp+02bOJ!#]Y$i2~!%+h$6!s6$!#3R$ei302zhpB2130!#]i,d!s8%Q!#]R1Zp+02X!#]R'V!#Sh$!zj'ei312H4!sa$1i322H3!s2$2i332H2!s2$3i342H1!s2$4i352H!tE$3!%-M$!%4A$!#_H5!u%%i36!u9%7!sZ$!u?%vi375Hoff!so%7O4Q8n!$v>&82O2S:4!#sd+!#z}$:5O6S:6!#`50!#V#$!#`5/CO2S:7!%gp$f^S:8!#{U8?!$'^=M!#se%!$7+&!#{C4!$+}$!$'^,1!zZ%9Q8i!~x%8jQ:7!#yE'K!%bc+8;Q!%YL02:O!uh$:O2S:;!sL$!uM$:9Q!%cy+!#bR%:!#4l'Q:!%`n$S:=!t7/PQ1q!#^r%!v;+:7Q4PO2!y+&:7!tN3;!tN%>!#cf1:?!t:,!%_J$S:@!t:'+01m!#^-$!sW$!#a:$:A!%b--2D!t73<!t7%BO2S:C!%b112!%b102Op+02EO2S:!sm4=!sm%EO2O3S:F!#yl%P!#yl/FO3S:G!su,Pf!$NL'2!$OQ$3{O4S:H!$|+1f3!tK+RO3!ta$!sg%!$u#/S:I!$ue1f4!t4$p+02S!s^&!yb%S!s^1J!%5i2!sc$5p+02Qp+02T!sc&!$,Q$Tf0O2S:K!%6#&S:L!{Z3Tp!$+P%:M!xT0M!vT3!w<$NO2S:OO2S:P!v'&P!xZ%Q!xZ,!%\b%:RQ:MO2O2i383HmcpB1138i393Hpw!s3$9i3:5Hcon!sB%:i3;2WI!s2$;!t~$!%e;&:S!xX0NQ:C!tw%8<Q:B!x5%T!x5&O!x50EO3!y%-!yn&EQ!xj$!x='K!x=-U!x=2!sX&G!v'3?!yY%VO2S:!tE$N!wH$!x`0Q!x$1X!x`2!t%&H!t%3@O2S:YO2S:ZO2S:[p!yf3!y-%!yf2\!y-7!t1&I!t13AO2S:]O2S:^O2S:_p!z931!z94MS:`!%i1E2!'6~$:a!|=$!%hT+S:b!%hW92Vf!%hW02QO1O!%hW'2V!tX'1!tZ/c!x\&V!x\0LO3S:d!x_,V!uw&L!uw3D!x,%e!xt&!%h[$!xq&f!|03!t7$MO2S:g!|00g!s|3!yk$S:!&Li%!$%=$:i!|#,i!|#&jQ:g!#6o$!{P+T!s+$!%i4&:k!v}5:K!%i$$!%hd+S:l!vr5:a!%hg-!}T$1S:m!vm+Up!yR&!tk$n!sr,o!vp&U!vp0KO3S:p!v&,U!vp&K!ur3!#`?$:q!s,%r!vG%!vo%sQ4M!vr3!xD$LO2S:t!sQ$S:u!vu'tQ:eO2S:v!s?&wO2S:x!vb'w!vb&yQ:tO2S:zO2S:{!#:J,t!%IO$:|!s4$v!s4&}O2S:!&K+&:}!#v$$;0!sk%;1O2Q8wQ:xQ:zQ:~Q;1!#v<@:uQ:|!#v<b:tQ:t!#rz%!tU%2!%g,$Q4jOBS;3Q:w!ty$!t5bvQ:v!t5'vO2S;4!t505!%d_B:yQ;0!tTd!uA$;5!#xq,S;6!uz&;2O<O6!$5M2L!$5M$NO3S;7!#r1/!#n}%!#sj';8!$5C8a!#Ho&;9!sc'!s>'!#s'7c!sV+:O2S;;!#N:/;<!$5O'!#RL/!#ho%LQ5A!#kR,AQ5?!#i>'!#i2+S;=!#i02JQ1@f2O2S;>!%`f13O2S;?!$4;-O4S;@!$3uceQ!%\r+;A!#[yZR!#[|:5O6S;BO7S;C!t&+9!%Yu\Z!%Zi$;D!%[g3Z!s/'r!#fj&t!$0@$;EO3O3S;F!sa&G!#_|&!u$:6O6S;H!#Z+$!#YjQu!s+$!#XQ36!$wC+f2O2f4O2S;I!#4T'f2!#4E$;!$I{%f!%x,0!xg$KO2S;LO2S;M!sS&N!'IX$!#U5E!#TW%f!#O2,!#6x'\p+02RO2S;OQ!#7j1JO!zF$!{h$Q!tC&R!#6%%SQ;OO2!$0X%JQ5nO2S;T!|G&dO1!s=%;O!#QS&2BO7!vX$!%GFD:{epB013;!vj$!%GL+2O!#FV$!u,$5f3O9!sM$8!s+$!s2%:!s_-Sp!$G+&3frf2fpflfkO!sB%!%W^02!%W^$S;U!#K5%:CQ:SQ:TQ:UQ:XQ:\Q!#@{+2Q!#<|:2O2Q!%WQ+S;V!#<|82Q:mO3Q!#<Z,;W!#<Z'!#<J$:rQ6?!#;v&;X!#;v+!#;\$:v!sE$S;YO2S;Z!xC&;Y!#;Q$;[!#95%\O2S;]!s`'!#;F&6HO2S;^O2S;_!s`'^!xC&`!s`&a!#;F$;ZQ;\Q;_Q;a!#;FF;3Q;Y!ss$!#:@f;4!%V}%6OOBS;b!#:5B;[Q;`!tIc!u6%;b!#:5/c!#:50;7Q!#9W1;9Q!#8\:!#8-,!#7PD!#6{D!#6Aa!#63-;FQ6QO3S;!#p-&Q!#5Is!#58'!#5-$;M!z;&e!#4g^;Q!sl&f!zs&g!#48$!#4'i;]!#4'~!#4'+!%T|9!#F6'8;Q27Q:8Q8!&U0&1[Q:;!$8D/;h!#Jj';h!~[&iQ8;O2O2eQ80fpO6Q:4Q:5O6O:Q3vQ8=Q8!$8h$YQ3f!#P',p+02NQ89O2!s;+!$Y#-N!$Y#/Op!#Lo$!#S6-O!$Y#,J!#No$S;j!wz&:D!$V8$!&MP$2O2S;kO2S;lf0O4i3<1l!vY$<!tb$>Q5|Q1>g03T>S;mQ88!vj$!#dM$!$^:&!$ZR&O1!s7'Q88O2n!vr%0020!vl$>!u<&;jQ;l!u]&Of0O2S;n!$V9%Wg03UZf!yJ$<!%'8+@!s8'3S;oQ2WQ;o!wL$!sE+!t]$=O3S;p!sE$p!vQ2O!vQ0P!tr$!#[x0!vQ/KO1O1S;q!#WE$!s]1FO2!v]/3O2S;r!#TC'P!vM%Q;m!#NI%F!sh$\Q;rO2S;sO2S;t!tL&p!#bj$s!t`/!v`+PQ;t!v`3O2!%1Z+!#]`$>O3S;u!#b\$p+02!yd'!uq/R!uq&8g!ue&O!zm%v!uh/N!uh%wO3S;x!uk&8f!u_$S;y!$cv-S!uX3I!$_4$;zp!$HD$!u4%!u<%!$HX';{O1S;|!s='Q;z!uS7i3=3Hk'pB113=i3>2k'!zI$>!#C6'p!$hA%;}!#@{%?!'=o&7`!%/x$2PQ1!$^;&!uA%;y!wr%p!#YR%;~O2S<0!uF4!$zt$QO2Q!tw,f0!tv7!zi$2Q3fQ5|Q5}Q5|!t?,!t#3f0Q;|Q;{!sl:i!#ga+!#bh%p+02HO2S<1Q:ZO2S<!&KG$E!#<&&!wb'44O2S<3Q:]!{/+!xH%<4!#h$-!s:&5O!$FF$P!$Dv%N!$Dv1N!sM%6Q4oQ8eQ2PfKO3S<7!$D|;JO3S<8!#OQ0<9!#OQ8!$@C'<:Q!#OQ-^!#OQ9`O!&467<;!%lo2!#Ny%!#Nt1;>f1Q;?!$6}-!#L9E!#<v$DQ;EO3S<<Q5^O3!$3v+;F!s7$!$+p'!#='J!tz,!x01f0!x/$!#Jr%!wB$=O2!%6D&!&Pm,<=O2S<>!sB%!#E{%!#=1/!xX+U!#<Y$G!y_&Y!xl%2S<?O3!#<^F!s+$v!zE/!wy$@fv!&[a'!z>+<1!u5%:Y!z;+N!#;^&<@!yj1AO3!}T$@Q<4Q1@!#4K/SQ25!%Q%$!#48&OO1O1S<B!#6z':M!#6n,p!#ia%<CO2S<D!#jg&p+02Q!}j&!s3$RO2S<EO1!|v+P!tQ$!#cd2SQ;{O2S<F!tH$!#`#+!#5e$<GO3S<H!#<r7S!#6T%!tr+!v,%!#9K+P!#9K%!u@$<Df0!tW%3<g03V:!$hK%RQ<0Q!tL0!$P:$!s7&lQ;{O!'o#-Q<!'oF0!ui&U!t`$!t=$!sB4V!v2$!sB9!#LU$!sB9X!sc$!sB9!yq$W!sB9!#z/&!sB7[!sc$!sB9\!sc$!sB9]!sc$!sB9!y%$\!sB9_!sc$!sB9`!sc$!sB9!#}o&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{b$g!sB9j!sc$!sB1m!sB&!|&$i!sB%!sV'!{-$jO2O!'pP$!'v/-!s7$!'v$-!s7$!'uy-!s7$!'ur-!s7$!'uk-!s7$!'ud-!s7$:!&Xb+!'sw$;!s7,:!s7$<!s7,;!s7$!'uH-!s7$!'uA-!s7$!'u:-!s7$!'u3-!s7$!'u,-!s7$!'u#-!s7$!'ty-!s7$!'ts-!s7$!'tm-!s7$!'tg-!s7$!'ta-!s7$!'t[-!s7$!'tU-!s7$!'tO-!s7$!'tJ-!s7$!&\42S<IQ<G!#YX&_!#Aj'p+02SQ!#6X+!xT&Tf!%s0$!#6K$!&R>&:^O2!#8h,\Q;~O2Q:^!#8?'!s<%<CO2!#8G'!s|%!#G}-Up!$dm$S<J!#881!#ev$!#p%%!tX&!#oJ'!t`&!#8/'f:p+02BQ4oQ<8!&OA&<K!#@O;KO3S<L!#@O1M!#@O8_!#@O'N!#@O/_!#@O9!#iR'<OO2S<P!#@U0Q!#@U+!#@O3JQ1@f1O2!#gnC!&Df\Z!#h,&<R!sVBZQ5eQ!&D9'O7S<S!#X@'<S!#WBB!xo$DQ1VQ1Wf0!$;n+Q!'iO&!&=x%<T!#Vt-!#HT$Hp!#|Z$!#@FF!#J;/BO!#d5&B!#J8%eO2Q:Of0O!$3c$fp!$&k&8O!z=$6!#<S$3lQ1?g03WYQ<!$e'$9>O;!#M`4<4O1Q;wO3Q<0Q<HO4e!#?2+|!#Ll$5!sx$O6Q;v!tE,Q;mp!#OO&PO2g03Y0!&y8+!zD$6Q!$#6$7O6pB013=f4f0f3!&,M%r!#A^$WQ;uO1g03ZVS<UQ5|!#NH+GQ8`O2S<Vp!#D$&Wg00[^S<X!~G'W!$%x%!s]/!$$r/f5!wZ%YO2S<Zf0O2Q<X!#JZ%O!#L`/!&Et&EES<[f0g03[2S<\!~6$!|u-HO3S<]Q!sw%^Q1[Q<]!#LG%_!y#$!t,+i!#GO&D!tp&<\!$kI$!sI$!$f/'f2f1O3O1S<`!yN%!s@,1f0!'2c$!se'2!|Y$!t0%!}2%aQ<`!sF,3f2!sF0g03[O!tC%f0!#[['0012!s-%!#b~$!$lz&<b!u$&<a!zz$V!s+$RS<cf0Q<^Q<_Q!$ot1N!$5`$<d!s902O3S<eO!$ot3N!$ot&<f!s>46!vv$gO2S<hQ8wQ<dQ<eQ<fQ<g!$n0EN!sp-!$n~-!#I$%i!$n~P!st/<i!$n~223O4S<jQ<h!#Q1%OO!#Q10!#QX%kQ<KQ!#7#1<NQ<QQ!$l''!#O~&Q!$km1aO!$km+!$C]+!#7'&O2Q<O!$iD0!sG/!$iK'<PQ1WQ<O!s['!$iC%!sQ$b!#7w'leQ<l!$k=2Q!%dS&!$k:7RO3S<m!tp0<m!t4'2U!s3'S<n!tt1!s>$!$k:1<nO2!tu$n!tu2!t>-SO3S<o!sz&peQ<p!$k:$9FQ9JQ9H!&A:2!%26+BQ!&^c7!$g'-AO3O3S<q!%131O3!#T36!%0d03Q5K!$dDF!$d$W!$_a$!$\\&O6S<r!$[gM!tAW;F!$bm,!#{57^!$D,$S<s!te+!$UPV!ws0!#5@&2O3Q!$So'<t!$Qu%4O2S<u!zB&;M!#z\$!#8d$v!sW-!#l[E_f0!{b&j!#VV$Pf!&R;/2XO3S<wfAp+01N!#;+%!#=@-!$K7&!$vg'!#8g1TO3S<x!#9r/!'OF%Q1[Q!s@1p!#h-%2O2O3O1e!t%$!$K9$!$KK%!s+$!$Ko$!$K?Fv!sP$7!#Xg%f!#8`&[Q5}Q!#:b4GO3S<y!vf&z!tm$yQ:VO2S<{!#:b'eg03\0S<|!$6a/!sa$}Q<}O2g03\MS<~Q<}!&27&!tB%!sY-g03\oS=0!s4%Q<}Q<zO4S=1O3!sJ+Q!sE0{O4S=!'|3$<\!u++Q!sX%!s4+!+,n&!tw$Q!#>?'<VQ:W!s='p!#mc&6!&EQ$!tm%XQ<W!#IF$!s4%!#cr-!#e3,f6O2S=3O2S=4!#d/6!#I3$S!$@B-1\Q=!td$O2S=5!#dN;!%BH'QQ!#\j'!%F8$=O2S=6!t<&R!t1&R!#@d'2>!t''7Q<A!#\P+MO1O1S=8f8f5Q4oQ<]Q2PfJ!%%p18e!#J9/!#J68!$~C&!#J3/]!#J39_!#c\7!#cY/!#cV=!$3,'!#J8Y!#IcI!%:,'7S=9!#5u'=9!#4dHQ!#CH+!#Il$f1O!#Ik0f2!uw0!#4$'f0Q1Xf;f:!#c2HO2!#i>,<6Q<7Q!#hK1<:Q!#gV'8_Q!%8x,G!%8x$9D!#>E,<?!s@%!#dx'!#ds-WO2f6fQf}p!'H:&!s=$?!%8YH!s+$v!%8N5;v!%80+=:Q!%7u6<A!#y?$=;!%/W$=<!s?,4ZO2S==!%7uE=;Q==!$&kb<A!t\$lQ1@Q<A!%7u68pO<Q!#Co2!#C]78~Q91Q92Q94!$'5%!#Ci'b!#Ci9c!#Ci7c!#Ci+;:!#Ci6c!#Ci0;;Q1WQ;:!#Ci6d!#Ci&=>eQ=>Q97Q!#A{%!tZ,!#:4$!#CL+x!#CL-!s3%S=?!#CL1x!#CL4=!+<G$Q=?!#CL<UO3S=!&ss%=AeQ=A!#CL+GQ!%/<,9IQ9JQ!%-pR!%&D@JQ1@f7O2S=B!%&2-S=C!%&5+!s+$9]f9!%%K,!%&=,!%&:4!s{$8O2S=D!%&$-S=E!%&'+!s{%`f:!s{-!%&31S=F!%&6XQ!%%Ch9!'gy$3S=GQ!%%5/S=H!$BNC!tgb!%%8=2!tg&S=IO3S=JQ!%%&/S=K!#Fk+!$t-c!s+$w!s+$!'PZ$!'6i$!'RY${!s+$!$sS%!s+$}Q9~f0Q!$kb-U!$kb4]O3S=!#_w$!~@,o!~n'!#<5'!s8/!sU'!$k\'oO1O1!s=$!sR,6p!#jI&]!#Z>$U!$k\5c!sP1e!$k\']p!&^0&Np!&W6&!t9$_p!&6@%!t9$2h!$k\&!s+$~!#8J+!$kLF!#nK&!t[&\!#?$$!$kL'p!#Fmb!t]$!$j|&p!$js&=<!$js&=!}L$M!$js+!#AZ%NO!$jp9=4!$5#%!#Cq&=5O!%t5$2S=OQ;v!#AJ$=:Q=!%c|+!$i]&!$$`%!sr$=OQ<5!#Aw%[Q<5Q3{O2!s[/PQ1q!#X+%!tL+1[Q<3!#JR%6O2S=PO2S=QQ27!+\y:!%uh$!s$0S=RO1S=SO!$[9&8f!#iG$!#W<-=T!tj+=T!tj&Q!tj$!%}y$!#Zd&O!'L^32JQ:OO2S=U!$iA2U!$_k$[Q<JQ:!+$N$!$^,&!$]u/!$hb,RO!$]X&!$h_7!|`$X!$b}/X!$aw-!$h\7Vp+02Y!$bT/Y!s[0!$hY;!t{$Z!$b'/Zf0O2S=V!$G+&!wr0!uI+!v6$!wr$W!$%4-!$kx$=XQ!wS-=WQ!#Of1!'u5%!v0&V!we%Y!we,!$GW$Q=X!#E7%138!s+$9!s+$:p!$hG4=Z!w^0TQ=UO2Q:PO3S=[!$I;4!tG%Q!wQ+S=\!$gv8MQ:h!y8%T!vM$!w_0W!w&/S=]!$g^8N!ut3F!ut%p!x\3!x#%!x\0S=^!$gU=!$O~3G!t$,!y%01!y%4MS=_!$gLF[!x{%`!$gL1!$gI:\f!$gI1!'Sb$!$cZ&\!tU'!$gI,!wc&\!#Sq/R!$l|-\!ue&RQ;!#C$%!$g--!z]9]p!$%}$S=a!z]/@!z]%b!z]0a!ve3K!z]+!$gB%=c!zZ,c!zZ&bO!$g?>=d!vp5=V!$g?2!ve5=`!$g</V!#54$e!v`+[p!y9&!te$f!vc2!&o#/2QO3S=g!v2,[!vf&Q!uf3I!uf%O2S=h!$g6+!$g3/!s%%;O!vk/!$pi$=i!vk$S=j!sH$Q!$g3$=kO2S=l!vS'k!#Lj%mQ=iO2S=nO2S=o!#9z,i!'8,$=pQ;RO2S=!$Kd$S!sU&r!$RU$=lQ=nQ=qQ=r!#M<AjQ=p!#M<b=iQ=!&hI$@!tU&sQ=SQ48!'&VQ=RQ48!sn&48O2O<OBS=tQ=kQ;R!$RvcQQ;Q!t'&;QO2S=u!$g[-=v!$TLB=mQ;S!vId!uA$=v!#PW-!v]%=s!$gX&<mQ2PfTO3S=w!#YH/!#NX%!#}O'=x!#Z?8g!#O;'y!sc'!s>'!#ZB-:3O2S=z!#Z6-S={!#QL+h!sm+|!#QO2i!#QO-:2O2!ss$!#Og&S=}!#QC+i!#QC+S=~Q1DQ=zQ1WQ:!#mS$O2S>0!#QI/j!tE'>1eS>2Q>1!#n72Y!#n7%S>3!#n:8ZO3S>4Q!#Ql->4!#Ql,!s3&S>!%\r,S>6Q9;!sA%!t|%>7!#Qr+>!+bU$Q>!%\X&S>8!#Qu5[!th+9eS>:Q>9!#nCF!$k048L!$k0%S>;!#nY'9LQ5EQ!s7%!%UP,><!#R28!#n>%!%x;';?O4S>=!#PTB!#mXD!$kTE8V!$&M&>>!$jPe<<Q5tO3S>?!$[C+<s!$j%$>@!$E5'!soE>@!'17'<<!#a''!#n]c<tQ<u!#8Q/;JQ;KO2S>A!#7U$>BQ1[Q<!$wb%>C!#;l'>C!#La$>AO2!$\>G!#na'22!#na$XfM!#:U%jp!$<T$!&[8$VO6S>DpB!#n`9!#>K7fp!$>V$S>E!#:^-I!{X%F!uB&!&;c&>EQ!#;f1T!#;d%>H!u_&I!u_,!'>/$Q>FO2!#ODaO4Q=o!$]z9U!#H|$<p+02;!$]zHRp+029fxf8fvfrfq!$k#8O!'C_-=UQ=ZQ=[Q=\Q=]Q=^Q!#DS+2Q!#@a:2!$j|/!#@a82Q=eO3Q!#@?5!#@/$=h!$jv+!#?^+!#?9'6?O2S>JO2S>K!w?'J!#?9$>L!#=3$>MO2S>N!s`'pQ;fO2S>OQ1TQ;g!sJ&P!#?-$>KQ>MQ>OQ>P!#?-F=tQ>JQ;f!#=Bh=u!$j]->Q!#=7B>LQ;g!tIc!u6%>Q!#=7;=wQ!#<f1=yQ={Q=|Q=}Q=~Q>0Q!#:T$>3Q>6Q>7Q>8Q!#8ZE!#7n,!#7Lf!#6wa!#6i16QO3S>R!#6iNR!#6i~!zz$!#6S'6HO2S>S!#3r+S!#6SRQ!#6$C!#5L$>H!t;&!#Xq+>T!#5/n>N!#5/~!#5/+!$l'B=6!#O`'<!$WS/S>U!uq,!+-R$Q=6O2S>VO2e!sg0!#^k$=!&N/$2Q!s_$!sL%!$Xn%=MQ=NO6O:Q;mQ<!#Xw&!$>=+i3?3NEk!uN$?f0O1i3@1s!u1$13@!u1%12r1112K!v~$@Q89g03]OS>W!$>f,!$k1$p!&?_$8O5O6Q8:fkQ89O1!$>u&!s+$>Q!&@1->Q7x!&@1%1Q8hQ!%M@:1[Q:7!&Cr$>X!ul&7xO1O1S>YO2S>Z!%L1->!#ZJ%!#aR,!%Ki->ZQ!%KX&:=!sS/!%KM6!t=%7wO1S>[O2Q!%J~&:@!s`'+01mQ!%Jc'!%JA$:FQ:HQ:IQ:JQ!%F|-!$Z2$!u>%\Q!sw%!%FC%:RQ>\O!#\RJ>]!%#`91Q1?Q:bQ:cQ!%?;-1[Q:g!tG&^!tG&!vO&:jQ>^O!#V?>>_Q:lQ:oQ!%<D1!%;@$!s{%`!s{$S>aQ:wO2S>b!t%$yQ>`O2S>cO2S>d!vt-`!'tQ$>eQ:}O2S>fQ1TQ;0!sU&g!#;b%bQ>cQ>fQ>g!#:6AaQ>e!#:6c`Q>`!#Qu%!tU%hQ>[Q1e!#SjQ7wQ1e!sn&1e!#Sj%>i!%:+'!%;AH;6!t_&>h!%#7~!%#7G!$+%9;B!$;BC!$Nf-S>jO7S>k!#;{B;H!#;CF;GQ!'j51Z!%ie%7vO2O3S>l!#;Y^!%6a>f4Q1Wf2!$P6&>mQ1qf6!{@&;N!'fL'!&[/$S>n!#;iI!%$V6O!&TT$!|;%oQ;R!#8h%Up!%SG%>p!$#N+p!%$`\>d!%5e~!%5e,!%5U-!#4s;2Q>_Q;VQ;WQ!%4G->aQ;YO2S>!s4$;[!}]&rO2S>!#7Y&>eQ;^O2S>t!sJ$`!sJ&u!#3X%qQ>rQ>tQ>u!#3XF>i!%1c'!%2xH;c!}l~!}lR!|xld!|x+!|b{!|Q2e!#Cu%!|GX>oQ;fO2Q!|#ks!%1a~!%1aM>Q>YO2Q!%1E&;iQ8>O!%1:7O4O!#G2$;!&cl+Ip!$]T&KO3S>v!&`i-fi!s4-1O6Q26Q>vp!%#}$fm!s/%1O6Q74Q>v!$\c%JQ25Q8DO1Q8AO!&x}+=O4ei3A2PD!us$Ai3B2SL!s2$B!$Wg$n2!uQ%000121!$We,fi3C2H!s^%C!sR'1!sR6212N!sX$pfaf1f5O7!vv%!#FS%3!$u#$5f0O!#JC$5!w+,!s0%n2002!&}x$!w7$1!&yx+!'&2-7f!&{T-!#J5$p!%-\$!u{&=!%15/>!sM$O2S>w!#IE%:O!%181!+to$>x!vP%4f^!&cf+012QQ7a!tH$3l!'$v+fO2!u>%!#LC%p!sQ$j!s+$!,l{$l!s+$!+=H$n!s+$!+Yu$pfUf0fSfIfEfAf=f9f3O=!s@$!$`B'7OO1g03_8!'5t+UO3S>y!'0c/jO3S>z!%4F+HQ>yQ>zO3S>{Q2WQ>{O1S>|!sG/!su+VO3S>}Q7XO3S>~!sT$~O1S?!{A$!$NB%!sU-W!$Jo,p!'1<%?1O3S?2O1S?3Q1DQ?2!{},!#gA&fWO3S?!#hC$Q7!#}U+7Y!s9%?!,Ks%S?5O2f0Q?2g03_X!tP6XO3S?6!tS0mO3S?7O3S?8O1S?9!tS$8!tS6!sb$!$=\$Q!'2},7Z!tS&!%pB$?;O2S?<Q3vQ?8Q?;f!'@-&?:Q7ZO3S?=f4g03`2S?>!t$%!zW-!';Q:9!'60+p!'?|$!&#W%=p+028Q1Zf!'yH$!#b'+1h!t^%?O!'<$I2O!'WQ%!'3Q&RQ2Fp+01CO!'6\2<f!+R3%!#7'$DO1Q7RO!'6L+7TO2S?@Q1TQ6|!$6#+!&jr$2Q7!'5Y%p!+Z}$!so,HO!'<t,!wZ$AO2O2!tJ0Ap!%6M$!}Q,A!'U`&!ut/!'R]&!$/N&BQ79Q7hQ27!$4,%7iO2O1O4!y<'=fdf:!$fH&!yJ/eO3Q7<!ux+34Q7=!wD'fgf=O3i3D2E!#Mx$Di3E1E!s1$Ei3F3NEa!s3$F!#N>,Si3G3LR!s?%Gi3H3SaL!s3$Hi3I3Sa1!s3$Ii3J3Sa0!s3$Ji3K2C!sY%Ki3L3Hr!s3%Li3M2Eg!s2$M!t,$Xp+01n!yqC!$U#'f1f0O4S?B!z%&!,g3$7c!yw/;Q1Z!sW,2f1O4S?C!w93k!z/%D!z/J!sw,3f2O4S?E!z?+>!z?1FO2S?F!zB2?!sf,4f3O4S?G!zR/G!ya-Q?GO3S?HO!'>-4!sk,5f4O4O3S?!#k:+!sK56f5!sK%J!$>B1!+r~%!tp'!t/77f6!sb%K!sb%!'>I+p!+iT$!u3,K!u3/!sg+8f7O4S?L!$YM%!t9%7{!{o,D!sR,9f8O4S?M!|#422!|#2E!wW6:f9O4S?N!$/C-Ep!${c$!#;D%A!ue$!|\+!#;K'@!v#%!|h1g!t%,;f:O4S?O!|x7h!$\_6f<f;O4!$fk$!}7%C!v:6=f<!sK&!#6TMJ!'E^,j!ztB!'Jr'K!'EN,d!#5p3L!'Jr,eO1Q!'Je%!'JM$!'J5'g!yD&!'J2'!#~O%2M!s0$!'J2%!v]+7!u^,FfE!u^$!vZ'77!vP6GfF!vP07;!vP6HfG!sK-=f:!sA,IfHO4S?P!#pR$3D!#4}$!#4v+2j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pfj!wOCQ!#3{'M!wP-m!#3FJ?!+qe'2N!w[-g!w[4OQ?E!w\+h!~w0EO3!~t-?H!~Z+?I!~@-fj!~=3?J!}{3fl!x2+lO1Q?K!x20Q?LQ?P!{[6Q?M!{\8JfI!x20!u%,N!$e;/!sV'KfJ!sV%g03`RS?Q!{o+O2S?RQ?O!sR,Lf:O4!s5/KO4S?SQ7g!t/$R!$'X%?TQ?RQ?Tf0f;O1i3N2!#Ru$3N!~,-O3S?U!sr-O3S?VQ?QQ?TQ?U!s%$V!t#$HQ?!%&R%S?W!sD$Wf0f<!#I,$!sy-O2S?XQ?XQ3lQ?WQ?XO2O6!sh+Q?Xf;fLf1O6O6!s>&@!tu$Vf:fKf0!s<$!w9&OQ?SO3!#OI$!#KA$E!s+$F!#H4Li3O2z!ul%O!s8$J!#L'$i3P1p!#jh%P01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PM'B013G!s+$H!s+$I!s+$J!s+$K!s+$!#M|$M!sV$X!s+$P!s+$K!#N6'!tX4p!'aj&]f{fwfsfofkf]f\f[f4!s\$=!wB&DQ2WQ?=O1S?YeQ?Y!$2N-fYO3S?!#Fa%!$2K3fZO3S?!$%:$!$2H&?[!$2H,!s3+!$]3-!s;&Q9<!$2?+2VO2Q1WQ2V!sW&!sU%g03a0S?\!,Z<&!sI$PQ1UO2S?]!se$!s7$2!$A-%!,VY$!se0WS?^!,W:'98!u8&!$U],f]O3S?_!~-,!sb+b=S?`Q!sA'!sb+2fQ2e!uG,:!,UH'1@Q2k!t+$7!#?l-P!$b84!#Ft%!$b81!,4V&S?aO!$V{,!s=,bO!$bM5!,54'!vn0!sc'!,4H&S?cO2S?dQ1WQ?c!w'0Q?\!sS2Q!vz0!sq'J!sq+e!w4%?e!w40Q?^!sP2!w61!#@i+!w01Q?`!sC3!w2,!tK'!,4e'!s5+!wH0!sJ1!s_/!,4V&S?f!wa'!xg&p!'_K&!{B8p!%`'%?g!{E1g!vZ&!{E$!s3'!{E0g!wU9!s~->O3S?h!te&i!{=%?!,YF$O2S?j!w^,!sL&!wW4!ss-?O3S?k!ss&l!w`&l!w`4!sI&!{i8!#C?$3S?m!wb7!s<'!w[0!s`-AO3S?!%+I$Q?n!w]/!s<'!sZ5B!w>'1@f5!&sq$Q!+et$!v|&9<eS?oO1!$r6,!sA&f=Q!s?+TQ1Uf8O2S?pQ1Wf!%Zy&fE!sI2@!w&$f@!t+'8q!#<u1fqO3S?qQ:G!#<`&g00BmS?rQ?qO1S?sQ?rQ:GO1S?tO3S?!#h1$HQ!#@n%HO1Q?!&~n$@O1!s?$HQ!&}L'?rf1!sG$f!&}L+H!&}L&3bc!&}L7?vQ?qQ?s!#st%?sO2Q:GQ?!&1X&?tO2O<fIO4Q?u!%7[2M!%7[$?w!s902O3S?xO!%7[3M!%7[&?y!s>46HO3S?zO2S?{Q8wQ?wQ?xQ?yQ?z!%6eEM!sp-!%7[-MO1O2S?|!%7[P!st/?|!%7[32O4Q?{!$wK/g03cDS?}!xW,!x+$~O!%7u&?rQ?~O1O2Q!sK-p!%ab%@0!sN/@0!$I7$!#l_+f1Q54O1!+N^5!$E3/!&tA08IO3S@1!&t628!&wi'DQ8N!&NB%3!sf,9W!s/&!sa+!'?c/EO!&v}4EQ5A!$FG&@!$V$$!tc2!tU5!'@W+N!s{/!tU>!u8,MQ5D!sX+!t?'!%6k;!s+6K!$q,-f6!s=&8P!s=/S@3!&u~-!s+%N!sH1!$qu1!$rr1;?!t53!sQ,!$rC~1!%8@'!$rC7!-0{$9o!&tJ~!&tJ05Z!t\,=JQ9g!tIN!%;6W!t>%!%'u'6!$LY_9!&y-0!srao!&q_0@5!$MMe5ZQ5gO3S@6!'Gw/!saH]!sa&7!%R\/!&ke+!$vI`Q!#4\4!&iC'2!#@}'f6O2S@8f!$VY,!sM2@!%N9$!sC'!s@&f3!%=L,!s;&6!&i%$@9Q@9!#jz'f!$T|$!+@J$!s7$6!s7%5O!#xj4!s+5!$?07!s+$!&gm%f0f=fKfJf<Q9D!#If+zO3S@:fBfPfQf^!#DR$;!#y$$i3Q7__sat1!#st$Qi3R!s7&5!s7$R!s='S5cstr!#t2$Si3T!s5$!&a2$T!sr$!$uI%i3U2E!s>%U!#to$i3V2H!t,%Vi3W3H1!sl%Wi3X2!sx&Xi3Y2q!s2%Yi3Z3H1!#xD$Zi3[3H1!$@c$[i3\3H1!$@v$\!sk']3H1!t?%]i3^2!tc&^!tc$hi3_2H9!s8$_i3`2H8!s2$`i3a2H!&cV$a!ti'b2H!uk%!#{w$N!s+$g!s8$!$B?AO4!#@Z$3Ef0O1Q?3g03cgQ?9Q?<f0O3i3c2N!#Rg$c!#{f'!$?9:1qQ>|Q1DQ>{!#qL5!yl$!+@`&!#E7+1jO3S@!&b9+@!,mA%@!+9`%O2g03dAp+025!#xR%!s'$!%XZ$!#xR'4!#xR/5p!'t,%@=!#?o%!$ys$@>O!#xU,0O1O1S@?O3fVfUfW!|o$!&/S$!&,o%!%Wm$fX!&#k$@@!tB%2S@!t^$4!%>S%7!s=&!&&='7Q@@!&,w61E!%@@$!sL%8Q1ZfY!}{$\Q;!#kZ$@BO2S@C!#E7%WQ!%Yz$@AQ!%Y['1Zp!&d-$!#lA0e!se%DO2S@E!%Y}/@Bf!%Y^11q!xO%Q!%DR6fYO3S@F!#vx/nO3S@G!%D2$1[Q?Z!tL/!%<b$O2Q1[Q7[!tf3f!tf%!$wE&<XO3f!#_S'HQ@FQ@GO3S@IO1!%[F%!%D4$!ti'f0!%GX&OQ8`!t4&_Q?!$m@$@J!%[%03l!sh%O2!uI0ZO3S@!'`h/1oO3S@LO2S@Mg03f!%GV&@M!%[U/HQ2J!#EB/0O3S@NO3!-p{&!u@-KQ@LO3S@OO!%[i'|Q2JQ@NO2S@P!%[N0fQ!sW&2f0O4!$H%%!|p$Q1DQ@!&Ie+Q!#Zq&7[!|1%7\Q?!-;9,@O!sQ-!#ZM%7^!|\+!+-L%S@QQ?!-;J%!xb'@PQ!v]+!#{B%HQ2a!ue01O3S@RO3!t2-_!}x422O3S@!$Pc+@S!#Pp%!%_h$3fQ1!+2</23O3S@T!s6$!z?,f0!sJ04O3S@U!z1+2i!z10!-G5%S@VQ1!%Mc0!s^$!$~\21l!sT%XO2S@YO2S@Z!yN/KQ!%bX3!z8%!sM1iQ<bQ<cf0Q@VQ@Y!#QQ,gQ@!&~V'Q?rQ2gO1S@[Q?rQ@UO1S@\O3S@]!#Q???v!sn$[!#N;%@[O2Q@UQ@\!s7'\O2O<f2O4Q@]!#PS2!-\j$S@^!s90!w^$_!#PS4;!#PS&@`!s>46HO3S@aO2S@bQ8wQ@^Q@_Q@`Q@a!#O]E;!sp-!#PS-;!#6|$c!#PSP!st/@c!'Q03`O4Q@b!#PS%<O!%a,0!,{<$@d!#P;-fbO3S@e!#P8/e!#P`68O3S@f!sN0f!#P`$!&\U09O3S@gQ2Pf~!'R8=:!#Y8%!#[&'!$t:7N!#^Q'T!$t7+!&-t$!%OS4P!sS&!#BZ0!tm/fhO3S@h!$uw%!si03C!t]197!s9'!#_B+3!+%h$!#_2&!-#`%O2Q3F!#_&0!s@$!%EV13!-QQ$Q3F!s\'!$r_$!,~7%S@ieQ@i!#eR+SO!#eR8T!#eR7T!ur+!v-,!s:'S@j!#eO6!sE%!tt2@j!tt%@j!tt1!sY%U!sx+keQ@kQ97!'Wj$!tt/8{!tm0!'Wd%O2Q8|!tT1!s@$!tM+8}Q1WQ8|!tE2!yH-F!$ut&@leQ@l!'QJ'=!'Pm/@mQ9Jf>!'Pa$@n!,#b6!%e@1!'Lo';O3!#Ws+<qO!'oU+!#Vt0!'O>-!t_%o!$vq%!s?$@o!%f0%!t27A!t2+!s:+9WO3Q5@!t=+!#VtLN!'MR2!s2+!&<:2!$RZO8RQ>j!#QHD!#PhV!#PZ%^!#PZHh!#PL1!$yQfS!#SvJ!'F&+!%hwc^!'r'-!%h^$O!,'3k<T!#QG+!}T%!$:<$!s7$!|@'p!%[[&W!,=I&@qQ6!&>a+f4Q<YO2!#Qz$!'<k%!%i/9!#QyI!%iA']!$Ki$CQ<LfO!#70+vO3fNfHp!,~w%2;O9!ut$!$K|$!%Gi$bpB!%iE;frO3S@r!#A7/!%8^&<{!%i$+!#Ou%p!#Oo'!%IKeS!s+$!#S-/!s+$U!tx,@VQ@Y!tT$O!%if=e!w2$!#C423O3S@sQ?DO!#J=+eQ<|Q@TQ@TO2Q<~Q@!+r}%df1O6i3d2P!#|o$d!#Qn%!$KU01!$KU2!#Ql%!sD'!$NT/!#Lm5!$$l'Q?6Q1[Q?:Q<>O2O4S@t!$+,6Q?7Q!$DJ$@D!sM%u!%jL3!s`%!s4+u!%jL8@@Q@E!%jL-5p+01\!%jL0@A!%jL11E!#Qc'!&-Z$6!#Pl%9p+027!#QK,9Q1ZfZQ;sO2O2S@v!#QU1@v!#M\-1>Q@CO2!#PN$!s}$!$n,-Q7s!#T9%5p!+H]%27O3Q@@O2Q!$mg/7!sK,Q@@O5O6i3e3Hk!$'/$ei3f2!s2&fg03g2!sU/>Q@?fVfUp+01RfT!#Co%1!#Co11!#Bw&7YQ2Pfq!#@{1!$I'%S@wO2S@x!#B`>A!#B`6A!#B`9C!#B`<OQ2PfG!tV0c!sM'f3!#=E%y!+/-J!'eZ'!%{k+;O3S@z!#=W+!+-0B!+,=D!++hD!'Z'D!'WwD!++t,!+#qb!s+$!%[o$uS@{!+#a;1EQ!,tc$[f4Q;LO2O3Q@qQ?pQ!'~`g@|!%lf&1k!%lf$@s!y7&EO!%[9&=p!#\{&}!sO%!zw%9!sG1;O2f7fafhfxf|p+01c!%lo/!#7;$!#7S?!%lu7!#^Q'!s'$4O2S@~!tO&!,u\$A0!%m>+A1!%m>7@>!%/?$A!%[w$SA3!s?,4ZO2SA4!%m>EA2QA4!$r<b@>!t\$!#Rp$>!%m>;!#R}$?0Q1DQ>~!#bk5VO3SA!#iK$!#bk/kO3SA!#i\'QA!#i]$QA!&9n$A7O2SA8!#SX$!#;G'?rQ>}O1SA9Q?rQ7XO1SA:O3SA;O1SA<Q1DQA;Q!sb%=O2SA>Q8wQ?0QA8QA<QA=g03hiQ>~QA;!#UyB>}QA9!uv&A9O2Q7XQA:!s7':O2O<SA?O3Q4_!sw$7!tI%QA?Q4aQA7O1O6O6f0O4QA>!#VD22!#VD$A@!s902O3SAA!#VD42!#VD&AB!s>46HO3SACO2SADQ8wQA@QAAQABQAC!#UNE2!sp-!#VD-!zo&E!#VDP!st/AE!#VD3WO4QAD!#9S%3!#9S13!#Ut&@F!#Ud/F!s>+L!s>0L!#:''_Q2Pfu!#Ul=1!#Ul>!%tq-!#:>'G!#:>6G!#:>&?d!#:#3!{S'aO3SAFQ2PfM!t_0s!#UY-!-bl&!#T2+y!#T'0y!#Qf&2{!#Sj1y!#Sc42{!#HQ$2{!#RD8fdO3SA!+{N$SAHeQAH!#Uf+L!#Uf9M!#Uf7M!#Uf+?f!#UT6M!#UT6?fO2SAIQ1WQ?f!tr2!s\$!#Z-&SAJeQAJQ97!$8>+!te'?h!t^0!$7i%O2Q?i!$8x1h!tP+?j!t5&!$7p&AKeQAK!#U:$@mQ9GQ@n!+#:-B!#UK-Q9JfC!$-I&!+#$R!$+J,!$,g&!'~e'!'~Z'!'~O'!$+n'5;Q!'~6:!'}s'!'}]'!'}O'!sn+!'}X+QO3SA!$-O,!'|g8AM!t|&AM!%N=/AN!#Uw7!%y&,!'|/$!s1%]!%xR-!$,1/!%x^,!'{Y$!s1%`!sW3!$,9~X!v1$!%xV@iO1!#QS$!'zb~!'zbM2!ta-!'zNMQ!'y-D!#E2D!'wDD!'vof!'z1,!'oz1AOO!%zr~!%zr5!&&JNyQ9zQ!'m{'3Q1[f!'^f&=PO!$a9$1TQ1[f9f;!$'L&!sR$!-jH&WQ!/Gq%9|Q!'lW~!'lWMAP!%}j$;}Q9:Q<!-s0%!#8D'Y!#8r&!#NP'!s8/<!-s_-!sC&O1!s=$!sR,6p!&Yb&G!%n_$?!%}P5M!sP1O!%}P%Jfufw!#Hx&Ep!'j/&!sJ$!s^$R!%}G-3!'iy,!%}G%!#[=0!#Hz1Jp!%t@$!tR&!#?T$!%}G1!#[4v6i3g!'ig$!$,C$!$+q$!#[J5i3h3PG!$--$hO4QA3!%~&&@?O2SAQ!%~&+!$&C$ARO!'it?6fWO2SA!#y0%A0!#@t$A1QAS!#AY$!'hV02MfNO1QA5O2SAT!s;$!#aO&0!si11[QA0Q3{O2f0!sp+!-M,-!$+^'1kO2SAUQ!#y11c!#:3$VO!&#=,!wr&!,,D$?4O2SAW!#=c%X!'$l-!#F/%!$zf+A!%y=%AW!tZ8Mf|O1QA6O2SAZ!t=,!s{$Q!-NS2p+0!-4N$SA!,D%'!t@'\!t@,\!t@6!#M2$A8!t-2!tR&}O1!$|j$!s~5]!s~,]!s~/f0!$2Y$iRSA^!{j$!#^V%!v}%!#[L$O2SA_!#H#-SA`!$mn5!&'o%O1SAaQ?6fPp+01TfZfLf0O:!wH,A`QAaO2Q3efP!|/$1TQ3cQA`O2O2!wo1!tS$8!y~$!uH+!/%V$Ab!tP63!$o@'!t+$Q!t+'!v=%QO1Q7]O2QAb!t63MfRO1Q?[O2SA!$Yp$!vw/p!#\R%!$&}$!x71gO!#d/$!vI'!tj$d!w4,d!w4&c!w4&!uR2!#`{&!sf1e!uR64!uR1!&+%$!&ou$!sq%:p!,%k%A!zU%!t7&!{:+7!t&%g!t&66!x$,h!t,%TO!#F8&P!z{%!t2-0O2Q??O2SAif^O6!uI,Ai!t9&6!t9%j!t965!u=1S!u=4;!v5$!}k%!$uU$<!#}y/2O3SAk!uO/8!sj$!$~t+W!u@%l!&qx'^!u7,!t+$1!x55i!x5%SAmf_O6SAn!tJ&;Q@R!uQ$m!vd/QAhO4SAo!u/0<!tl%2SAp!wF/!tx%?D!xR+!/$C$Aq!v;68!wN,r!v>%V!wN-!$yt,DO1Q@SO2SAsf{!wI/1[QAs!uS3j!zb0!/+=$AtQAl!t2%U!wJ-@}!w>,>Q@U!u7+@!'}c+:!w61>x!$yB$!tt5EO1Q@sO2SAuf|O6SAv!t$&=Q@!yJ+u!v:4QArO4SAw!v|0>p!,4R%1!&]B%Q7e!#6X7m!x6%x!$ZK'Pfb!ta,FO1Q@WO2SAyf}O6SAz!st&>w!t\$y!u_$O3SA{!%S12!-S-1f`O3O2SA|!#357!%$j-p!$@>$O2QAxO2SA}!uc&!$0&$A~O2SB!~w'A~!#`@$B1QA|O2SB2O2SB3Q1qQ!sJ/4ZO2SB4!sJ&5O2SB6Q8wQB0QB2!s+$5g01f8SB7!s4$0Q3lp-0QB0O2O3!#`}@B1QB!#`}cA~!uA$!#]t$~!#`}0A|QA|!sB'|O2O<O6SB8Q8!w3$B!--$&!#6B$B4!s5+SB9!u0D!yk&}!sC/!w4,!sk$:!sB/4ZO1SB;O2!ugfB!#`]&B:O!$y~&!s=$O3eQ3{QB;!uv%!-0^2!$8'%B9!$5$,@d!$3y27O3SB<Q2Pf|!#]3=8!$3yGL!#]#6!#^A%!#p?3!#YF&!#p?434Q2PfR!t]/3>!tH+!#p8=!#p;4!-LT+?!&lz&B=!#o}1SB>!$,@8K!$\Z1=B!+T'-SB?!$\Z4O!#U{E!$UZE!s+5^Q5lO3SB!s7+!&l#-i!#Y#%8VO3SBAQ5xO3SBBQ5[Q=I!$Xsf=IQ5[Q!+r['!sr`!'ld%!+M?'B!'\EC!'jH99O6SBD!t;A!u{%!+td+7!#sji!#Tg$u!#T@<!#<#,1[f2f3O2SBEQ8`!$X2$SBFQ4Z!$XO'f7Q60O2!%po$f:!se,69f8O2SBG!%\+'3f4O2SBHO!$Xv:!#T$Nu!#Dh/MfaO1Q3CO2!#9r7PO1Q?h!#@r326O2O2SB!,-D+!/47$BJ!#>E$a!#SA'D!$/5$6Q?h!sy-3C!tH&f8fGfs!$Z-&!#QB,!#u;ApB2135O4QB3!s>%!#QV$!sn%f!s21!&#D+!#I4&RO1Q7VO2QAe!#@<'!#Fh'3uQAg!#F/,!#Ep+3}QAjO2QAnQ!#C6'!#C#-2MfVO!-hm&V!%2b%Aq!#BS,!#BA/2MfU!sU+U!sU'tO2QAvQAwQAzQ!#>x$B3QB6QB8!#7z%;!#n^1;!#6k$!#8106O3SBKQ2Pf{!#811B<!#7|EK!#7|6K!#7|&AI!#7e33Q2PfQ!#7e/7!#7eI!#71:!s+$B?!$=K18P!#6toZQ9gO3SBLQ5[QBA!#5Cf!$fD$9g!srJB!'zDf8!$gh%BM!u>1BD!#5U~!#5U4f0f6O2QBF!#Ql&f!#3^$f7!#5@&!{c&B!$G-%BG!00M$!#5,p!#4q-OO1Q?g!#4q45!#L8/C!{B%!#6o$Q2Mf`O1Q@h!sH%!}X$`O1!#5+'C!#5+$5Q?g!t4-@h!s_&f:fPfr!#5+T!#4~P!%a]8!sL$Qp!$[Q+?5Q!%WJ$?;!#KJ2QO1Q?ZO2SBN!#8L7@O1!$[y$@H!#Y%1BO!xO'QBO!#W=$BN!#W=%!$\<'2QQ7_!sN+7!$[;&O!vs$7`Q!$[q$1HQ1!%CD:f0!%C8%<!%C8,UO2SBP!$Ym&fPQ@Rf!'$;%!%D29@R!%WQ/3t!'I4%!sT9Ak!tC1!sL'!t,+f0!tX&VO2SBQ!tX&Q!s='!#S[$2SBR!vb%!th0BRQBPO!%F/0!s['EO2SBS!t7/!/:{&XO2SBT!$_%-!x/%YO1QAFO2SBU!x/8HO1QBK!{b41n!{b0!$X5$BV!xA,V!xA&!%2s,f!-'E/BSQBQ!u=1?F!t{&WO2SBWO3Q!,dR$!sC$2F!ue,;!w1$F!,dR%1H!,dR1N0!#L|$r!v7,GO2QBT!,dM&!s:&fX!tN%!s5%HfY!$b`&!s7%IfZ!&>?$2Ff[!tN$!vY1\O1QAGO2SBX!vY4!|F$@!#3:51!vV0?!vV%!#fX+B!#fX%B!&+v+NQ7`!t`&JQ!/@F5p!/=k&LO!%KL0D!/`a,1O1Q!/`T&TQ!/`''2O1O1SBZO!$j&&!/L`$3O!/Nh'B[!sW$e!0RQ$!sr$4!#5-+!v025!#D7%SB\!v055!#D7&!#Cz4!#g6+B!#g6%B!&-;'2ji3i3NK!'oW$i!s9$!%Oi$!%Oc%i3j3r!,rn$3j!v<8JO2SB^QB^!v?2Cfd!v?'!vc%!x>%!#u=&!#?y$O!#r],!/Kp'!vJ,p!$+H&!/S`%!%YU&NO!#\i,NO1Q3<!vP+!$5+&C!/9z02!07/$!vs2p!#Fo'O2SB!#5X%BJ!vP,!&Cu$QB_!vP$+01h!sx,D!&kx4?!zP3!-g9$B`O2SBa!&l52J!&dT$[Q7~!s^38!s^%!/wA$!#_0$KQ!,Pt/!&lJ,!$2~$27Q8BO1!&lO9Jp+02M!&gn/Mf!&lOB!,V}&f!&gN+Nf!&lOGLp+02O!s`&;!+4I'!wE6!/;i-fpO3O2SB!#k^8WO1Q8{O2Q:!/PU'!+#R$SB!#kL+B!#kL%Bc!{J'!&6_CBe!w\0IQBa!w]&|QB`O2O3SBf!wK&!$s00@O!%_9,J!xr&@Q!w}$!tp'FO!#dq/!#g#'E!#j<'4SBg!&lu8BQ::!#{=$!,]L&!x,-L!wP/SBh!&lu8CQ:>!si%!xp0!+a~%!si1i!&lc7:Cp!xy31!xy4MSBj!&:6/!&lG9!/:|$Bk!&lGIQf!&lG1!06a%!sE'!tU'!&lG4QQ<}!wb,Q!'?K$!&l0'!wU5L!wU,!zc6Z!zc/s!zc%l!zc8ZO1Q<]O2Q:Z!t?%!#vD$Bm!z`,m!z`&l!z`+!&<x6Bn!vb5;n!&l9DBk!&l9/!'eA$Bo!vR+P!xg'!te$p!vU2PQ!+bs/!y[&FQ!#4M1!'@f%O2SBq!&l%$!vp+;qO2O1SBr!&l94!v@%YO1Q@rO2SBs!v`$SBt!vc3YO1Q<yO2!'F`$Bu!&lK$BvO2SBw!ve'v!#j]%xQBsO2SByO2SB!+wN$TQ!sz%Bu!&Y0$B!sO$|!s`'{!#js%}!s`&~!&38$BwQByQB|QB~!#hKAtQB!%I-&BtO2SC0QBv!s~$!#h$`BuQBu!t#'uO2SC1!&ju-C2!&4IBBxQB!+U$c!uA%C!#l7/BsQB!%L&&!vS$C3O<O6!%N95rO3SC4Q<}O!${s,C4O1SC5Q?rQ<}O1SC6O3SC7!$LxBC4QC5!tD&C5O2Q<}QC6!s7'6O2O<fGO4SC8QC7!$xT/sO3SC9O1SC!+'v&?rQC!#w6$C;!$xZ2IO3SC<O1SC=!sT-!#HF$C>Q!'l>&!#>l$3SC?!'[l8!$H^-yO3Q2PfeO3SC@!#[#/@:!#[#/SCAQ97!s<'SCB!%`#5{O3SC!,~`$!$E^&C!,F0'2U!s3'SCDO!$Ei'SCEQ9;!sA%!&kI$CF!$GA+CDO2Q1WQC!$xC&SCG!$I52|!$tP&CHeSCIQC!$I5,!'@9'CJ!$I82eO!$I86e!#mq'!#n,+!s:'SCK!u-/L!$IM+!sH%!u5&M!u5-K!u5&K!u5+N!$IP/f!t%+OeSCPQCOQ97Q!'@[&CQ!%[h8VO3SCR!w-1R!w-/!s3%SCS!t~/T!w-$R!tw,U!tw-S!tw&S!tw+V!tw&!+}f%SCWeSCXQCW!$J=+JQ!$x97!s%+!$I`2!$HU&A!%Op38L!#pr%!$IJ:V!sj3!,G\'!%P&+zQ9Y!$I<5!%Rr;9!|3$Y!sw3!$cl+M!%R@7!tc,!$Kn&!sj5!,I$/!$yi&8L!tl/!$yn7SCZ!#sWC!&rB%8Q8P!'Dj6!#sv&!'E7,!,H$/!'Do0=D!sC08!$K>0SC[!%QR~1@Q5^!%Ot,G!%Q?0SC\!$K&~1!%Rx0!,H<'6GO2SC]!tW0^!$H~Ck!#f`Z!$},P!'Vt,C_!#h-_C]!%Q40C`!#wBf!'{y'C!/+,C!%RM,!t?;q!#iJ_!#i<$!#{X5Z!+?Y$5uO3SCb!&yI$Cc!wMI!sh$Cc!&KG'!#xo3!$mck!$N`%Q!#6\:!%Rt'3!#8X'f8O2SCd!%R~-SCe!sP2Cd!0e9$!sF'!&_z&@p!0e?$TQ63f3!#8S$g!s_&8!%SP$ChQ!'jR&f9!s9&i!%ig+9O2Q1Wf9!&W-&Cj!#G~-f7!tm%!$\Z%Cl!#Gu'f7!-h#&!%#;'!0<I&Cm!#GA$Cn!#K_'Cn!#k#$CkO!#zg:!$P%gf0!%nl2\O3SC!'X8&:!/WZ&Q4rQ2UQ!s?&p+02TQCo!sD$Mp!-Vb$f6f<f[fkp!-nd&Z!#O2$?SC!/Df$!%&^6!#KY4jO!-Ow0DO3O2SC!0G}%CrQ!#Kf1jO1Q<wO!#b^3P!v{'s!v{&t!v{,t!v{&qO2!$OE~!$O%-UO4QBz!&R39J!#ZG$!-[1$!&R3HG!w<$fmflfkfgff!&}r8D!&}r-BaQBeQBfQBgQBhQBiQ!#U~+2Q!#RB:2!&}rABk!sd$oO3Q!#Qx;Bq!&}r$!#Q?0!#O~'6?O2SCuO2SCv!wi'u!#P`$Cw!#LQ%xO2SCy!s`4HO2SCzO2SC{!s`'z!#P`$C|!s`&}!#P`$CvQCxQC{QC}!#P`FC0QCu!ss$!#PUfC1!&~0-C~!#PJBCwQC!,#[c!u6%C~!#PJ4!#P?%!#Ni$C:QC;QC=QC>Q!#Md:C@QCAQCBQCEQCFQCGQ!#KJ$CJQCLQCMQCNQ!#IP$CQQCTQCUQCVQ!#GpQ!#DE,!#BqD!#AmD!#@^D!#?CD!#>nD!#>A~!#>AUCb!'$`$D0!#>$MD0!#>$~!#>$ICeQCfQCgQ!#<n$CiQ!#<H'!#<4$Cm!~M%D1!#7o'D1!#;l~!#;l+Q!#:`C!#:6$Cs!tq&2!tq,2!#9b~!#9b<Cy!#9b~!#9b+!$&8:!&=]&3i!s2$!&=]$!&=W%f[f1f5fSfKfCfAO;p+01J!&a~X1!&a~&!$#^4BWO3QB!#D0%!s`$QQBQ!&`w,!#}4$W!&`w1o!s+'!%@Ah!#@n&A!-n?$Q!#@I$AZQAV!#nU'!$LP$D!%GB'QD3!$\m%T!yK$QAUftO6Q@=fYO6!#g6%5fVO2fFO6QAQQAR!%&;$FfVfUfTO3O<O!$gy$!u9%F!%lz/0!%lz4!uk$ji3k2_!&@w$!',r$i!&@S,!uh%!uq2!s+$k!&h1B!xq%!sLHm!sLHn!sLHo!sLG3j!sL712R!sL$212r!v@$!vl%!|/$!&g2%s!s+$qQ6_eQ3vQ6`Q6aQ1=g03kFSD4!zK&D4O!&Ms&D4Q1GQ1!1Wd&D4O4Q!1Wu-D4O4f1g03l`Q!/HL+D4!#r9$g03n<p+0!/H}'Op!'nD&Q!%pd&1P!%pd-!/EG$O!y}'1!1%W/p!#}|'3f2f1f3g0402!s\$!s6$mf0!/=yT3!&O]&1R!%Iz$!/8+5R!&c$+f0!&b},DQ2[Q1DQ7S!#N&&[Q7RQ1cQ16O1SD5O!/7}6RQ!s?$!$vT$DQ2\Q2_O2SD6!#It$!s$%!wo$!/=yU4!uE+S!uE<S!#P^$!uE,T!uE1?@!uE-TQ!u=:T!u=-!u27g041eSD!x5$S!xZ&R!xZ0S!xw%!xZ'!'nn$D8!x]/!+hU$D9O3!&_~$!/=Q'!/@D$!/?l$!wK&!//J,70!u+;0!u+<!w#J7!w#+V!w#%!/<>5V!,j}$[!$1S&?A!w#+l!ts'U!s<$!u%,?A!u%&!/<72!s?'!yF+mQ!0t]&!u/&!w&%W!w&&V!w&0Wp+01UO2SD:!w,&S!w,%;!w,/R!|d&8f7!/<827:!/;h7Y!1LC$[Q!/;h2:O3SD<!uf+t!uf,D!0Au/D<!uf&!/;n2!s?'!uf+uQ!0r}&!wo1!tY'Z!-H<$!$46'!tY+;O3SD!/=C'2|!tY-!/=I/D=!tY&!/;{2!s?'!tY+}Q!0q[&!w?-[!w?&Z!w?0[!vD$!{C+W!#4w2!$Og$3!&bo$!&r6'!/>6'7O1Q!/>%+38!u2,!uU+>O3SD>!u?0>!t~%!/;f3!s?'!u?'39Q!0p3&!vp'3?!t1,7@!s|/7@!s|&!/;i3@!s|2@Q!0n_&!v;+_!v;&^!v;0_p+01]O2SD?!v>&[!zT%@!vA/Z!vA&@f?!vA'!$:a$;!$7:%!v36BO3SD!|g0D!|N&!/;l3D!|g23GQ!0mX&!sP%!/<g-7D!sl&!/;o3D!sl2LQ!0l2&!uy&c!uy&b!uy0cp+01a!y6+_!y63^!us&DfC!/>\,7G!uQ/!ul+FO3SDB!tp&Q!u^3B!tp2PQ!0js&!uV-H!sd&V!uV3H!sd2UQ!0i]$!uT&g!uT&f!uT0gp!&+^$!uT&c!uT3b!uT&HfG!/>@,7I!}?&RQ2S!1KE%!t\1!uh+JO3!tf2YQ!0hm$g043WSDC!%0t%fEf9O!$#1&3e!0h1$!0hd$3g045;p!/<n'!u5,!s6$i!u5+g!z[%D!u6,f!#:6$EfLfK!$Yn$!#\J$!zK%!s[,!$Yn11b!#}m$g!$jv<1cO3SD!%u+&!#J$$!$Y{4fvO!$Yx1!0mb$!$js1fxO!$jp7!+DC$@{Q!%V[,`!-V=31hO3SDGQ2MfyO!%4Q&!$?l$!$?s$`!ua&n!sD020O2f6fVf]fmfqp+01X!+DVa!w^+l!wn$!w^+h!w^%H!%V\+DI!%V\7DD!#`%$DJ!%V\$DK!s?,4ZO2SDL!%V\EDJQDL!#]xbDD!t\$lQ1@QDD!%V\A1!#dC%1g!%S=$DM!s902O3SDNO!%S=2!zI$44O3SDO!s>46HO3SDPO2SDQQ8wQDMQDNQDOQDP!%RGD1g!sp-!%S=,!|0'R!%S=O!st0DR!%S=3LO4QDQ!|m&h!|m2h!|m'!|:$fh!|`>d!%ReO!{R%!|i0y!|i7{!sM&SDSO2SDT!|o097Q2Mfz!sp'!$-a,!s^$!$-^0!sq+O2QD!$+I,!$-F$!sD&!%Pj'DTQ1WQD!$+?&!$-5'f|!t_+UeQDUQ97!'4B'!tN+7Z!tJ0!%i0%O2Q@w!tF1!s@$!tB+@xQ1WQ@w!tB1!/?b&DVeQDV!+Hjo!%NG,!+FjD!+EKD!+D%,!%H5~!%H58Q!%E=&!yT$p!$YV$Q9:QB!''B%?aQ?bQ2U!s7+!$QJ'HO1O1!s=$M!s5&!#6f%!$l3%2!st$!%E%5<!sP1>!+CS'dfffgfkfsfwp!0xo&!-g'$!+CDUAe!%D`2!+C%tDK!%C}&DEO2SDW!%C}'!#<s&X!%C}%!%@n&FO!#Iz,LO3O2SD!%Pm$!#]o%f0Q1cQ9nO1SDZO2QD!&}?+DH!$Hj41!'&?%O1SD[O2SD\f!%Cm2!'a|62Mf!%0i-fM!tX%]Q!tB0DIQD]!st+K!}]$!#P|,LO!'@30aO3O3SD^!$dN&I!t',SD_!s3$!#Qy:!$d[&1m!$d[,HO2SD`O!$d[&C!t;0bO3SDa!/De'!#Rw8Da!s}&l!s}-GO2SDb!$du?!t7/c!#SZ'm!$e&BIO2SDcO!$e&1ftO2SDdfp!ty1DdQD`O!$d|4fuO2SDe!t-/!s@'KO2SDf!&'6,!#Rl0DeQDc!sx7vO2!s0&JO2SDg!$cfGfx!$cc@fwO2QDf!$c`+fwfK!tL%2FfxfL!$cZ+fyfM!$cW'NQ2F!u7$012N!$[g-1!&Ey/!yg%2O2SDhO2SDi!$[g24!$St$!$NM&4p!#B\%!sj2b!sj%!'4c$!#|4$5Q7X!s_,5!$[s,!$_K%7QAQ!$[s;!%~'&f!$Vl+7!$UC,g!wc%!$YD7!u603QDi!u7/3p!#IM%Dh!tz-4Q>z!u[-!vH&jQ!uG$!u,'0O!$Tf7!+Su$!$Tf&!$Y:51lQA[!+MC%p!$|g$!uL-6!uL0!x'%Q!$g-2!|F1?!/t;%27!#`n,!uj-!$l/&!#41%1!$qZ%O3Q1TQ@QQBZO2QB[Q2uQ!1Ju-6O!%#Q&!%H0%SDk!-DG1DlQ!$gT$7O!$gT&7!%@2%O2!{x58O2SDm!s3&Z!tP$9vi3l3Hrb!w~$l!s+$Gi3m3RBC!s3$mi3n4RBA!'EW$ni3o3RB0!s3$oi3p2NK!s2$p!s+$!-5`$!s8%Li3q2rapB013q!v\?1!/_s5!/_C%!vc-7!#4:$!vc'RO1Q7Z!vc'7\Q3|O!$js0TO!$gL+!15G&!%F'$1!#Qq'!%+,%P!#Qk'TQ4@!14?2!0Gx-!%CM%@s!w#9YO2SDnQDnO3fN!tY,Z!tY&g0473Q9vf6!#M2&oi3r3HeqpB213r!vJ$!,c/$!&4[$m!s+$n!s+$!#sR$p!s+$!'2^$!'2X%f}f4fyfufmfefa!'1x%8O?!sD$!#w+31p+01XfWfVfUO9fz!'Y/a!#8c4Dg!&;a/012QQDc!#v/2Dg!#v/03l!s+'013EQ2WQD^O1SDpeQDpQA^!}n%DaQDHQD[QD_fGp+01IfOfC!%Uw,D\Q3efGO!#}s+!#>2&!|W$!0?%$!#>%$O!$p],7J!%Oh,K!%Po+H!xp+`Q7JO!$q73!/kd/O!#?4$q!#?4$!#S#'np!/bH%!{%%j!xg%r!to+Dr!#wL$DqO!%U;-Dr!#515i!#51'!tm$!-{n%!%K03J!te/P!te%s!te2o!|^&SDt!th&k!th%uO2SD!$5W&D!$5W%DwQDsO2SDxO2SDyQ1qQ!sJ/!#T_$z!sJ&!sW$|Q8wQDvQDx!s+${QB7!s/$v!%Jk%Dv!}s$!#U4@wQD!$5QcDu!u<$!#U4$u!#U40DsQD!$]Z&Ds!%Jk%D}!%Jk%DwQ3efJ!xr'Dz!s5+SD~!u0D!wT%Dt!sC/!w/,1O2SE0Q!%J[fDuQE!|j%@QE0!#56'!s=$!%J[4J!%J[$JO!0yb,!/Jn$<f0O4QD~!#U4%lO!#U40lO!#^{5gO3SE1Q2Pfl!#UD1DG!#U7<!#U'$!#Si&!sZ'!s8$!#U'4}O!#^n<!&;QHLQB=O!/B7BM!$U378P!$U3/6!$U30!'#=M!$5UDB!+Fz$SE2Q5[Q9!&{=hdQ8U!$P8+!srC!/CPee!-mh+SE3!$9GB8\!sxA!v&%!$8\5!&>=d!#XE9TQ1[QBE!%I,$5!|['f6f!yI$aQ8a!%I2-8b!%I$'4f5O2SE4O!$8Q@!&>aIf!%I$0RO1Q?:O2!#7j$A`O!%fD&Q2Mf~!#Va'3O1QA_Q?:!sZ&f7f<fBfb!%:6/!#fjA!#>:$O4QD!$7a$!%Gp+3bQDr!#9f$DyQD|QD}!#31%k!#311k!#316f!#k-$k!#3-1E1!#3-Bz!#3-3z!#3-6|!#3-S!%E]?@3!&\&=!sI&!~co!%Ef%@!~Ug!$Yr%]!+/:%D!2B%$!%EyN!}qE!tOF8!tO+Z!tO'!uV,8\!%E~k!~&?f0!}|$BE!#BN&f2!v-$f6O2Q@q!#Ap+BH!|k%67O2f9O2!}thA0!%E7-Q!%y,%O2Q7]!#:y'!}p$2O1Q@~Q?4!sN&f7f=faO:!}nM!}h3!%DZ@213c!ur,DY!#^@%D!#@x%JQDYO2O2eQDWQDX!$>+&1kfLO2f>O6fwfLfKfJO3O:i3s3LR!$Dp$spB013ki3t3Sb!'V<$t!$=SBi3u3Sb!s3$3u!$;rBi3v2Kb!sR$v!sREw2C!sR%w!$<rG!$>ZCi3x2r!sx%x!$=FBO7i3y2H!sT%yi3z2gh!s2$!#hd$iQ6`e!#Rg%!#R{;f1Q2K!$<t&!-Pm$lg047RQ6kQ6k!#}~%Q!#}~/Rp+01P!#K6'NO!#}~1!1Fs%f3!0}8%49Ig04:eQ6k!$bi$Q!#}?+2f0!#}?-!sn$Mf2!#}?%<CQ6j!tA$QD8QD9f4f3!#8`%!,X]1!$8W$!#8`2J!#8`$O!#s-=KO3SE5!#8pB^!#8p3!-&c6f`O!#|hKH!#|h4PO3SE6Q!%^~%!w2%Z!w2&!sY%!ua%V!sD1XO2f6f>fEfUfYp+01@!#|hjT!wA$!xW+!-iL$E7!#|h+E8!#|h88!#O:$E9!#|h$E:!s?,4ZO2SE;!#|hEE9QE;!#L%c8!t\$!#N>$8!#|hJ!,-V$SE<!s902O3SE=O!#|h3O!#|h&E>!s>46HO3SE?O2SE@Q8wQE<QE=QE>QE?!#{rEO!sp-!#|h-!$A+$EA!#|hP!st/EA!#|h/fsO4QE@!|j&P!|j2P!|j'!|7$fP!|]>L!#|ePa!|f4!-\v6f!-\s'EBO2SEC!|l0!#|e$!,G$6f!,F}4f!,Fz,EB!#|e3!,Fw1ECQ1WQE!/Nh'!#|e'!%,a'EDeQED!'`b11TO!'`b=1UO3SEE!tg0EE!t1'2U!s3'SE!'$a1!s>$!&P=1E!'$a%E!'$a1!t>/VO3SE!&R1%EHeQEH!#}Mz!#Fc4!s+%9`!/JM=!/J-/!&Ls29]!&La~!&La79h!&LI~!&LIN7tO2SEI!&LG;!$$e~!$$eJVO!,Eh21^O3SE!'z<%!}'%!,Ee0!s50E!20$/!,E_$EJ!sL+6p+01h!s|%2!t>$!$%/4!%8#$!sP,f!$%/'LfNfOfSf[f_fgp!$VE&i!$%+U7C!$%+~!$%+$E:!$%+'9O2SEK!$%++!$R1$EL!&F'72vQE7O2SEMQ1TQE8Q!2A\&!$#G0f4!#|n/IO3O3SE!#xy0JQ!#x51BO2O2SEOO2SEP!#xy11U!#xy/!x~%!%aP5!&Y5$EQ!#v}+1!-zA/1LO!%QI+1!,CG,1!&>D$!#ht4Q!$&{'ER!#yE8!t[%!,Cc/1X!#yEU1TQEP!u[/T!vE$O2QEO!uF-!-xo/1K!uF/!-0H%1KQ!ux$!uQ'Q!uQ176!uE%S!#yI:!/,Q21EO2!xP$!tb'!,Af/1W!#y[21!$&\0MO3SE!'F%&!#J99!$+j&XO1O6QDm!#ws%{3Hr!%_b${i3|3ri!$eQ$|!sp=QET!sq&W!#w$,!'bL$!$+[HN!$+['X!$+[B!|I$U!$+[3_O2SEVf[!$+[0EV!uN%1!#vf2`O2SEW!t-/!s@';O2SEX!$+[;EWQEU!sx7aO!$+[&:O2SEY!$+[Hc!$+[AbO2QEX!$+[,bf;!$+['cf<!$+[,df=!$+['>!$+[2!s:'!x2=!wU/U!wU+_!$#w71`p!#8i%1!$#w'E!%dw-!#8}-W!#Ac&!$$40!$#`9!s`/\!+?-,!#xD&mQDb!wc'13{!s+$G!s+$m!s+$n!s+$op!$#99!{1$q!u}JT!u}+^!{>->!$#@2!$W`$U!v++?O1QEE!v+-!#B{%!$T4$3T!$#4+BO1O!$#40!''e&!$#4$3Z!vB&E!vB+E!vB2[!vB5!tu%FO2SEZQEZO3fEQ3^QDopB!#~b'{!s+$!#~bNef1faf]fUfMfIfEfDfCf5O?fe!#~>s!|J$!#~>1EU!#~>2EY!#~>1!uI%{f8f3f6!-8+$!$$K31Rfxf8f7f6!$x~%EQ2WQENO1SE[eQE[!#~g%T!xv0JO3QE7!#:F5O!#:F+\f5f4fpf7f3!&V,0E7QE\!#k5$4!x]$EMO!#~w-5QES!sE%!/n;$1TQ30Q75!sK+Dk!#<',!zU%!#<-/SE]O2SE^!t>'!%p_%!$1v$O!#~P-E]QER!t:%!sA$!/3j0!}6&RQ2S!371%2QD;O2SE!-vB&D!2&G$SE`!sT&O2SEaO2SEbQ1qQ!sN/!#U]$c!sN-dO2SEeQ8wQE_QEa!s+$dQB7!s/$_!#}j%E_!#}jDE`QEc!#V6c;!uD$!#V6$;!#V60!v$'!s,%!#TF%!u>&O<O6SEf!#}v%E`!#4o%!w~%Ec!s5+SEg!u<D!#}v%:!#}v4S!#}v&h!#}vh;QEh!#}v&h!#3x'!s=$!#}v4!uk$e!ur-!uJ'!#}v%Eg!#VE%T!#VE1TO!#`15OO3SEiQ!'T}5E!'-b$!#_|=!#Tz&!sZ'!s8$!#V<4!%Ze+!#qnG!#qk9;?!#}?/!%TA35!#r&0!s=%!%TM%5!0@g%!#qxa!#zK$E!&GqgEI!#}OO!#|XE!&GD87!/ifB!uK%!'yW3!#R4]!#qd7TQ1[Q6!#p<$!$zi$EQ1@f5!#|e$W!327'qf8!#5d&4!sS%3O2!#qcY!#q]+!#>4%3OO2QD@!#6a$?!#3J$f!#Q}'[O1QD?!sR&f7f<fJ!'Mh/!#|FJEb!#|F-E^Q4MQEbQEeQEf!}Q&S!}Q2S!}Q7N!#j\$S!}N3i!}NCb!}N4b!}N7d!}NN!-1Y85M!'XuJ!#Yx?]!#y//SEj!{RCEj!/+W%!zdX!z^5T!#y>$1!#y>'!vG$60QBH!$+S$!z1F!$'X06p!133&\O2SE!'Bz%1Z!wN%Z!#>>$>O!#Sq+ZO1QEk!#=u%>O1!z[%>O1f7!-?L5!#xs>!z=0!#w;,!#xsC2M!&3-$!tQ$!&oR%!#k{$1TQE9!sF&O2O2eQEKQELO6f^f4f3!+fN$O:i3}3LR'!s~$}!#Ch%!,=,${i3~2!0qJ$3~!s+$|Q6ae!'/w&!+z/%:!s+$;!2U8+Jp!&|/&LO!%3A&KQ25Q3zO1Q6TO3!#[T%!&AR%G!sa,Hp!2UV&J!sa+I!#vE/!t'$!&@S'1FO!#vE1!&&K$!t0%!#HT+!%9_F3o!sLHp!sLHH!#zwGI!sLHJ!sLHK!sLHL!sLHq!#|3Bi402SHpB0140i412GR!s2$1!$#:C422A!sR%2!sRE32GL!sR$3!sRE42CX!sR$4!sRE52WF!sR$5!sR?2!sR$64Hof!v4$4!0Q`$!%Fk%i472Hv!s>$!|A%Mi482Hk!s8$8!s~21!w+72X!sLH0!wR21!wR/!sL+1!sLH2!sLCi492M!wf%9i4:1!uW%:!sC$Li4;1!v$%!#Oa$!+^W$Wi4<2st!s>$<i4=<CEIL_RANGE__pB214=o").
Qed.

Lemma rmrep_meta_set_avail : forall st m g v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  rmrep (upd_meta g (m_set_avail v) st) (write_to_mem m (wa (conc st g + 24)) (le4 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. change 24 with (Z.of_nat 24).
  apply (rmrep_meta_store4 st m g (m_set_avail v) 24%nat v); auto; intros; reflexivity.
Qed.

Lemma rmrep_set_active : forall st m sc v,
  rmrep st m -> 0 <= sc < 48 ->
  rmrep (set_active sc v st) (write_to_mem m (wa (RCTX + 80 + 8 * sc)) (le8 (pw st v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc v MR Hsc. pose proof MR as (WF & (C1 & C2 & C3 & C4 & C5 & C6) & (G1 & G2 & G3 & G4 & G5) & AR & GR & SH).
  assert (Hconc : forall q, conc (set_active sc v st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (set_active sc v st) q = pw st q) by (intros [q|]; reflexivity).
  assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
  pose proof (length_le8 (pw st v)) as L8.
  unfold RCTX in *.
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - unfold rmrep_ctx.
    change (rctx_head_cells (set_active sc v st)) with (rctx_head_cells st).
    change (usages (set_active sc v st)) with (usages st).
    change (unmap_seqs (set_active sc v st)) with (unmap_seqs st).
    change (bouncess (set_active sc v st)) with (bouncess st).
    assert (E6 : ctx_tail_cells (set_active sc v st) = ctx_tail_cells st).
    { unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx set_active upd_ctx c_seq c_brk set_active_map]. destruct (c_brk (s_ctx st)); reflexivity. }
    rewrite E6, actives_set_active by lia. unfold RCTX.
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply rw_cells_frame; [exact C1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + replace (388560 + 80 + 8 * sc) with ((388560 + 80) + 8 * sc) by lia. apply u64arr_write; [exact C2| rewrite L1; lia].
    + apply u64arr_frame; [exact C3|lia|rewrite L8; lia|rewrite L8, L2; lia].
    + apply u8arr_frame; [exact C4|lia|rewrite L8; lia|rewrite L8, L3; lia].
    + apply u8arr_frame; [exact C5|lia|rewrite L8; lia|rewrite L8, L4; lia].
    + apply rw_cells_frame; [exact C6|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
    + apply rw_cells_frame; [exact G1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G2|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G3|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G4|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G5|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rarea_rep_frame; [exact (proj1 MR)|exact Ha|lia|rewrite L8; lia| |exact (AR a ar Ha)].
    rewrite L8, Ca. pose proof (round_up_pg_ge (r_len ra)). cbn. lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & _ & Sb0 & Sb1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rgroup_rep_frame; [lia|rewrite L8; lia| |exact (GR b gh Hb)]. rewrite L8, Cb. cbn. lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct WF as (_ & WR & _). destruct (WR _ r' Hr') as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rshadow_rep_frame; [lia|rewrite L8; lia| |exact (SH rid r' Hr' Hk')]. rewrite L8. cbn. lia.
Qed.

Lemma rshadow_rep_le : forall st st' m rid r,
  shadow_le (get_shadow st rid) (get_shadow st' rid) -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros st st' m rid r [_ HL] [HW HB]. split; [exact HW|]. intros o v Ho Hc. apply HB; auto. Qed.

Lemma rmrep_upd_shadow : forall st m rid f,
  rmrep st m -> ticks_ok st ->
  (shadow_le (get_shadow st rid) (f (get_shadow st rid)) /\ sh_ticks (f (get_shadow st rid)) (s_tick st)) ->
  rmrep (upd_shadow rid f st) m /\ ticks_ok (upd_shadow rid f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid f MR TK [HL HT]. pose proof MR as (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (upd_shadow rid f st) q = conc st q) by (intros; reflexivity).
  assert (GS : forall rid', get_shadow (upd_shadow rid f st) rid' = if N.eqb rid' rid then f (get_shadow st rid) else get_shadow st rid').
  { intros rid'. rewrite (get_shadow_unfold (upd_shadow rid f st)). unfold upd_shadow, set_shadow. cbn [s_shadow].
    destruct (N.eqb_spec rid' rid); [subst; rewrite lookup_insert_eq; reflexivity| rewrite lookup_insert_ne by congruence; reflexivity]. }
  split.
  - split; [exact WF|]. split; [eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX]|]. split; [exact GL|].
    split; [intros a ar Ha; eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)]|].
    split; [intros b gh Hb; eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)]|].
    intros rid' r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_le; [|exact (SH rid' r' Hr' Hk')].
    rewrite GS. destruct (N.eqb_spec rid' rid); [subst; exact HL| apply shadow_le_refl].
  - destruct TK as [T1 T2]. destruct HT as [HT1 HT2]. split.
    + intros rid' sh u hl ch Hs Hu Hin. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT1; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T1; eauto| subst; rewrite lookup_empty in Hu; discriminate].
    + intros rid' sh pg t Hs Hp. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT2; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T2; eauto| subst; rewrite lookup_empty in Hp; discriminate].
Qed.

Lemma rmrep_havoc : forall st m p n, rmrep st m -> ticks_ok st -> rmrep (havoc p n st) m /\ ticks_ok (havoc p n st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p n MR TK. unfold havoc. destruct (n <=? 0); [auto|].
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst p) TK) as T0.
  set (sh := get_shadow st (fst p)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  destruct ((snd p + 4095) / 4096 <? (snd p + n) / 4096).
  - destruct (havoc_pages_le cells hav havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T0) as [L1 T1].
    set (hav1 := if snd p <? (snd p + 4095) / 4096 * 4096 then havoc_units (snd p) ((snd p + 4095) / 4096 * 4096) (s_tick st) hav else hav).
    assert (S1 : shadow_le (mkShadow cells hav havp) (mkShadow cells hav1 havp) /\ sh_ticks (mkShadow cells hav1 havp) (s_tick st)).
    { subst hav1. destruct (snd p <? _); [apply havoc_units_le; exact T0| split; [apply shadow_le_refl|exact T0]]. }
    destruct S1 as [L2 T2].
    set (hav2 := if (snd p + n) / 4096 * 4096 <? snd p + n then havoc_units ((snd p + n) / 4096 * 4096) (snd p + n) (s_tick st) hav1 else hav1).
    assert (S2 : shadow_le (mkShadow cells hav1 havp) (mkShadow cells hav2 havp) /\ sh_ticks (mkShadow cells hav2 havp) (s_tick st)).
    { subst hav2. destruct (_ <? snd p + n); [apply havoc_units_le; exact T2| split; [apply shadow_le_refl|exact T2]]. }
    destruct S2 as [L3 T3].
    destruct (havoc_pages_le cells hav2 havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T3) as [L4 T4].
    split; [|exact T4]. eapply shadow_le_trans; [exact L2|]. eapply shadow_le_trans; [exact L3|exact L4].
  - apply havoc_units_le. exact T0.
Qed.

Lemma rmrep_hdr_havoc : forall st m b, rmrep st m -> ticks_ok st -> rmrep (hdr_havoc b st) m /\ ticks_ok (hdr_havoc b st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b MR TK. unfold hdr_havoc.
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst b) TK) as T0.
  set (sh := get_shadow st (fst b)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  apply hav_unit_step. exact T0.
Qed.

Lemma rmrep_transport_high : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> W_high W -> rmrep st m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#'cCp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001X!s4-10Vg0122S10g012US11g005nS12Q!s%1g004RS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00@KS1;Q10Q11Q!sP%<O1S1=O1pB1000S1>Q1>g007VS1?g04><!t_$ncS1@f3f2O2g00e:S1Ag013QS1Bf4O1Q!s5$7bS1Cf4f3O2!s7$2L]S1Df3!sF&2NRS1E!sF/PES1F!s7%g02R9S1G!s4%!s$'g04?QS1Hf2!s>$3g04@hS1Ig00_ZS1Jf5f4!s<$B?S1K!v`&f4O2Q1@f8f6O2!uM%!s+/f0Q1Bf6!tc$Q1Cf7f6!t^$Q1D!s<+E!s<-F!s2'G!s/%!s$'!se&8f7!se+7!se+!s<,F!s2'G!s/%!sc'Hf6!s7$3Q1IQ1Jf9f8O3Q!u;,8!u;%<f:!u;;Cf:f9!tJ+:!tJ+;f:!tJ+!s2&G!s/%!u/-Df;!sW+<f;!sW+!s2&G!s/%!ty':!s5$!ty'=f<!ty0<!ty%@f>!ty;Df=!t<+?f>!t<+!s2&G!s/%!tk+Ef@f?!sK+!s2&G!s/%!t_%>!s3$!t_'Af@!t_0@!t_%DfB!t_;EfBfA!t0+CfB!t0%!s/$!s=+DfC!s=%!s/&HfB!s1$!tE'EfD!tE0D!tE%HfF!tE;FfFfE!sz%GfF!sz%E!s1$!sz'HfG!sz0GO2fDQ1BfK!|T&0@1S1LQ1?g03`2S1Mg003:S1NQ1NO2O1S1Og04C^S1PfLO1g00bPS1QO3!}Z%33S1Rg02U_S1SQ1LQ1;Q1SO1g023fS1TQ1RQ1Sg024:S1UQ!sR$4lS1Vg026?S1WQ1SO4S1Xg027;S1Y!sW$VQ!s?+Zf1g02WXS1[fNO1O6g00G>S1\Q1Sf0O2S1]!tZ'^oS1^g00YfS1_g02Y5S1`f1O1O2S1a!wK$LQ1Ng02]dS1bQ!sC%g0044S1cQ!#5c3Q18!#5^$dO1!s$'S1eO2Q1_O3S1f!v_%3XS1gQ!t@$\KS1h!t@%!t=$gg005QS1i!t:+2ZlS1jQ!sL&1S1kO2g02bTS1l!#7X'O2S1mQ1Lg00DeS1ng00a1S1oQ1Q!so&Q1kO3g00HfS1pO!#58'S1q!y3%i201rpB1120i213rid!s3$!|B%RQ1S!s+'!ww+Q!wr'Q1XQ1Zf3Q1[fPO1O6Q!w2%!t,$rO3!sZ>2Q1[fQ!sZ-!u@$s!tx$ZDS1t!sb$Rf5f3O3!w@$57Q1gQ!v>%5O1Q!v9%5!v9%uO2S1vg02ehS1wf3!vu%!sU'3!sU+!#:L%xO2Q1w!sc$2!|?'S1y!|B/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vQ$M!u^$NO2S1zg022LS1{!v#'{!v#&zQ1{Q1Ug01l1S1|g024N!{4'Ng025ES1}O4S1~g025^!{O-NQ1}g026]O6S20Q1{O4S21Q1YQ1|Q1~Q!s:+2!{s$7TS23!{s%!w-${!{n$24O3g0222S25!wY$S!{X'!ws8g02W;S26!uO%f3O3S27!xb-]O3S28!{+%!{C%ZOS29!sU/:O2S2;!sI'iQ2:Q!|+%!w\$0!w\$2<!{q&L!u]$b!sK,_!}m$Q!y'$g02^DS2=g02__S2>f0!|:$a9S2?O3S2@O1S2!t5%wf0O1!xq&0O1Q2!#9~'!{g$2BO2pB0120!xq'i262a!{r%6i271a!s1$7Q1zg03kFS2C!vC&2C!x7+2CQ1U!wC,2CO4S2D!wW0!s:%Ef1g03l`S2F!wW,2C!wW%GO3Q!wR/!vm%2@!s+$!vV2cQ16O1S2HO2Q!vR%!vO-!s<$1_!~F'S2I!u[582gh!uP$8i291b!s1$9!#;J&@fMfKO2f0!s}$OQ1PfNO1Q!#7m%!~jD1!~6-]O3Q!#3l&!#3g$!#3`WS!st%!#3VET!sP%sO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W621Q22f1Q23!uH&24!wm2!t^<Q!|/%S!|/-JQ!z/5!z%%!y|+Q!yw:2DQ2Ef1Q2F!tW'!yF4JQ!xX5!xR%!xM1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-K!x0hR!x0:K!x0FQ1@fQfO!}U%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-L!x6hU!x6:L!x6H!w>PX!w>LY!w>|V!w>YX!w>-M!w>hV!w>:M!w>DQ1@fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-N!wDhY!wD:N!wDF!ubJZ!ubY\!ub-O!ubhZ!ub:O!ubBQ1@fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5BN!s%$gQ1if1!#Fv$PQ!#R&02Qg04E<!#W%&\f2f1fDf0O6pB0000i2:1n!t1$:!s+$7!s{&!s^$Fd!sW%O3!tK-:!uy'NQ1?g02>ZS2RO1g019SS2SQ1Jf^!t\$4S2T!tk&2g016bS2Ug01f^S2V!#T0$O2!t|3Wg04HC!sj%`f_f3!t~$HfGf4f3Q2UQ2Vf2O1O1f0O3O:i2;2HB!u/$;i2<1H!s1$<i2=2cs!s2$=i2>1A!s1$>!u%%Q2RO1Q2TQ2WQ!t}%!t5$O4!#3f3=!s+$>g01Y\S2XQ1Bf^O!#bI&^f\O2S2Y!s5$Df\!s?&E!s?'Z!s5$F!s5'[Q1G!s2'!s'$]O2S2^O2S2_O2fWQ2XQ2YQ2_!{w$!te$]g01:lS2`g01<XS2a!z^$4!#Yf$>OS2b!sL$Q1iQ2`Q!#Y;0g006SS2!s:%!#TR$2!#Y@%S2e!s,%fO2S2gg01?eS2h!t'+Q!s~?Q!sy%2c!s/$!t#&iO1S2j!#ZF+O1S2kO2S2lg01AES2m!u0/BdS2n!t0G!s+&!t3&oO1S2p!t3/O1S2qO2S2rg01D9S2s!u:-!t0B2cQ!ss5tO2S2ug01E\S2v!ss&!wR&!tz@j!sp3wO2S2xg01G=S2y!sp%!#S,&Q1Cf_f]O2fS!z>'Q2`Q2af`!wH1`Q2gQ2hfa!s=4lQ2m!s=-n!s=&rQ2s!s=6uQ2v!s=&!t>%`Q2xQ2y!s:%!te,!t/'a!tF&b!tF1a!tF&b!t/1a!tF&!s=5!tF$b!tF-a!tF&b!tF,Q1CfcfaO2f0!t5&c!tL&d!tL1d!tL&e!t51d!tL&!s=5!tL$e!tL-d!tL&e!tL/!t,'e!t,&f!sn1e!t,&!s=5!t,$f!t,-e!t,&f!t,'Q1Cfgfe!uQ-g!t3&h!st1h!t3&i!s=4!t3$i!t3-h!t3&i!t3,!sU'i!sl&j!sl1i!sl&j!sl-i!sl&!s:$!tw%kfi!tw%!s[$k!sr&l!sr1l!sr&m!sr-l!sr&m!sr'!sS'm!sS&n!sS-m!sS&!s:%1Cfofm!tE-o!sY&p!sY-p!sY&q!s:%X!s=,!|A$r!tp+b!s=&!yS$!s=$S2z!s@0!wB$!s@&{!tw,p!uc&!s@&|!s@0!t^$!s@&}!ta2!s=&~O2S30O2S31O2S32O2fD!tl,fAg01b5S33!#dl&!#6N<!#6Z/!s;-2dO1S34!#3k135O1S36!s2%7!sA18Q2Ug00L0S39Q!s%~!s%~!s%Yg00LOS3:!u}%;O1S3<O1S3=O1S3>!v='?O1S3@!vn3A!s71O1S3B!s95C!s95D!s95E!s93!s$SS3FO1S3GO2S3H!#A\0!y_&38Q2fO2S3I!sE1g01\=S3J!#DL,Nf0i2?1xpB012?!s9%Q1Ng01cHQ1g!#Dj$O1i2@1y!sJ$@!sP%S3KQ3HQ3Ig01cfS3L!sz'!s%/i!t-$!t%'!s19i!t?'0BSS3M!tJ%dLS3N!tX+doS3OQ2PO4O2i2A1m!sb$!#C@$:S3PQ38!s%$MQ1NQ38O2Q3GQ2fg01eSS3Qg01MKS3R!tg,2UQ2U!t_:3R!so&2Uf0O1!#H3%?S3SQ3FQ2f!sD'fO2O<OB!w#/!s20!sM%!#FB03TO<p-0!ue%?QS3Ug00IFS3VO1Q1?Q3VO1g00N8S3WQ1Nf!sZ$Xg00O4S3YQ1N!sE$ORS3Zg00P6S3[!s;'PaS3\g00Q@S3]Q3]g00Q`S3^g0102S3_Q!sQ&Q3\Q!sG$Q3^g00R@S3`!sB;dS3a!tz%U<S3b!uF$!#w67!s%U!#4o+!s%1!sA>!s%0i!{o%c!s,%d!|15eO1!s$cS3fO2g00TUS3gg00T2S3h!u{$3O2S3iO4g00U_S3jO7g00VcS3k!vi7f3O6O7S3lg00B1S3mQ3]O1Q!w>9Q!w9'SOS3n!{7$b!{='S3o!s4&!z<$3S3pQ3gQ3iO4Q3jO7O8g00WG!s},^O2S3qg00Wif0f2!zR$nQ1pO!#o-$ng00X[f0f2O2Q1pO3dg00YG!uY$_f1O3O4S3ri2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!|E$Ei2F4__p!s4%F!{b%Q1AQ1gQ3ff0O2!{J%s!s7$If1!#R&/E!s+$Ff0Q1g!|v1!zD~!s%&!yWgO2S3t!u//ftO3S3ui2G7__arith!vR$GO4!#7_,UQ2V!#@N&!zD$v!#Rj2e!#tO&`Q!sC6!#AB%zQ32g04IgS3wQ1Jfofq!#A:-f=fYfXfEQ2gg01iVS3x!vu$5O1S3yQ2Ug017BS3zQ1:!#Am&2!uI%{g0078S3|Q3RQ3zQ3Rg01MjS3}Q3:Q3EO2S3~O2S40Q3R!ty'gQ3xQ!t#$!#6T$S4!#U93!#7v%42Q!t%&EQ42Q!#AT'3I!si+Q3EO1S43O2S44O2S45!#6g146!s[3!yI/2oO1S47O1S4!$+x$49O2S4:O2S4;!#<?1!#;s2!#;n+3KQ45Q4;Q!#;B^3P!tq$I!#:[&IO2Q44Q4:!s|93x!s|E!sJ$!sS$!sy%!sb+OQ3x!#=f%4!w4&!#<2%Q3y!s%$!sW%yO2S4<Q43Q49Q3QQ!#<$KS!wy$9!sn&49!#;h$S4=!#;m>!#;Y'Q3UQ!#;O-Q3XQ!#;;%Q3Z!#6&8lQ!#6LFQ!#6G%pg01j3S4>Q!#6U+!uc$?!s4&!u%$3S4@O3!#6W1Q3qQ3r!#5Y$!#5M$!#5D$!#5<$!#54/!#4{$4;!#4{8Q3u!~R+46!~$+gQ44!~E540g01NFS4AQ3EQ3!z_$BO6Q!}L$g01NeS4C!wf$:!}<%OAS4Dfsg01P\fs!|{+O2i2H1i!tu$HS4EQ3~O4O2g01R6S4F!sh&!s>'6!}j-{!#3e43O:Q2XQ2{Q31Q!#3b/!#M\&f9!#3b&l!}i-!#3P$m!#3P,4G!~H&!#30/lQ!~y=H!~y-H!~y,!#68%kO2S4I!vh$S4J!~q3K!sS&4IQ!~I%L!~IPJQ4L!~Ic4IQ4!~I'4!~I,!|/~!|/Q!s+%!#?K'kO2O3Q!{thL!{tFKe!xq-!{t8Q!{d,Q!{_1RUS4Mg01T0!{]/1!{X'N!{X&Q!{S,N!{S2lQ4G!{S=|Q30g04KGS4O!{X-!#Ut&f5!{X'r!{R'=!#V7&2O1S4PQ!#;u,Q!#;p%CO2S4QO2S4R!{f-r!u6+!{j9S!sq'CQ4S!{j4qO2S4T!tS$CO1S4UO2S4V!{r3W!{r'TQ1cQ17O1S4XO2S4Y!{zPVQ4Y!{zdTQ4T!{z'TO2Q4UQ4X!#9nRC!sZ$!sk%XO2O<S4Z!|c~!|c^q!|c$!#9f%!w:$[!|nfY!|nFW!|n+rQ4U!|n6RQ4AQ3C!#9_%\!|y&=!|y'=!|y%UIS4]g01Vd!|y8^Q4Q!|y/=Q!s9'6!tM-P!|y=}Q2~Q!|t0!#_P&f1!|t'u!|t-v!|t,_!#9F&!|^/u!|^B`!|^-`!|^4tO2S4a!vN$S4b!|V3c!|V'a!x:&d!|NPbQ4d!|NdaQ4a!{a'a!|N+!{e~!{e`t!#9J$!{Zgd!{ZFc!{Z+u!{Z<!{O8Q!{J$XA!{J8e!{J5e!{J2uQ4_!{J8fD!#gJ+f0!z-4wO2S4f!{E$AO1S4gO2S4h!yl2!z3&fQ2HO2S4i!z3PhQ4i!z3dfQ4!#^H&4fO2Q4gQ2H!#7[RA!sZ$!#_5$H!#_5B!zq~!zqBw!#7X,!w7%j!z|fi!z|E!xU,!#Uj$y!#Uj'4k!#Uj;xQ!sC6O4!s$,Q1CfrfpO2ei2I2C6!tk$Ii2J2C5!s2$J!#P3$n20010!s#$12!s/&!sF$<i2K2C4!s2$K!sR+1!sR;L2C3!s2$L!sREM2C!#7>$M!sREN2C!}G%N!sR=Q2X!$&`&2^Q1!$%u,4LfS4lg0095S4mQ2Rg02BnS4nQ4MQ1_O1O1Q3UQ2RO1O3S4o!#sQ%!se+NTS4pQ!s`&4PGS4qQ4]!s`6r!s`3Q_S4s!s`'39NS4t!tB$e!s`3u!s`3SQS4v!s`%Q!s[$g04UAS4w!s`3x!$$',4w!sX+g04W3p,4RN_!tu4y!#{?+Df]O1fO!sh&_Q4lQ!uv1`Q4pQ!uO1`Q4sQ!u$1`Q4vQ!tY-`!tY$y!#|O/!s?$a!su5a!su5a!su2a!su/Q1DfaO1f0!sC&c!sy5d!sy5d!sy2d!sy1!sM'e!s`5e!s`2e!s`,Q1Dfe!tY-g!sd5h!sd2h!sd/!sK'i!sK2i!sK'Q1Dfi!t/-k!sO2l!sO'S4z!#{\+l!x55l!vC'S4{!s<0!t~%S4|!s<0!t3%S4}Q4zO2S4~O2S50O2f@!t%%f=Q!#zh7!#lD$!#y}151Q2UQ3=O1S52O2S53!#;%75!#fj$4O1S54O2S55!#;1N53Q55!#;1b51Q5!#r+&51O2Q52Q54!#;1R=!sZ$!sk%4!#;1~!#;1Qb!uM+!s1&4!#;3$!#:{`55!#l8;!#j/1pO3S56!#;81!y3%2VQ4o!yC%7!#;4:4lQ!sC6!#ix$4{Q50f@!{K%f9!z[0!#lR$!$&0112Q35O1S58O!#l71S59!zm$9Q!#~}%5:O2S5;!zr99!zr$3O1O2S5<!zoP;Q5<!zod9Q5!#eZ&59O2Q5:!t_'!ztS!uf%!sd,!#zq$!uS'O<S5=!{-~!{-U9!{-+!wH->!{6f<!#C39!zy59!zy'r!y?%?!zy<pQ!sC6!zy&|Q4~f@!#70$f5!#6V>!s%%!$1b$!zq1@!zq$?O1S5AO2S5B!zl9@!#iz$5C!zgPBQ5C!zgd@!tL$!zg%@O2Q5AQ3y!zbS?Q3yQ4<O<S5D!zK~!zKU@O2Q4?!z;fC!z;L@!z;'u!xq%E!z;<sQ!sC6!z;&}Q4zf@!#>/$f1!z;<!$Gs1!#6H2!$9J1!z^5FQ!zV%G!zV9F!zV&H!zVPGQ5H!zVdF!tL$!zV%F!zV+!yu~!yuWF!yukH!yuLF!yu'x!x0%I!yu<vQ!sC6O4f@!#Er$!#XF/!yl4!yW%!#<t6J!yI&K!yI9J!yI&!#r7O5KQ5!#r7c5J!tL$!yI%J!yI~!yI`J!yIkL!yILJ!yI'y!x0%M!yI<wQ!sC6!#W\+i2O2G!#WF$Oi2P2G!#V~$P!#WRDQ2G!#V~$Q!sRER2G!#V~$R!#V~DS2G!#V~$S!#V~@2ZQ2]Q1|!$b:5|!$b:1`!$b:'fNf2!s}$3!#SW,g02J2S5Nfaf2O2S5O!#Ub-Q1ig03BUS5P!%3Y$3D0S5QQ19g03DZ!#UM+2S5RO2O1O1!se-Dfag03F1S5S!%4V$!sD,nQ4Mg03GKS5T!$_B%1Q4oO3!s$$4Q1A!|:$!%,#%f0O2Q1^f0g028oO!tv$U!u7&b!|`$iQ5Nfcf4O2S5Vg02;aS5WO2Q3xg02==f!tp$XO2g02AKS5Yfcg03HgS5Zfcg02:IS5[f4!sn$WQ5XO2S5\!#VQ$!$_N&i2T1k!zQ$T!vY'!sU$O!$8G5!$>:0S5]O2!#Z:'JGQ3Cg03K_Q3C!#3P$!#Y#'5^!#U}2aQ5Nfbf3O2S5_!w`2Q5Pf2O1Q!w@8bQ5Sf2!w;5Q5T!$bo$!w67!vs+c!vs,df5O2S5`Q!vn$5XO2Q5YfdQ5ZfdQ5[f5Q!vH3!vC0a!sm$_Q!uz$!uV%g03?;S5afcfaf4f3O4!#YY,5`!u\64!u\;dQ5Sf4!u\94!u\Df!u\,gf8O2!uY1gQ5ZfgQ5[f8!uYAd!sj&ef6O2S5b!ub/!tA3g!tA,hf9O2S5c!tD1hQ5ZfhQ5[f9!tDAe!sm&ff7O2S5d!tD,Q5afgfef8f7!vy$!tN/i!tN,jf;O2S5e!tN1jQ5ZfjQ5[f;!tNAh!sm&if:O2!tK,g02Smfjf;f:fcf9O5!$maJ!%8k&<O3Q1[fk!$r'+5f!sa'NQ5Nfkf<O2S5!vh%!%7>%9!sc,S5hO2O3S5i!#3E'Q5hO2S5j!s7'iQ5h!%8g$!%9$3!s?'!%9$&2A!sE$^Q1_!t;&O2S5k!sZ0!tS&!s^-!tj0<!#9w2S5l!vv%S5m!w#&2O!$pE'!vNS=!vN%l!vN-n!vN0lf=O2S5o!vN7=O3S5p!vN%q!vN-pO2S5r!vN-p!vN;p!un-!uE5Q5aflfjf=f<!zI%!uLK?!uL%n!uL-s!uL0n!%Mo$!uI5?O3S5t!uI%u!uI-tO2S5v!uI-t!uI;t!uI:!u1J@!u1%o!$~I'S5w!u10o!%OJ$!%Hv&!u1,@O3S5x!u1%y!u1-xO2S5z!u1-x!tp&k!u13x!%@~5Q2=Q2>!t8%!v;${O!$rY$!%Kl$fQ1!uZ-!u^$5afpfnfAf@!w{%!ujEB!uj%q!uj%\Q1Sf3!u>%|!uq0r!%QC$!uq$4!uq/CO3S5}!sY%~!uq-}O2S60!uq-}!%C}-4O1O1S61!u}3}!u}=4!u}'62!u}&!~:'4!}R$63!sq0!tv&!~:64O1Q!tH%!~:064!vk2!uu/s!%Sm$!%KH'!uu+DO3S65!uu$66!uu,65O2S67!uu,65!tY&u!ui2!s?+!ui65!ui+8!ui25!u%%9!ui35!ui4v!u]3:!yH3tfrfEfD!yH+!ug$u!%V#$!ug$7!ug/FO!y6%6!%Eq'_!sC,GO3S6<O2S6=!uq-<!xh/!$M9$6>!u}3<!u}=8!u}+?!u}28!uI%@!u}38!u}/S6A!xk,8O1Q!tK%!v41B!xi4!uP1HO3S6CO2S6D!uP-C!uP/9!uP%E!uP3C!uP=9!uP+F!uP29!te%G!uP39!{:99O1Q6!#Za3S6H!xY1xfvfIfH!xY%!uW1JO3!uo,i!s>,KO3S6I!u^/<!u^%J!u^3I!u^=<!u^&!u[2<!ts%K!u[3<!x,1L!u^,<O1Q!tH%!u^1M!x'5!u:-LO3S6N!u:/=!u:%O!u:3N!u:==!u:9=!tO%P!u:3=!wo9=O1Q!tE%!u71Q!wm/|fzfMfL!wm+!uA-NO3S6R!uA/?!uA%S!uA2!sX+OO3S6T!uN=@!uN9@!tf%U!uN3@!uN9!s=$!t^$@!t^%V!uZ5W!wi0!tw4PO3S6X!tw=A!tw9A!t'%Y!tw3A!tw9A!tw+A!tw%Z!tw5[!wQ+p+01Af~fQfP!#5v,!u+/RO3S6\!u+=D!u+9D!t8%]!u+3D!u+9D!u++D!u+%^!u+5_!v{-!tO-E!tO9E!s[%`!tO3E!tO9E!tO+!$sw$!tL4a!vP-Ep+01CfUfT!vS%!t\-G!t\9H!sk%b!t\3H!t\9H!t\+H!v,%c!t_5d!v'+!t3'I!s?%e!t33I!t39I!t3+I!ui9f!ug+Ip+01GfYfX!ug%!t@'K!sO%g!t@3L!t@9L!t@+L!t@9hO2!sq3M!sq9M!sq+M!sq7!u-&Mp+01Kf]f\!{D11`fO!s~9P!s~+P!s~8!$,8&p+01NQ5Np+01Pf`O2S6i!#Uv5_!#Uv9!s]$Q5Sf!s|$!#Uy4_O!#Uy0S6j!#U|3!sj%1!#S<%p+01RfbO2S6k!#S?+S6lQ5Y!sB$Q5Z!s-&[fb!#SH%S6mO2S6n!#SN0S6o!u[/1iQ6iQ5]O2S6pQ5^O4S6qO2faQ6iQ6jfZ!#iT+6iQ2UQ3BO1S6rO2S6s!v]2!sM+1cQ48O1S6tO2S6u!sM2!#i9?6sQ6u!#i9b6!tT$!#i9$6iO2Q6rQ6t!#w4RB!sZ$!sk%t!$-fEg02j@S6v!#6]+`O3Q1efEO3S6w!ue$_!zU$S6x!s4'!#73,a!sT$O!%lG+6yQ6vQ1`fR!{5&S6z!s^'!s;$O2Q!sp/1`fT!sP&!#iI,!sp${!vk34mQ3Vg00J2S6|g00J^S6}!$vl$KGS6~Q1NQ3=O2Q!s<$Q!s7&;O2S70!s:1!$+w%2!s6':O2S71!{>$72O3S73g00LnS74!#bS$3VO1O3S75!$}|,MZS76Q1NQ!s+%!$~0$4O2S77f2g00NVS78Q1NO1O4f1!sL05O2S79f3Q!sG+S7:O4S7;!#n6C!#n'EhQ1NQ!%AU&2S7<!s9'dO2S7=!#n>%!${P$2!sL+>!#nN%S7?!#oA+!tSW!$+-$_O2S7@g02lCS7AQ7<!t,+B!t,a!uZ-1!w4$C!tA'eO2S7D!uU%7=!t>+E!t>aig03NeS7F!tI&7<Q7CO3!t,+G!#rgOi!t{&!}S$3S7H!t{$!wB'O8!s$%!#rp@i2U4__x!#[~$Ui2V4__x!#pq$Vi2W4__x!#qS$Wi2X4__x!#qm$XQ!#4J2gQ1if2f4!$}\%7I!#<6$f3O2S7J!sF&!#S4$f6O2S7K!#:O$f3!s?$f6!u:%!#JL%f4!uL$f5!}~1!s+2!#t[&U!s+$V!s+$W!s+$Xf0!#;/%TO!#[2/cO3S7M!#30'!#4p,!#9[$SfcO2f3f8fDfLO9S7N!#u\$i2Y6__sat2!s6$Yi2Z!s6%3!s6$Z!#u|'!#8s$2VQ6j!#<Q6!$&v%6oQ6qQ1NQ5UfcQ6lQ6nfX!#t%$!$U\/1iQ6k!v%$Q!$}&$2eO1S7Of1O2O2S7PQ2UQ3DO1S7QO2S7R!#:077PQ7OO2S7S!#:$N7RQ7S!#:$b7!s%$!#9;$7PO2Q7QQ7O!#:$RD!sZ$!sk%O!#:$EQ!#9{-b!#9{$GO3!#8{/7M!#8w/!#9`%!#96&!#9]+T!#9]6V!#9]7!#|G%!s%24mQ3VQ6|!#9+$g02k1!s-&Z!uG'!#91&>O2O3Q73O3Q!#8|0!$#4'!#8t-77f2!#8S%6O2!#8g$:O4!#8EC!%7f7Q!%3v98O6!#4;@7>Q7A!$<X+!$2V'4!$I['S7TO2!#4D&7!#7Xe7C!#9|&oO2S7U!#7M%!#8e&!t0`7@Q7AQ7C!srg!t|&=Q!#9@'U!s}hiQ!#98+CQ7=!#98'!$]pT7HQ!%%9-!#3,$VQ7>O!zC$V!vy2!#9K&!$,?GU!#9=$!#95$!#9,$i2[4__x!$\V$[!s+$F!|D91Af6Q1^f1Q!yT$!#4y%f4f6O2!&CT$^Q1_f5!s@+7!#9R$8O!&&6%f4!s<$f8!|b$!#6P,f5!#6O'7O!&B<$!un$f7!#9c?!#9iC!s+$[!s+$!%9]&_!#CJ$W!#:&%V!#:&0eO3!#3R'!#4o+f4!#:%%UfeO2f3f5f:fFfNO<!#:$$!#9v$!#9l2lQ7Q!#9b3!sC,!$1/%!#Na0Rg0384Q6m!#Nd0!sE/:f!sE@<@!sE4!$,8$2Ea!s@%1!s@4DF!s@4!$]U$3=Y!s@,!$&{'!s$-!#<=6!uY36n!#<d9i2\2Hk!z0$\!s+$TfaQ6pQ5^fU!#OI,p!$r<$7X!#OA8p!$r9$7!${aO7XQ7!${ac6pQ6p!#NL&p!$r9LQ6wQ6yQ6zQ!#Lr4!#KI+Q!#JLD!#IAD!#H\D!#GfD!#G%Q!#G/05]!$sW/!#G1Q!#4b:!vT4IQ7JQ7KQ!#F'&!#F-$!$34$X!#F3^Q!#ED&!~B9p!{J&5^!{J:O4O4!#[b%Pp+01Nf`f_O4ei2]3RBC!uE$]i2^4RBAL!s4$^!$;MD_3RB!s3%_!sSE`2NK!s2$`!sREa3Sa!tT%a!$<ODb3Sa!$<P$b!sSEc3Sa!s3%c!sSEd2Ca!s2$d!sREe3Hr!sS%e!sSEf2!sR&f!sR712?000i2g1e!xV$gi2h2A!#N8$hi2i2A!#NR$i!t7Ej2A!v9%j!sR'1!sR62120i2k2H!tc%!#5a$!#<w$7Q2ZeQ2XQ2[Q2\Q1|!%yk5|!%yk1`!%yk'fJ!$@,'25Q1=!s%$!$;O,_!$;#0g04XIS7Z!$;+2qf0!#8F-S7[!$8J$LQ1Ng04YcS7\Q5QQ1<!$?=$cQ3cO1S7]O2S7^g04ZAS7_!s|$3O2i2l2w8!uT$l!$1S%!tg1bQ5!#;W/fcQ7Z!&J^$O1Q!tK/Q7^Q7_!sA$3!$0/%lg041eS7`!$;R/!t,/dQ5b!t,0eQ7Z!&K>%!t,85!t,%!sh,eQ5d!sh0fQ7Zf6!vS3!#;s2!s|+!vK'1O2Q7]O2Q7_!sd$3Q7`!$9^/!$;$&5c!t=0hQ7Z!#}9$!t=/3!t=C4!t=-9O1O3g02i=!wD3iQ5g!t<0kQ7Zf;!v==;!wD/f5!$o2+hQ5e!sp0jQ7Zf:!u-35!u-C5!u--:!u-%402!$;X;!$:{$!$:K$!&H|$!$:F1!&Ht,!#la,!s?'!#sr&5kQ5lO2S7aO!$$P,!u\$!$9J2!$8m$!$8=$!t@&!$880!t@:p!t@-!t57!vf&jQ5o!vf0lQ7Z!#}z$!vf/7!vf3!$8l'!$87$!$7b$!tn&!$7]0!tn:t!tn<!sj$w!s+$y!s+${!s+$!$6P0!sc%!$6P5!w-01a!$6,1!ul&nQ5NfpfA!$I_&!ur&pQ7Z!#|2$!ur/;!ur6!$6#$!$5R$6!tR$!$5M1!tU$!$5A6!tn063Q!$400!s;$6!s+$8!s+$!$3T0!sc%!$3T5!s|19Q!$2O-!uj&rQ5NftfE!uj2tQ7Z!#zw$!uj/?!uj6!$2[$6?!s+$!$2I0!ud%!$2=5!tf1@Q!$1%-!s9$F!s+$!$0m0!st%!$0a5!st1GQ!$/P+!uZ&vQ5NfxfI!uZ2xQ7Z!#zL$!uZ/C!{:7!#{9&;!#{9%!tg'_Q6I!t_&!tu%I!tu&!$/x5!tu1KQ!$-g+!st-N!st0!%2t$Q!$-Z6!st1PQ!$,L&!ui&zQ5Nf|fM!ui2|Q7ZfL!ui3G!ui7!t^%R!t^0T!t^&V!t^3T!t^2UQ!$+P&!sd-X!sd&Z!sd3X!sd2YQ!$'=$!uB&~!#Ra%AfQ!uE1!s;$Q7ZfP!uH3K!uH:iQ6\!t;&jQ1hfC!#]$$b!t`2!#TC'SO3!tj2]Q!$&{$!sV9T!sV4`Q6a!u@'p+01C!uC&EfU!uC5EQ7Z!#bA$!uC/O!zP9!tI2V!tI4bQ6d!tw%6eQ6f!tR,G!tR&IfY!tR5IQ7ZfX!tR3S!~X7gQ6hf]!ss&Lf\O2S7c!sv3LQ7Zf[!sv3V!sv1S7dfR!#T#+7cQ2UQ3@O1S7eO2S7f!#i@8c!#bB&!$Dr$7gO2S7h!#T<OfQ7h!#iMccQ7c!#h`&cO2Q7eQ7g!#iMR@!sZ$!sk%g!#iMR\!xl$!$PV$!$=c$HO!#i,'!y<-]!y<&!#i_'!uk2!#hm0!#hX&<O2S7iQ72!#hYI!#yr$f2Q77O4S7j!#zC13O2S7kf5Q79O4!#hqE!#e+G!#g&%iO2S7l!#UI1!#f6fUQ!%B{&7l!#f6s=Q7U!#f6X!#X<&!yI$!#X76!#X5k!}&$f4!yU$!#e@$LQ1Nf2!#e_$5!#e/+f3!t\$f4!#XH9!#wOFO!#dK0^O3!$47'!{m-!#4$$Nf^O2f2f;fGO8!#Y%$i2m!#w7$9!s6$m!#Y,'!#3`$2VQ7d!#Y,9!#5}+J!~7$dO4e!v2$]!s+$!#XrC!s+$!#XkEn3Sb!#X?$n!sSEo3Sb!#U+$o!#UXDp3Sb!s3%p!sSEq2Cb!s2$q!sREr3Hr!sS%r!sSEs2!sR&s!#X?<!#X:$f0!$q}$t3H!#TS%ti2u1R!s1$u!w6Hl!t2B0i2v2H!t^%v!s+$!t7%9Q2[e!yz$!&drC`!&R?+5{fJ!&OK%0O4Q1Ag04[aS7m!#X2$1`f2!$;a'!$km$4!|X'!#Co%!$%L$n!#o9$61!#?7$Lg04]6S7og04^SS7pg04:eS7q!$hc$!'4i$4`0S7rf1!#6{$Ag04aMS7sQ!$gs&1`f6O1f3!#=o$1=Q4]!t\$3UQ1=O1S7tO3S7!%Dc%!tZ%!tK$^f2Q1cQ1dO1S7vO2O2S7w!}w1i2w1v!}^$wi2x1o!s1$x!#?H$!ur%bQ!&|U&x!ui/!u_'1u!u_&Q7oQ7pQ7q!$io$!tP$!uK-Q!uF%!$lH$`f7!uF&!u+$!tc3!t^%!tY%g04beS7xfdfbf5f4O4f0!th&dQ!$X`&u!th76>!th4if:!th<!#sB$`f:!thKfDf8f7f6!#JX%!$DB&7O!#Oq2!$YY%1!$Ja/!#=\$h!sU-g!v9,!y~&7!#A8$y!#5$2!t%$nQ!'+9'7O1Q7yO3Q!'+4-Q!#NE$1AQ6A!t@08!t@'6B!so3!$Y4%!so/Q7xfifgf:f9!$Fz0:!u^7;!u^<;!u^4;!u^+;!u^%z!u^C;O1Q7z!tm11AQ6L!t80<!uV+M!sg3!$V]%!sg,Q7xfmfkf>f=!$GH3>!uB<?!uB4?O1Q!$TQ$!u6?!sL&!tM-!s|/@!u-+W!s_3@O1Q6V!s_+Q7xfqfofBfA!#O>,1hfB!tg4CO1Q!#Ly$!tg?!sL&!t-+1AQ6_!sK3DO1Q6^!sK&Q7xfufsfFfE!#NG,1`fF!xD+F!#<{6!s{3G!sU+GO!}G&pO3Q2X!~B&vQ!$Ou%6c!#4+7!sa$J!t8%O2S7{!~N0{fL!~N2S7|Q!~Q+z!u&&L!~Q%S7}!#4>GdXQ1Jfw!tj/fBf^O!&c8&7{Q7|fE!#9D/!t@&{Q!t2/!s>,|!tX&MO1f4!#85-3O1Q7tO3!#8&-!$%R$f3Q!#7z$!sl5NO1f5!sl/4!sl07WQ1^f4!se&O2f0!sf&~!sf&OO1f6!sf/5!tT66!tT%6!tT'2X!sl%p+01@!so&QO1f8O2S7~!sr,7!sr&S80!su/7!su%7!su&g04f9!tb$p+01A!s{%7~Q80f1fhfTQ7~Q!%r3'80O2O1S8!%?d,7~Q5:O2S82!#Pt8~!%Ij,83!#PlN82Q83!#Plc~Q7~!#P#&~O!%N4/!%M<C!$:#%QO!$:#2Q!u4$!$:#1SO!$:#F!#P217i!s/'0Q!$Kp$!#P2Ajf1Q7k!$9Qr6!$9QH!$63'!#O|g3iQ!$9#v!%<1'!$%5W7>O3Q!%QS&!$6k1!#OtW!$6S4Af4Q1^f1!'RI$!|7%f1f4!$6L/!s@+Q1if3!'R3$!|W'!$%M;!#P'<!$5]+:O!#`N&SO1!{[1f:!{-&f8f<fH!#Ov+y!#Ov$1!s6$y!#Ov+~Q8!#9o3eO3O9f0O4i2z2H!#JN$zi2{2Bt!s2${!#KZ11!#|H17i2|2Hc!sR$|i2}2Ho!s2$}!s+$w!s+$xO4Q7x!$q<+ei2~2_!&ri$~i302!$'$$30!#P'C312L!s2$31!sRE23!$'s%32!sSE32!$'r$33!#OU>2127!sX$;i343HWr!sY$4!sY=i352r!s_$3!$Of$\i362H!s^%!$#j$!tQ%1Q2\!%C/-372T!zn$37Q1@f]f[O2ei381D!s;$8i392WG!sm$9i3:2WA!s2$:!tY'1!#Qc:3;2DJ!sR$;!sRE<2WR!sR$<!sRE=4Hres!sT$=!vbB<i3>2H!}#$3>i3?2WM!s2$?i3@2M!}K$3@i3A2S!y;$3Ai3B2G!tX%B!x:EC2A!sR%C!sRED2G!y:%D!sREE2CX!sR$E!sREF2WF!sR$F!sREG1!v%%Gi3H2m'!s2$!|+%Ai3I2s!}@$3Ii3J<CEIL_RANGE__!xw$Jo").
Qed.

Lemma rmrep_set_tick : forall st m t, rmrep st m -> rmrep (set_tick t st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m t (WF & CX & GL & AR & GR & SH).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity | intros; reflexivity | exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [intros; reflexivity | intros; reflexivity | exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [intros; reflexivity | exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity | exact (SH rid r Hr Hk)].
Qed.

Lemma rwr_at_bytes_exist : forall m a n,
  wr_at psegs m a n -> 0 <= n -> (a + n <= 0x10000 \/ 0x60000 <= a) ->
  exists bs, length bs = Z.to_nat n /\ bytes_at psegs m a bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m a n (A0 & An & W) Hn Himg.
  assert (G : forall i, 0 <= i < n -> exists b, mrd psegs m (wa (a + i)) = Some b).
  { intros i Hi. specialize (W i Hi). rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa (a + i))) as [b|]; [exists b; reflexivity| exfalso; apply W; reflexivity]. }

  assert (REC : forall k, (k <= Z.to_nat n)%nat -> exists bs, length bs = k /\ bytes_at psegs m (a + (n - Z.of_nat k)) bs).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - destruct (IH ltac:(lia)) as (bs & L & B). destruct (G (n - Z.of_nat (S k)) ltac:(lia)) as (b & Hb).
      exists (b :: bs). split; [cbn; lia|].
      change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
      + split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. destruct i; [|lia]. cbn. rewrite Z.add_0_r. exact Hb.
      + cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. replace (a + (n - Z.of_nat (S k)) + 1) with (a + (n - Z.of_nat k)) by lia. exact B. }
  destruct (REC (Z.to_nat n) ltac:(lia)) as (bs & L & B). exists bs. split; [exact L|].
  replace (a + (n - Z.of_nat (Z.to_nat n))) with a in B by lia. exact B.
Qed.

End WithCeiling0.
