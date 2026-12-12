(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocRep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 10 of its 704 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Export MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocP Require Export F_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%IXC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive03!tK,4Init5Logic2or!tG>3add!t&G!tOH1C!tO78eq_ind_r!tm29Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00K!t,A2!xa`5ImgOS:ReproOSegs6roseg0!s{w1!s{w!uux3!w:B1!zP9eq00!x{<6option00C!x}J>Riscv!sE+<find_s!y+%K!t4C2K!tp;1!|B<4of_NC!zkW8seg_base!|786!|7%!|5=bool00C!sF<andb!~H=leb!u']size!vkD!vQ=9leb_spec!xf=7reflec!~#@!uw$1I4!t4&9micromega:ZM!s1';!tI%!{H$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@!w47!sD,!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eK!|%@uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!z5E3Op2!spG1K!v=A!uuG6!sJF3!wl<8B!sJ&!sH6!zy-CZ!sT$Checker_sound!sXA=!sX0C!zQ<4find!#B$?!#@283not!upF7!#:n75False!#4fC2C:!#<p^WorldJSrc_zlib_!sZ-_repro1M?loade!#;B's!#>0p9rosegs_eq!s~`3Lib5Image5pseg!tsa4Spec!#H\%;ranges_free!w0`7!sv%P:R!s/%Rep<WithCeiling0<ref_reserved!yd9iff!#=<;3orb!y]83and!#=t-7Classes9MorphismsDiff_impl_subrelation!{s+4Bool!s'$=andb_true_!tX0!sx5NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!ttHF!t//!u$8!sY4@!sY1f!sS@Fr!v_,!u5$_proxy!sY?I!sY,!sc0!s\7?R!xT'!s6%=iff_!wz+!xi6<or!xh?!vi2?or!vh1!#CF:6leb_le!#5yE5I!~/k6mstate00I45stdpp9bitvector;definitions2bv!#6y-!#8A3N02!#TC=N00!#33~0;rregions_wf!#Vrf9!t5+5wr_in!wx=of_nat!#45;6length!us~g09rmrep_ctx!#9%c4Step8rw_cells!u+~g04RCTX!t0~g0?rctx_head!uE&!v<c3Arr6u64arr!y{q7actives!s|q6usage!umi5u8!ult:unmap_seq!uor8bounces!s}r>ctx_tail!ye&!#Y/Ywrite_to_mem!wbeMem2wa!#Bh~0<rwr_in_image!#XG<p!#em-!#Sp6!#BS,5Lists7ListDef3seq!#<S'!sA%4List:!#6;$_!sE$!sa:map!xTq2pw!#GSk6!~6%!uR?!u6uwz!u6l5usage!tnrb8!tnl9!#3H'!syl7!#3B%!#c773and01!#<Th>!#<T&_frame!#Ss5;Zify!#E$%7rew!#EB$!sM@5mkrelC!u277iff_sy!#ES34Znat5Nat2Z7inj!t3$!sI=9is_nonneg!~g<>pow_po!sND2lt!#N_74True!#pZ=:pow!t&&!#3v;:comparison!sp>7!sL%e!#[:D7!w>B;!we&_rev!sQB8or!#J#$!wl88!sk%fl!slB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!ylEapp!t`Ceq!yR$!|'c5Cells:!|%%size!#@Ng<!#C=$!|z&!#:b;mul!x{E5!t`h;u8!t_,!#4lj4aptr!#P%k4meta!#Nx~ng05rmre!#;Iq9meta_slo!#3g82ex00!vCmarea00C3!#SD$4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_decC!#T2%7n!#SG$1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!u2$;gmap_!uP%!#<]ls_area!#b~l6NSLOTS!|`nadd!stl8AREA_HDR!#A9lMETA_SIZEI!#6xh4cell00!#7ni7cell_at!~?q:!~?$cellsK!ulo2!{>mm_freed!swoavail!w^j8!w^$up!{Anupd_meta!}1mconc!#<ZdMem3le4!#:d~0=!#_i$globa!#^v~ng0;!t9%!#64$!#UM~<!uJ&roup!t8~!t8,shadow!t8~g0:rarea_conc!#j_l!#hI$!$2P=3fst!#8?ls_!#ib%!#;zlr!$5D6!u6-sn!#3-l;round_up_pg!s{l5r_le!#kl=modulo!xal5rkind!#;ka!wH2kindK!tor3!#6<c7!|H&=!s}$_c!s4%!#57~0;!}Z%lr_lo!#>up5!szv9conc_aadd!#Ix/7is_Some!$@F9x01!#SUA9and!#U~&!sO49SatDivModCZ_mod!#X]%!s,&!$4XC!$;>%5!sOK7!$5RH5!#=Bg!#dG&!#=I~!#=I,ctx_ext!#S:mctx!~xn3ctx!#u|~0?!u~,!#W2$!t;~0C!#A^/!#XKroptr!#79lm_prev!#J~o1!tlonex!#?<l5m!#t=c!#5q4meta_word!$%5~09!#8~$rep!#Yz0decide!s:0:!s:%_rel!#[`16Specif7sum!$N}7!#jb%f_equal!w=l7a_checkC!$0J?;bv_unsign!#P_a1P3Rnd9rr_secre!yUm6a!zMq8a_nslot!#Fbl<get_!zO$rec!~3p5!#@3qzeros!#=1J4!#h}=3Pol!$K4-!$H553!#=pH!$V0<7div_mod!#jq<div!sC<=mod_pos_bou!$J/-!#r+=!$[P8!#s:$!#w@d9LiaTuning9zify_don!#r|6!$U6:3!{gnptr_eq!$[o<!#f~&!uic!#z'1writ!#q%d!|-%5c!#qvc!|,4=!v7'!$Cz1!x{-6eq!#{/6!zQ,!vu?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!tg'!$Ps<pro!$#&b!v34@!#53-_upd!to<!yL&!#K]8or!$Bc-!u/8!#;^88eq_trans!~HAneg!~H%!sM+5!|R$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!$$;-3N!$$\A3N!$$Z-!v,<1!#KI~0=!#@H'!u?$!tS75proj2!x=<!zl+!#J@~?!tu,!$-%F9not!#Qp%!$9L~!$9L&othe!#{9mghdr!#N}m8s!#do~!#do&>r!t3$!y`+!#Z=~;!t:&conc!#f&~0:!uK,!#6+p;lr_lo!w^%!u8~g0@!w]-!|H&!~A69False_in!#M=~g0?r!#j~$!y;'!#ivl!s~%!|Cn:get!#l|~!#l|&A!v1/!#W2d3Lib5Frame3ivl!sqj5munch!sskwmon!#d/q6W_high!xkms!$f4+!twp?!tw%_disjoint!vrj=!sv'_from!s{jB!#H^'transpor!t}e3Arr@!$:e%!s|q?!$:%$!s{,!}k~06RMLOCK!#;&~0;RNEED_LOCKS!#V&o!#iI~g0:RPAGE_SIZE!t6~g08RGOT_SSP!uD~g0:RSSP_GUARD!zd`!#^3$8rr_guar!#zgl6g!$-m$!#La:4la!#{}m<g_!$Uc$_id!$e~d3Mem5wr_a!#>El7cellval!#>Fm9cell_rea!#{_l!tt+1!vbh8bytes_a!#HA~g0;!#@6,!#9Wi?!xk$!#8Vm!#:V%!v-'!t$,".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Export Rnd.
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$o?p%1p%2p%3p%4p'2g0000p,4CE__O1g001N!s4/2fS10Q10g003DS11g003`S12g004>S13O1f0O!s4$cS14Q!sG$5=S15f2f1O2S16Q!sS$5ZS17Q!s%Q3O1!s$9S18!s3/9O2Q11Q12Q!t1T7g006?S1:!t<+S1;!tC;<!s3/=f2O2!up$6dg007BS1>g007bS1?!vX$8aS1@Q1?g009AS1AQ!s4':VS1B!s4+;kS1C!s4+=@S1Dg00>US1EQ1?O1O3!s$%S1FQ1>Q!t'&?5S1Gg00?OS1H!s;'@1S1If0f4f3O3g00A5S1J!sk&i201lpB0120g00AWS1KQ10Q!vZ%G!s1%g00B1S1Lg00BOS1MQ1A!ub%NO3S1OdQ1Og00CMS1P!sW%!s+$GQ!tP,CiS1Q!s6-DIS1Rg00DgS1Sf0f5O2Q1SQ15f5f4O2S1TQ15f0Q!tB$EDS1U!tB+VO!v~'FBS1WQ1?Q1AO2S1XQ!t1,Q1R!sv$LQ1MQ1B!s`%Y!t5+TQ15Q1Y!sF$U!sF+ZO2S1[O2O2Q!s~&BO2S1\!s~<C!s^%]!s~2]!s~'!sF&^O2S1_!s~/CO2S1`!s~<D!s^%a!s~2a!s~'!sF&bO2S1c!s~/DO2S1dQ!xK&n010!s#$20000!s4>!sP11Q!y3-11z!y3$1Q!y-&2Q1<O1S1e!y6,eQ1VO3S1fdQ1fQ!xr&e!xr1!ub69f6!xd+6f5O2S1g!u^$9f0!xR%Q!xB8Y!s^+gQ!wu'!wj7]!sN/!wE&!w:7a!sN/!vm&!vbn!v]4!#40I:!s%$!#5D+S1hO1S1iO1!s$;S1j!w[,jQ1YO3S1kdQ1k!w['j!w[F7!w[+7f6O2S1l!w[%Q1eO2S1m!w_;f0!sa+l!}s&Z!x5'!we9!sU-!we@!sN-!we~!weO:Q1h!wN?nO1S1o!wS,oQ1ZO3S1pdQ1p!wS'o!wSF8!wS+8f7O2S1qQ!wH=Q1j!sW+q!w{$j!|X,!wI9!sU-!wI@!sN-!wI~!wIR!{q>O1S1r!wF,rQ1]O3S1sdQ1s!wF'r!wFF9!wF+!wR$S1t!wFB!sW't!wF%Q1oO2S1u!wJ;f0!sX0f0Q1^!wx'!wP9!sU-!wP~!wP'8O1S1v!vg,vQ1^O3S1wdQ1w!vg'v!vgF:!vg+:f9O2S1x!vgB!sW'xQ!v\=Q1r!sN/5Q1r!{W,!v]9!sU-!{/~!{/-n!zK%y!vb,yQ1aO3S1zdQ1z!vb'y!vbF;O2S1{!ve&;f:O2S1|!veB;!uf&|!veB!sN-5!|%$vO2S1}!vi;f0!sX0f0Q1b!w?'!#<&~!#<&L;!~{?O1S1~!wX,~Q1bO3S20dQ20!wX'~!wXF<O2S21!wX&<!wg$22!wXB<!vV%22!wXB!sN-!wM<Q1y!sN/5Q1y!{g,!wNG1!wNOg00FdS23!zJ&g00GGS24Q11!s8&Q1{O2Q2!vJ$!s>+=!w-&!ve7f!vZ'?f>O2S25!vZ$S26!v]=?!ue&5!v]B!sN-!v]@!sN-5!}=$~O2S27!vatf1!v-&!u_$8Q23Q!ue+9!vL&!s7&Q26O2S2:!v:&@!tr%!sP$;!vy-5fAf@!s@+<!w'<g00GjS2=f1O2S2>!vw;CO2S2?!tB&CfBO2S2@!w'BC!v[&@!w'B!sN,!vx^S2A!v{B5fBfA!v0+Bp-0!}z$0Q1@g00HJS2Cg00I6S2Dg00IbS2E!#Wh$JKS2F!s1%K4S2GQ!s%$g00KSS2HO1O1S2IO1O2Q!sX$Q!sS$!sK$H!s<%!s6%HO2O3S2JO3g00L2S2KO2S2LQ1@Q2CQ2D!sd1IO2Q2JO3Q2KO2Q1EQ2CO1O3S2MO3Q1>!s5$g00L^!tg%M<Q10f2O2f1g00MZQ10O1O4S2Ng00N8S2O!s8$g00NVS2Pg00O:S2Q!s;'OeS2Rg00PDS2SQ2Sg00PdS2Tg00QDS2UQ!sQ&Q2RQ!sG$Q!sB%hS2V!tO%RSS2W!s1%S6S2X!vw$!#Kf%2S2YQ!s9&3O2S2ZO3S2[g00SYS2\Q!s_'T@S2]!sL$9O2S2^Q!s4&eO2O3O4g00TcS2_O7S2`Q1JQ2SO1Q2P!tk7Q!u&9Q!t}$Q2^Q2\Q2YO4Q!su%a!suBg00UC!t6V[!t6$^!t6&!sSB!uc%=O2!tk0O7S2b!uda!t#%2!wS&!t+$Z!ta'!t#&g00Ug!sj7f4O6S2cO8S2dO8S2eO8O8g00VK!sT,TO2S2fg00Vmf0f2Q1KQ1QQ2!#8&&Qg00W_f!z]$Q2=O3dg00XK!xb%Xjf1O3O4S2gi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__p!sB%7!~I-!~f$1f0O2S2h!~i&i!#6z%2O2S2jQ1!#6?&3!u#$!#a^'=f3O!sI$k!#am&3O1f3O2f6pB1000!s+%S2l!s5/pB1125!s+$6!s+$7f!#>w0X!#4W,DfCf1f5fAfBO7i287__arith!ug$8!#?V<2=!w4$S2mQ1XQ!#5`<ei292l0!v4$9f!~Y%YHS2nQ2BO1S2oQ23!#8<'p!#9A&!s6$Q2?O2S2q!#8^%DO2S2r!#9f,jfEO2S2s!#=dDGfFO2S2tQ1uO2S2u!#97<G!#8g%t!#97A!sN,!#97]!vD,S2v!#9%%j!ty%wQ23Q!u#+x!#<~&!s7%Q2!s<$y!uT&H!t\%!s:$z!#<~/IfH!s@+{!vE:2>!v&;KO2S2|!t3&KfJO2S2}!v6BK!v6&}!v6QS2~!v9<30!#<<'JfI!uF'31!#<<-Q2CQ2L!#:R,32!#:P&Q2NQ!#:%%!#4yX!#6O$W!#5,,jO2S33!s4'o!#8y$!#7}$34!#7}DYaS35!t@9`O6S36!si,eO8S37O8Q2fQ2g!#4T$!#4H$!#4?$!#47$!#4/$!#4#52h!vK&8!v_$6!#4+$39g00ZES3:!#3E%3;Q!#3H&S3<!#3KI\!wi/=fLfKf1f9fIfJO7!#3C?2mQ1\Q!x_?>ei2:2l!#6I$:f!vD$nQ31O1S3?Q23!z['3@!{Q'!s6$Q2|O2S3A!z}&LO2S3B!{v-rfMO2S3C!#36DOfNO2S3D!{S$S3E!{V=O!{V%3D!{VQ!ud/F!{E&r!tC%GQ23Q!tI+H!u3&!s7&Q3EO2S3I!tv&P!tN%!sP$J!~X0QfP!s@+K!~X>!uL9SO2S3L!t3&SfRO2!uUCS3M!uX=N!}w+RfQ!te+O!zi,!}d~Q1rO2S3P!s4'v!}d0Q!|y+!|tb!uH$RQ!|LL`!v>/SfTfSf1fAfQfR!|LF`Q!w4?Tei2;2l!#?}$;!|L+OO1S3U!|L$!xO&V!yE'!s6$Q3!|?$W!xq&TO2S3X!yj-yfUO2S3Y!|LEWfVO2S3Z!yJ$S3[!yM>!u-/\!y<&y!se%]!{n$!sk'^!{n'!s7%Q3[O2S3_!t@&XfW!za&S3`!{n0YfX!s@+a!{n>!tnFb!{++ZfY!s{+c!{+~!{+/yO2S3d!s4'~!{+0e!{+j!uH%f!{+Md!v>/gf\f[f1fIfYfZ!{+F!w9Fhei2<2l!#[5$<!{1+cO1S3iQ1K!t%,!sZ&2S3j!#F2>g00ZbS3kO2S3l!tQHmei2=2n!tQ%=f0O1i2>1bi2?1ri2@1nn11212>12?0002111201112@!uv$>!s+$?!}A2]O1S3nQ3^Q3_Q!zo+!z^<1RQ3kf!uS$o!u&Hpf1Q!zW/!#AM%!z\N!#@-:!zs?3d!#R@03qO!#@X,!t6:!sHD!#Q?-cO8S3rO8S3s!{M\1y!vh%tQ!#A5&Q3;Q2kf5!#A7&u!s/'v!{lJJ!zB13S3w!{q$5fIfYO6!{o%S3x!xM?!#Mc$3y!xNHze!yg-3iQ!t%B!{U%{!t%H|ei2A2n!vd%Af0O1!{FL!|'$n10!sT'1!sT;!t{:3l!#:xB}ei2B2n!#:x$B!tk21!tk@!#Dt+GO1S3~Q3HQ3IQ!#Al'!#A[;3o!tdB40f1Q!#@[-!||~!||/P!||141!||-!|-_r!|-$42!|--!{oK!z71X!#=3%TfS!#DnD!vo/3fTfSf5fAfQ!|L+44!wf;y!wfC5e!xp-3UQ!sq={!sqC6e!{P/!z9JB!{~f!#MF?47ei2C2n!#MF$C!tkP9!{~'2wO1S48Q2xQ2yQ!#VF'!#V5;3o!tdC9f1Q!#TT/!{~~!{~-3!{~2:!{~jj!{~%;!{~dB!{~&LfKO2S4<!#YHAL!#Pp$4<!#Pp[4!#TL$5f9fI!|_,>!|_>!xGA?e!yQ-3?Q!sq={!sqC@e!#7rUC!|_f!#c9AD2n!#c9$D!thP0!|\+8O1Q29Q2:Q!#uy'!#uh;3o!t^Af1Q2BQ2pQ2qQ!#d/'2sQ2vf1Q2w!}i630!}222M!},N4:Q!#BsB!#or,dO8S4A!|fOS4!#u`,4;Q39!|o$!#iT%2O2!#Bj&!#Bg%4C!|v;S4Df0Q3!{F,J!{F'Q3>!#8E/?Q4BQ!sT$4!sT747e!#6;[!#637!#5T%Q3@Q3AQ!#\u'3CQ3Ff1Q3G!#?g53N!#?01!w|Q1!wZ+!wUSE!wU-2Q!w5?Ff0Q!#WU%5fAfR!w5,T!#Ej/UQ4EQ!sT$!#=d,!sT-}!~VW!x9&!#CB6!#Bc%Q3VQ3WQ!#W^'3YQ3\f1Q3]!#N'53b!#M=1!w5P3q!w5\G!#V1,t!w5@Hf0Q!#S^%5fIfZ!v_,h!v_%!#Rr$3iQ4GQ!sT%w!sT7m!#@F8!#QfF!#Q^7!#Pp%Q3jQ!#KS2!#>-u3e!#PWE!#>i9a!#><-rO8S4I!#>AX3f!#>7+2j!#>C,!#P=&4J!#>L=!w]&1fM!#Ox+Q3|!vY%!#M}z!#Fx2!wawQ!v~-!vy\R!vm,!vd@!#3R%1fE!#J8+Q!#Hc~!vd$!#@}1!vdw4!vdg8!vdK!#qc&=!#D=+Q!#Bh~!#Bh=y!#BhA!t4$!#B4%o!w@`!w#e2i!w#J!#Iq;2r!#Iq%DfCO2S4K!$:+AD!#Iq%K!#JAA!sN,!$#sg!$+B+!y5+!#IV<!x,E!#B2PD!yiMbf0O6i2E1H!s8$EQ1af0!u%&EQ1^!s3/]!s3/Z!s3/Y!s3/V!s3/N!s3/!uw-IQ1Ff3f2O3!ua-g00[Bg00]2O6!sT1g00^J!sV4i2F2H!$bi$Fi2G2Hn!s2$G!s+$@!s+$1i2H<CEIL_RANGE__!tZ$Ho").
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$EOp%1p%2p%3p%4p'2g0000p,4CE__O1g001N!s4/2fS10Q10g00?5S11g00CiS12g00_Wg00`lf1f0O3g00GjS13!s0$bVS14Q11Q!sN$DIS15g00boS16g00DgS17g005=S18f2f1O2S19g003`S1:g005ZS1;Q!s%Og004>S1<O1!s$9S1=!s3/>O2Q17Q18Q1>Q1:!t3M6?S1?Q!t6'S1@!t=;AO1S1BO2S1Cf2O2O2S1DQ15Q16!tG$9!tDMQ1?!s%$;!tE-EO1S1F!tJ9!sH%G!uX,G!t:L?Q1E!s{?HO1S1IO2S1J!uK%!uHX?Q!u1?O1S1K!u3,K!s}$=O1S1LO2S1M!tG=H!sc%N!sc,N!w+R@!te?O1S1OO2S1P!tQ'3O!xH&Q!s4%3g00cLS1R!{`%Q1D!s<$!s4'Q!s4$O2S1SO2g00cgS1T!sC'!uE+8f3f!s{$UQ!ze+Cf!t9$S1V!sO-UQ!xS+J!sF'W!sF1!vf'M!sF%!sC1!vF'P!sC'!sj&XO2S1Y!uH&Q!uC,V!s7$S1Z!s7'Y!s7&[O2f0O3i205lemmapB0120g00dXS1\!u|$Q!sI$2Q1SQ14Q1[!s}-W!vB0X!vB+]!vB$e9S1^p-0!s%%i211BpB1121Q14g00f4S1_!sB%!s7&[S1`O4S1aQ1Rg00g9S1b!sf+!sa%pB1000Q!s_'!s>%!s8$4Q!st-Q14O4S1cO4S1d!st&hS1e!s_2!tZ%Q1aO4S1fg00TcS1gg00hZS1h!sP74g00iM!t3%O2S1iQ1cQ1aQ!sT'!sK%Q1i!s+$`Q1TO8O8S1jO7S1k!vH'!yD'4f!vM$l!yD/4!x?'3S1mg00j:S1n!vB+jm!s1+kcO3S1oQ1mO4!zH4l!yw/!sy$S1p!sF1!yw,!sF&q!sF1!yz,!ta+2S1rO2S1s!yx5p!u%&t!s7's!s7&u!yU$;!yo%Q1\!yL$X!yj'RQ1ZQ1]O2!vN$u!sw-q!yr0r!yr+vO2Q!ym-!x4/!sd$!w'45f!wp$w!w'/5!w'-xQ!v~'Q1oQ1xO4!tT-!sk%w!vl/!sb/y!w?4w!vw/!sQ$S1z!sF1!vw,!sF&{!vz&|!s~+}!v:&y!tY-z!sB&~!s7'|!s7%20O2S21!v5<c!sj$e!ss$!u_/yO4Q1}Q21f0O;!wg0qQ1r!wg-m!s+$tQ1v!up%4Q20!tf-{!wo03!tc&2O2S23!wrS6f5O2S24!wr$S25!wu&6O2S26!v<'27!u?027!wx524!wx/6!wx,28!sQ7!wx,!sQ/9!xK324!x'/!sQ$S2:!x'$!sY&;O2S2<!vV%!t9%29!t?,!sR%3Q!v;%=O2S2!u]$?!x$B28!ug18O4Q2<Q2>!s^C9!s^19O4Q2;Q2=!x`%!xb0!zB%!xb+x!z=-~Q2!#;t%!xj$7g004cS2@!uL'5!xo/26Q!}`&2AO2Q!#7g3i221A!s1$2S2BQ1d!z\'fQ1gQ1j!y$37!xk%C!y$&D!y$&7O2S2E!w>&Q!tZ,!#=L/2E!tZ+Ff0!xg4C!y:$S2G!y=&!sz$H!x:+I!sW7!y@,7!y@+!sN7!y=,!sN-2!#?Y$2JO2S2KQ2K!we1KO4O=!#<o'lSS2LQ25Q26!w^,2AQ2?!wN&I!um-G!um0H!um+MO!}7C!sj+!w5%8!u|%N!#6'%!~7-!w=$8!s;&O2S2O!u41O!}<6N!w$&P!w$&8O2S2!#BO&S2R!sW7KO2S2S!w'&!sW$T!sW+U!sW7!w1,8!w11S2VO2S2W!vY&!vK+P!vK0!#C`'2XQ!sR%eQ2RQ2Xf0Q2WQ2W!u]1WO4O6!|H+2LQ2GQ2H!wh-F!s+$MQ2J!|@+U!tK-S!tK0T!tK+Y!wpS9!v;%Z!wp:9!wp-[!u91[!wp%!sv/2Z!#6-%!sm1J!sm0\!wD4Z!wu&]!wu&9O2S2^!wu+_!sW7NO2S2`!wx&!sW$a!sW+b!w~&cO2S2d!vo&\!x+1]!v_0^!tl+eQ!s]%fO!#;OB2\!v-1\O4Q2dQ2f!sC$_Q2ef0Q2cQ2c!sN1c!xi%!xk0SQ2T!xk-O!s+$X!s+$YQ2V!#65,b!u:-`!u:0a!u:+g!xsS:!v`%h!xs,S2i!xv0:!s>+jO2S2k!uI1k!xy6h!xy::!xy-l!s\7K!s\5M!s\0m!x~4h!x~&n!x~&:O2S2o!u%+p!x~&qO2S2r!w&&!tJ%m!y+1n!vp0o!tA+s!sh&tO2S2uO2S2v!y4Cl!vA1lO4Q2rQ2u!s^Cm!s^1mO4Q2qQ2t!sC$pQ2sf0Q22Q22!sN12O4S2w!yo%!yq0`Q2a!yq-[!{s-e!s+$g!#9G%!yy+ig003DS2xQ!y$&S2yO2Q1bQ!#<X7!yb2;!wD%z!yb/{!yb0;!s>+|O2Q2@Q2xQ!sV&S2}Q2|O2g00m3S2~Q2{Q2}f0Q2|Q2|!uh1|O4O6!yW4z!z5:!tC'O2!sY7!z28!sYAN!sY5P!sY/!vs'S30Q30!u1030!#=9/mdS31!w2'!wo+@Q2yQ2jO2Q2v!w_&|Q2x!v_&S32!wYA2xQ18f<!sR%3!v{%34!wN0<!wN'35!wN%34!t/&<O2S36O2S37!zm<2@Q2~Q34!uP14O4Q35Q36f0O;!vU333!wc,S38!wf0!t[,9!w6533!wi:<!wi<33!wi:<!wi3S3:O2S3;Q3;!uB1;!wl,Q31!w?&!wf/}Q!wL$3!s9$4Q38Q2x!u['S3!t7$!#7+B!wm%=!w8%=!|B%!wJ%=!tj%>!tb1>!#6h43=!vt/?!vt0=!s>+@O2S3A!sb7!vw8=!vw==!vw:=!vw5B!vJ,x!tv'S3CQ!t\%DQ!sG%eQ3AQ3D!ye$?Q3Cf0Q3@Q3@!up1@!~M$3BQ3B!s?1B!#B%/31!wH'!wp'37!tR&3<Q!ys$3:!#5A&3!wG%!vF$S3E!wwM>!sX%F!ww/>!uj%G!tl1G!ww+2xQ3F!uy&H!wl0!#6#'3IO2S3J!w94F!wl,S3K!wo0!sb,L!wr6F!wr:>!wr1S3MO2S3N!sh+3H!v7&>O2S3OO2S3PQ!sF%eQ3JQ3P!~vCH!u}1HO4Q3IQ3O!~v$3NQ3N!sG1N!x43!w\%!x3+>!th'CQ!wo$3B!x3+K!vy'KO2S3Q!x4M?!uU%R!x4/?!x4%S!tl1S!x40R!}#%!v@%!sW&T!wB4R!w{/U!w{0?!s>+VO2S3W!sb7!w~8?!w~3XO2S3Y!vB&T!tr1!v,$ZQ!t2%[Q!sR%\O!#FVB3T!ur1TO4Q3YQ3\!sC$WQ3[!xO$UQ3Zf0Q3VQ3V!sW1V!}`%XQ3X!s?1X!#Fx131!w}'!xU+G!s+$P!x['QQ!{=$3M!#@,+3V!w?$!vc$S3]!x\M@!sX%^!x\/@!x'%_!tv1_!x\0^!x\/!sW&`!sF1!w0$a!xQ0@!xQ+bO2S3c!xQ4^!xQ,S3d!xT0!sb,e!xW+fO2S3g!vD&!tM'3a!v&&@O2S3hO2S3iQ!sQ%j!xVE`!ul1`O4Q3gQ3j!sC$cQ3i!~BCa!sg1aO4Q3bQ3h!~B%fQ3f!sG1f!xn5!x6%!xm+S!{-03ZQ!xO$3X!xm-d!w;'NO2S3k!xnMA!vD%l!xn/A!x=%!#HB03m!xn0l!xn/!sW&n!sF1K!sF&M!sF'o!x]4l!x]/p!x]0A!s>+qO2S3r!x`&sO2S3t!v7&!t?$!s}+!tE&!ux$uQ!s]%v!s]&wO2S3x!xlEn!uj1nO4Q3tQ3x!s^Co!s^1oO4Q3sQ3w!sC$rQ3v!y1$pQ3uf0Q3qQ3q!sW1q!~|$!#L0$!#Kw331!xI'!y%+_!{X,3i!y/'kQ!|%+!y1-q!wK$!vo$S3y!y0MB!sX%z!y0/B!x7%{!u31{!y00z!y0/!sW&|!sF1!y0,!sF&}!sF1!x1$~!x}0B!x}'40O2S41!xF%4!s'$!#Bn%!t4%!sr+3~!uo&BO2S44O2S45!s\&6O2S47!x|E!#Mr03|O4Q43Q47!s^C}!s^1}O4Q42Q46Q1eQ41Q45!#3JB~!sg1~O4Q40Q44f0O;!y<>!xT%!y;+mQ!|353uQ!xs$!y;,!t6$!$-G%>Ug00HJS48O1g007BQ!s0&L^!sG%M<Q10f2O2f1g00MZQ10O1O4g00N8!s2$g00NVg00O:S49!s8'OeS4:g00PDS4;Q4;g00PdS4<g00nDS4=Q!sQ&Q4:Q!sG$Q!sB$UCS4>!sB:QDS4?!sB;hS4@!t~%RSS4A!s1%S6S4B!u`$<O2S4CQ!s4&!$+m%2O3S4Dg00SYS4Eg00T@S4F!sH$>O2S4GO4Q1gO7S4HQ!tH9Q!tC$Q!t>$Q4GQ!sd&BO2O3Q4EQ4C!si&O7Q!uj9Q!ue9!t>BD!t'$!t;%GO2S4I!ty+J!tyHI!sd'I!ty~!ty4KO2S4K!ty+L!tyHK!sd'L!ty~!ty4NO2S4M!ty+N!tyHM!sd'O!ty6g00Ug!sj7f4O6O7!s$%g00A5Q4;O1!uPS!zaCI!vXb!ynCK!t-b!x{CM!t-4!so:!wqC!wh%!$4z1A!$4H,4OO2!t;2!s$&8g00VK!t',<O2g00Vmf0f2g00AWQ12Q!#z]$1!$=E$W_f0f!#pT&dg00XK!#4I$Xjf1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!#82'!#<V+18f0f1O2S4P!#=x-0!#>v$!sL'4P!#=d-!sC6!#=a+!sC6N!sC&P!sC%f!#@#,!tU-1f2O2S4Q!tU,Gf1!ss2Q!tU,K!sC7!tU'N!sC&!s@,!tR&4O!s@%!#;:%B100!#<h$6!s+$7!s+$8f0Q22fBfCf1O4i297__arith!w6$9i2:1H!s1$:!s+~B012:i2;1n!s1$;i2<1b!s1$<i2=<CEIL_RANGE__!sX$=o").
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x60000 <= b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x2d000 \/ 0x2e000 <= a) /\ (a + len <= 0x2e000 \/ 0x60000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$_Lp%1p%2p%3p%4p'2g0000p,4CE__O1g001N!s4/nhg010:S10g010]S11g005ZS12Q!s%1g004>S13O1O1O1S14O1S15O1S16O1S17O1S18O1S19g00?OQ10Q11Q14!sT%:O1pB1000g002fS1;g007BS1<Q1:O1g011;g011Yf4!s4$3Bf5f1f3g014VS1=g0156S1>Q1:f2O2O1O4g015VS1?f6f5O2g00cLS1@g017=S1Ag00^JS1Bf6g018LS1Cg019nS1Df7O1O4Q!sQ$;[S1EQ!sL%05=S1FQ1Cg003`S1G!us26?S1H!s4$!uy$S1I!v$%!s3%JO2S1Kg01<gS1L!t2+Q!t,&Q!t$$Q!s{1Q!sv&H!s%$!vw+M!s~,O1S1NO2S1Og01>=S1P!u4/?RS1Q!t,H2!t0,S1RO1S1S!t3/O1S1TO2S1Ug01@]S1V!u7-!t0CHQ!ss5WO2S1Xg01B6S1Y!ss'A!tzEM!sp3ZO2S1[g01CMS1\!sp%O2!s$%Q1?f8g01DjS1]f7g01EnS1^f6O1f5O3O2f0!tC&8!t@$Df9!w]19Q1KQ1Lf:!s=4OQ1P!s=-Q!s=&UQ1V!s=6XQ1Y!s='A!s:&[Q1\!s:%!t},!t/':!tF&;!tF1:!tF&;!t/1:!tF&!s=5!tF$;!tF-:!tF&;!tF,Q1?f<Q1]f;Q1^f:O1f9!v9'!tC$<!tZ&=!tZ1=!tZ&>!tC1=!tZ&!s=5!tZ$>!tZ-=!tZ&>!tZ/!t,'>!t,&?!sn1>!t,&!s=5!t,$?!t,->!t,&?!t,'Q1?f@Q1]f?Q1^f>O1f=!u_0@!tA&A!t&1A!tA&B!s=4!tA$B!tA-A!tA&B!tA,!sU'B!sl&C!sl1B!sl&C!sl-B!sl&!s:$!u,%DQ1]fCQ1^fBO1fA!u,'!si$D!t$&E!t$1E!t$&F!t$-E!t$&F!t$'!sS'F!sS&G!sS-F!sS&!s:&?fHQ1]fGQ1^fFO1fE!tS0H!sg&I!sg-I!sg&JO!#73$G6fKfGfIQ1=Q!#7O$HO2O1S1_fFfEO6!t]$@g004cS1`g003DS1aQ1FfIQ1_O2S1b!~s4!s%;!#5%'IO1S1c!#3;0!s$3S1dO2Q1a!t+L!t%%cO1S1e!t#AffI!xv%`!t-$bQ1f!t9T!s%+R!s|'g!tCAh!tC%!xO&ag00XjS1ifI!tI&bg01H`!tQ'!#8C%j!s6$7O1S1kO2S1l!si-@!u6'FfJ!x+,IO2O1O2S1mQ!v_+ffJ!uf/m!uf,h!s@%!tc'Q1ifJ!sA&mQ!t<%Q1?fMQ1]fLQ1^fKO1fJ!y{'!tP-L!tP,K!tP'n!tP/L!tP/n!tP/L!tP3M!sA&FfM!s|,L!s|%!tc+!sS'N!sS+N!sS,M!sS-Q1?fQQ1]fPQ1^fOO1fN!u6'!sg$P!sg+Q!sg,P!sg-g006dS1og01I=S1p!sI$pg01I\S1qg00KSS1rg00K4S1sQ!s%~!s%Vr!zS?!yz%t!sIEu!sIEvO2S1wO2S1x!v<$0?5S1yQ1pf0Q1vO3i201npB0120S1zQ1oQ1pQ1vQ1zg00AWS1{!s7%O2Q1xg01J8S1|!sG$rO2O6S1}!w>$9g01JWS1~!sT$9!wO%K3fUg01LDfUQ1=f0O1O2O2i211i!t@$1S20Q1wO4O2g01MTS21!se&!s>'6Q!tz$!t1%Q1LfT!xm%vO3S22eQ22!u$'xQ1zQ!t['Q!tV1N3g01ODfV!tT,1!tO'3!tO&Q!tJ,3!tJ8PfU!tJ-4eQ24!tJ'>!s+$qQ1rQ1uO2S25O2S26!s<$!w1'uO3!w+&27!s^'uQ27Q!w#&uO2Q26Q1|Q1u!vz'28!{]%!uE':!uE%PSS29g01QdfW!uH6:Q25!uH/:Q!s9'!uH/:Q1VfV!uH%uO3S2;eQ2;!th&26Q27Q!tM7Q!tH$S7fX!tH6<!tH5<!tH8YfW!tH-=eQ2=g01THS2>!#;U$Q1]fWQ1^fVO1fUO3S2?!#Id?!s2/!s/%e!|#B2@Q1DfX!#>E'EQ1BQ2?Q1FQ2@Q1JO2S2AQ1L!sI%S2B!sL7NO2S2CQ1P!sL'D!#>d'!sL-TO2S2EQ1V!sL'F!sL7WO2S2GQ1Y!sL'H!v%&!sI,ZO2S2IQ1\!sI'!tt$KO2S2LO2S2M!|V$TcS2NQ1BfWQ!u[+fVfUfNg01V8S2O!wS3XO1O2S2P!wV$!sC$;Q1=Q2PO1S2Q!w?$6O1S2RO3S2Sg01V_S2T!si$;!sr%O1Q1=!s`%O!xj%pg01WD!ss+f1!sI$!yH$!t1%pf1f0O3g01Wa!s1$2O3i221y!yd$2i231x!s1$3S2UQ2PQ2Q!|:$;Q2Q!yQ$Q2R!s7'RO2S2VO<f0O4S2WQ2SQ!u\3VfY!u\%X!u\3XO1S2YQ!uT%ZQ!uO?2UQ2XQ2Y!tF'Y!tW+!tL$2O4S2[Q2Z!tL19Q1PfZ!tL%\Q1v!tL0\O1S2]!w&$gO1S2^O3S2_!tTD\Q2]!tT']O2Q1vQ2^!s7'^O2S2`O<f4O4S2aQ2_!t_4Lf[!t_%b!t_3bO1S2cQ!tW%d!tWDbQ2c!tF'c!tW+!tL$6O4S2eQ2dg01XDS2f!tK,\!tK%!uh$h!#>/$!tK$g!s>%iQ!sS&!x#$]!s;%jO1S2k!sS-j!s>%l!sS+f[O2S2mO1S2n!sN-m!sN%oQ!tP,Pf_!s;%pO1S2q!sS-p!s>%r!tP-Yf`!s;%sO1S2t!sS-s!s>%ug01XiQ1jQ1kO2S2vg01YQS2w!sN$jO2S2x!s\'kO2Q!s?&lO2!#Zc$S2y!s/'z!sN'!s\${g01YmS2|g01ZI!t/%f1O3pB0000i242Ha!|2$4S2}Q2{Q2|!sf'!t'+pB1!sF$~f1Q1{g01Zmg01[S!t4'O2Q2xeO1S30Q2yQ1;g00>US31g00HJS32O1Q1<Q32O1g00M<S33Q1;f1O2g00N8S34!x{$g00NVS35g00O:S36!s;'OeS37g00PDS38Q38g00PdS39g00QDS3:Q!sQ&Q37Q!sG$Q!sB%hS3;!t[%T@S3<!z@$i!tB$SYS3=g00S6S3>!s>$3O2S3?O4g00TcS3@O7S3Ag00A5S3BQ38O1Q3AO8g00VK!t>,9O2S3Cg00Vmf0f2!v;$0CiS3Dg00GjS3EO2Q1yQ!s6$W_f0f2O2Q3EO3dg00XK!ta%f1O3O4S3Fi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#<&$8!sr$aQ1if0!#Fu%if1!x008f0fcfBO2i297__arith!sp$9i2:6__sat6!s6$:i2;!s6%5!s6$;!s<'<5cstr3!s5$<i2=!s5$2!s5$=i2>!s5$1!s5$>i2?!s5$0!s5$?i2@4cstr!s4$@i2A2L!s@%A!s+5S3GQ!#7$%!#5`$!#4,$eQ2dQ2hQ2iQ2kQ2lQ2nQ2oQ2qQ2rQ2tQ2uQ2vQ2zQ2}Q2~Q!zJ'Q1;Q31Q!zC2L^!s>$!zF$2O2f!zW$Z!xE$O4S3HQ!zR&Q35!yu7Q!z49Q!z/'RSS3I!t0$?Q!yx&!#O`%2O3S3JQ3=g01\4!sI$!zX%jO2Q18O3O4Q!z=%KQ!z8+KO8Q3CQ3F!y0%!x|%!xs%!xk%i2B4__x2!s4$B!ul&!#Li$0f1O2S3L!#MH%!s:$1f2O2S3M!~B38!s+$Bf0!#ME+bO2O1S3NfcfAO!xh%9!x}%!y1/!y$%!xw%!xn%!xe%!x]%!xW=Og01\WS3P!#P}'Q2@!tK$s!s%~1sQ1v!#Cc@!s$ES3QO1S3RO2S3SfVO2S3T!v}&V!v],U!#S8%3UQ2@O2S3VO!#S1&2A!s\%WQ3VO2g01]BS3XQ3TQ3VQ!s<$Q2T!x9-;f0!#@[$!s4%!z#$1]jQ1!#A2&!~g%!xr%3S3YQ3SQ2Ag01^HS3Z!sp'!s%/F!s|0!s19F!sS'{!t@%^nS3[!tN+_QS3\!yi%0O2O4O2i2C1m!sc$C!#Kt%3]Q2@!xF$!#=z$@O2Q3RQ1Jg01`5S3^!#>]&!s%%=!s%$!t[9p!sj&!#JW&!ub'_Q3QQ1J!sD'JO2O<OBfVfV!s9%!w0%`O<g01`ZS3a!w&$VQ1{p-0!wF$O3O6!#3|jp-0!uC&!#4#1Q!#3_Cg00nD!s?:Ug!s?7f4O6g00UCS3b!#4YSQ3JQ3=!#41&fO2!#4+%!s[B!sU%hO2!sc$?!s[&O7O7S3c!#4e+!t^WI!t/,!|?%d!t='J!#6:$e!tB0!uTHd!to,!#6FA!#6>$i2D4__p!|^%D!x<,1@f!}s'3L!#]~-0!#]~$S3f!~:,1!sD%3M!u>$!#6e6!s+$Df0!#_Q+cQ3NO2!#_B-cO2O2Q3NfcfFO4S3g!#7$$i2E!#=7$8!s6$Ei2F!s6%7!s6$!uV%E!#7<XO4!#731g01a@S3h!#RL&1O1O2fVO2!|G$eO:Q2>Q2BQ2Mg01bRS3i!#PI%!#R[&fVfUfJQ3GQ3O!#[e,p!t6-Ag01cdS3!#dD$4O1S3k!~D+S3lO2fW!#:]'W!#6^+V!#6^&mQ2A!w,%0120Q!#9H/AQ3jQ!sv$Q1vO1S3nO2S3oO2S3p!~x%q!wq$U!sj$S3rO2S3s!sg62^O2S3tO2S3u!s_%vQ3rO2Q3XQ3qQ3rQ!s7$!#7^=3YQ3pQ3uQ!#77^3]Q2A!v}$!#6O$AO2Q3oQ3t!s|93j!s|E!sJ$!s%$!sy$!#80&Q3\Q3j!#8'+!#7~-Q3k!vs$!sW%kO2Q3nQ2^Q!#7vM3_!#OS,OBS3w!#7[%3`O<Q3a!vp$r!#7L&r!#7L~!#7LOQ!#5<heg01dAQ!#5G'!vc%!#5R$^!#5D$xO3!#5FTe!#5FQ!#5>2!#4u'3u!#4u-A!#4u>Q!#4I&!#4%,!#45b3se!#UF+XO1O2f3O6!#3v%DQ2LQ!#3q'!#_$&fVfUfF!#3q?CQ!#3U-3mQ2C!#3?:CQ!#3+$y!~K%z!#3+&CO2S3{O2S3|!sT1!~y$}!sT%~Q3{!~y&zQ3{Q!s7$!~yByQ3}!~ydC!v,$!~y%C!~y,!|j4{Q3{!|j'{!|j~!|j~!|j=!s+%!#>{'N!|]$40Q!|`X40!|`l}!|`/C!|`~!|`9|!|`+!#h?$2f2!|`+FQ2Kg01ddS41!|e&!#hA&!|e$B!|e1u!|e1E!#=E'!|i/E!|i;EQ1=Q1uO1S42O2S43!|C$44!|q'EO2S45O2S46!s\02RO2S47!sT%8Q45!|q%44Q45Q!s7$!|qA43Q47!|qdE!u7$!|q%EO2Q42Q2R!#;@R!#ft'S49!}R245Q45!}R&45!}R~!}R~!}RLT!}R%:!#;A&!xP$;!}]W:!}]k47!}]/E!}]~!}]846e!#i2+!}]%1!}]+HQ2JQ!}X+!#rM&!}X$>!}X@G!}X8G!}X;GQ!}P%<!|z%=!}P'GO2S4>O2S4?!sT0!w~%@!sT%AQ4>!}P&=Q4>Q!s7$!}PB<Q4@!}PdG!u^$!}P%G!}P+!|o5>Q4>!|o'>!|o~!|o~!|oLW!|o%BQ!|dYB!|dl@!|d/G!|d~!|d9?eQ2Pf0!|X%!#z~&!#{S&!|O$=!|O&!{o0!$;G$tO1S4CO2S4D!{I%E!{w'IO2S4F!#`f'!sY&GQ15O1S4!|=$H!sY%IQ!sN$3XQ4EQ4FQ!s7$!{|BDQ4H!{|dI!ta$!{|%IO2Q4CQ4G!#:NRtQ4!|i'4G!#_H,!|b+FQ4F!|b'F!|b~!|b~!|bLZ!|b%J!s6&!v/$!|jVJ!|jlH!|j/I!|j~!|j8!|<23h!$,9&!#[s+4FO2eO:O4!s$'Q1@!$,v,C!$/s9K!$/h'!s>1O!$/Z'!$/10U!$/L'!s>1X!$/>'!tC-[!$/0'!#`P$O2O2eQ1?fXQ2?O2ei2G2L4!u\$Gi2H2L!#oh$Hi2I2L!#uO$Ii2J2L!#uL$Ji2K2A!#an$Ki2L2A!|N%L!#Y8$n20010!s#$12!s/&i2M1H!sK$Mi2N1D!s1$N!sV'1!sV6O2a!#v9$Oi2P2H6!sX$Pi2Q2H5!s2$Q!t<=!t7'R2H4!s2$R!sR+1!sR;S2H!$9-$S!sRET2H!#?2$T!sREU2H!vH%U!sREV2WI!s2$Vi2W2WF!s2$Wi2X3rid!s3$Xi2Y2bs!s2$Yi2Z1!$$d$Z!s+$Ci2[2st!s2$[i2\<CEIL_RANGE__!vj$\o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3vOp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000p,4CE__O1g001N!s4/nhg010:S10g010]S11g005ZS12Q!s%1g004>S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00?OS1;Q10Q11Q15!s\%<O1pB1000g01f5S1=g01gCS1>Q1>!s?+I=S1?g002fS1@g01hSS1Af5f4O2g01j6f6!s1&kNS1BQ1=!s%$Bg01khS1CQ1CQ1BQ1@Q1@g00cLS1Dg00?5S1EQ1;Q1CO1g01m8S1F!s`$Cg01mLS1GQ!t^$m`g011;S1Hg01n>S1I!so$1nWS1JO4S1Kg01o0Q1HQ1Ig01oQS1L!t=$Jg01ooO6S1MQ1CO4S1Ng020MS1O!t7$KQ!s?+Pf2g020fS1Qf:O1O6g00FBS1RQ1Cf1O2S1SO3Q1DQ!u2$3DS1Tg00XjS1Uf0O2S1Vg01YQS1Wf0g0227S1XO2O2S1YQ1EQ1=f8g023GS1Zf2g005=S1[g024US1\g01cdS1]g025gS1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g01H`S1bg003`S1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g027:S1gO1g028HS1hg029WS1if:f0O2f6O2Q1RQ1gg02;0S1jg01N3S1kQ1?Q1@f6g02<>S1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g02=OS1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g007BS1oQ!#3;%>`S1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g004cS1qQ1EQ1?f7g00K4S1rQ!s%gg00KSS1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag02@0S23f:f9f<O3g01DjS24f;g01EnS25Q1[g02ABS26f<f:O2g014VS27f8!vN$1g02BPS28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5!sg%5!sg1EQ1Zf=!sg05O2S2=O2S2>!tT+!sh$C!sh%C!xN?J!wK$F!xN8F!xNaK!t%$G!xN&F!xN,KfH!xN;G!xN/G!xN1JfIfL!xN%K!xN,LfJ!xN%H!xN0G!xNGDQ!#;,'!w&/HQ1Zf@!w&08!wk'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!z>$g011YS2?fPO1!s5%5VS2@fPfO!sF&2CYS2AfO!sF&2EDS2B!sF/FmS2C!s7%g02HWS2D!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2?fR!tL$Q2@fSfR!|G%2A!s<+B!s<-C!s2&2D!s/%!tS,!se$TfS!se+S!se+!s<,C!s2&2D!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/@fVfU!tG+V!tG+WfV!tG+!s2%2D!s/%!u+-AfW!sW+XfW!sW+!s2%2D!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/AfY!t9+[fZ!t9+!s2%2D!s/%!th+Bf\f[!sK+!s2%2D!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Bf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Cfbfa!sw%cfb!{9$JAS2EfdfZfVfAfNO5Q1Bg02KiS2FQ2FQ!#=u'2F!#91%H!s=$G!#_?$Q1LQ2FO4S2GQ1O!s:3Hg02M;S2I!s?$@f[O3S2Jg02MXS2Kfe!#9k&2Ff0O2S2L!#4B%EQ1@Q26fe!wG%[g02NkS2Mf0O1g02P;S2N!sy/O!#4|/Q2!}u%!s4$[Q2OQ!#]s%!s%28!v9$!s$+S2PO2S2Qg02PXS2Rg02QmS2Sf0!sD%T!s{&EQ1@g02S<S2UQ2OQ!s]%VQ1U!tR$g00YHS2WQ1Eg02S\S2Xg02TmS2Y!u5&V=S2ZO3S2[!zM%1W!u'$!uT$O2S2\!uz-!s>'!t4$!t1&!uL%!s=&TO2S2]g02WNS2^!#gX'O2S2_!{3%S2`!}$'O2i2N1!#aX$NO2Q1BQ!xT@2GQ2HQ!x,+\O3S2aQ2Kff!x$$!wv4ff\!wv$!tl+N!s`/b!wl2b!wl0b!uY%!w,0!uv$!s?%S2c!uu%!uD/!u?%!{}&dfcff!{}%e!{},ffd!{}%b!{}0a!{}/!uvK^O3S2dQ2Kfh!uv9h!}|$!uv6!s`$e!uv2e!uv0e!uv;!s?%S2f!uv5!u-J_O3S2gQ2Kfi!}$-!y:$h!u82i!#3n$!u8$1!u8/!sj$i!u82i!u80i!u8&RQ2Sf!|a&j!uD3!sK%S2k!|>'Q!|9$Q2XQ2Y!tA%!|&$l!|&21!{:%m!st1!ts&!|&5!s=$jO2Q!{z2n!{z'o!vb,!yT$hfgfj!yT%i!yT,jfh!yT%f!yT0e!yT-!wFFaO3Q2Kfk!wC-3O2S2p!wC2lfb!wC+4!wC/bO3S2q!wC2q!wC0q!wC/4!wC%r!wC3!sK%S2s!wC84!wC+t!wC24!v[%u!wC34!wC9!s=$rO2S2v!wF3w!wF'x!{&3!ux$mfc!ux+5!ux/cO3S2y!ux2y!ux0y!ux/!#tw$2z!ux3!sK%S2{!ux85!ux+|!ux25!u5%}!ux35!ux/S2~!u{,!s@$zO2S30!u{231!u{&3!zA1lfkfn!zA%m!zA,nfl!zA%j!zA0i!zA2!v]$ofe!v]+7!v]/eO3S33!v]2!sC'fO3S34!vj/34!vE%35!vm&8!vm$36!vm2!sN+7!vm88!vm'38!vm28!v#%9!vm38!yg98O1Q!tK$!vg2:!vg';!yb-!uS1gO3S3<!uS0<!y?/9!uP%=!uP3!sK%S3>!uP89!uP+?!uP29!th%@!uP39!uP99O1Q!tK$!uP2A!uP'B!y7-pfofr!y7%q!y7,rfp!y7%n!y70m!y7/!v21iO3S3C!|K0!sA'jO3S3D!v?/<!v?%E!v?3!sK%S3F!v?8<!v?&!v<2<!uT%G!v<3<!v<9<O1Q!tH$!v<2H!v<'I!xd/!u=-kO3S3J!u=/=!u=%K!u=3J!tF/!u:1=!u:9=!tR%L!u:3=!u:9=O1Q!tE$!u:2M!u:'N!xN+tfsfv!xN%u!xN,vft!xN%r!xN0q!xN2!ut-mO3!uq/?!uq%O!uq2!sU+n!sU'!u{7@!u{9@!u;%P!u{3@!u{9!s=$!t[$@!t[%Q!v/5!#R-%S3S!tw;o!tw?A!tw+S3T!tz0A!t-%U!tz3A!tz9A!tz+A!tz%V!tz5!#QI%S3X!x%&xfwfz!x%%y!x%,zfx!x%%v!x%0u!#7b4!u\-q!u\?D!wU9D!te%Y!uY3D!uY9D!uY+D!tY$!uV4!#Rf%S3[!tO3E!w,-\!tR0E!so$!tO2E!tO9E!tO+E!tO7!tJ%]!vz&|f{f~!vz%}!vz,~f|!vz%z!vz0y!vz-!u-/G!u-&S3^O1S3_!u10H!u17H!u19H!u1+H!u1%S3`!u47a!t00I!t07I!t09I!t0+I!t0'b!t03!v9%p+01Ap+01@p+01C!vB$p+01B!vE+!s>$!sM$!vK%~!vK0}!zG/!ty'K!ty7L!ty9L!ty+L!x69!sn3M!sn9M!sn+M!sn7!ud,Ep+01Dp+01G!ud+F!ud0G!sM$!ud$!v3%!ug-!v:$!}38MfO!th9P!th+P!wS'c!tk1g02XeS3dp+01J!wS$f{fQfffsfMO7Q1Tg02ZNS3efQO1!s|&QO!#B{+!sY$O3O2O2g006dS3fQ1=Q1Z!w}$Q!#f8-x!yq%gO2S3h!sK$!u7%!uo$Lf0O2!u~,L!uc%2S3i!sj0y!z_'jO3i2O1gpB012OQ3fQ1@!se,Kp!yK&!t<%k!sC$EQ1@f0Q!sa%P1z!sa$Pg00AWS3lQ1@Q3kO2!sh'Q3h!v<$[b!vL&!s~,Q3g!t?$!#MO&RQ2FfRO2S3m!s;'g02]:!#[`%i2Q1o!t;$Qg02]OS3n!#W_&E!sk2SO2S3oQ2LO3i2R1x!s\$RfRQ3l!sP+3mO2O4!#Nm:!uo%3Q2!ty$KO1O6fNO6O5O!uM$IfoO6!w?0!sN$IO2Q3kO3Q!ti,D!tl0!t;=C!t;+MO1O6S3p!#VX+TQ3e!#jw$!w_'M!td%!{F'I!zR%!#Os/3qQ27g0156S3rQ1<!{c,!#4a%O1S3sO2Q2]O2!sZ$UQ3s!y-%!#YK&fS!wg$?Q1v!s+$!uC03p!w4&TO2S3t!tz/TO1Q!t\6!#]r$!{d&T!|b+T!|b'u!tW+!sR'!t[-Kg01THS3v!voJBO3S3w!vr&LO1O6Q3oO3S3x!tv,S!vr/!|:$JO2S3y!vu&H!te%z!u?0zQ27Q1vO1S3{!uC+S!uC+S!#>m$|O2S3}!vw,{O2S3~!}&$40f!|w-!}O&c!$HI-6?S41!$A}&42O1S4!s2&4!}v$!#cO,41!$BP,45O1S46O1S47!s7%8!~H'Q!#~5%!we+1[f0!yT049!u]/49!u&$Q!wZ$!u/%!~F%!#3%,!um&N!w:0!t98!t<%1[Q!u7%48fz!v%%:!{%24;!tS0;!tS;!#r_&!wl$!#rb,!s6&2!zK3!tQ$!z7/N!}00O2Q!tY5!#P>/4<!tY4fl!tB,I!tR%!#7[-D!uf0{!uf%=O2S4>!#7[2O!#7[0Op!#:[%!sg/|!{s&!uO-W!uO2W!uO2F!wT%!sk-}!x{&!u^%L!u^%?!u^0?Q!{=-W!{=+W!}Z&4@!uv+i2S2HGpB112S!#95$S4A!uN0NQ4>!uO/N!v6$O2Q4=O2O3S4B!#3e%2!$E=$!#yf4p+01Qf0O2S4Cf1O!#yl61!#ylCS4D!#yo>p+01Rf0O2f2!t#%p!#7'%!#yu$!sE$!wl'1!#y{-!wN'Y!wN2Y!wN2HO3S4!x>2p+01@!wT+f2!tv%F!wQ0F!wQ/Y!wQ+Y!#7e%!wN,T4Hupd!te$Ti2U3Hat!s3$U!w]$LS4G!vz;P!vz%!|Q$!v{2m!#oY$O1S4IO2S4J!vb=4C!x0$!vZ'L!s\%K!v]+Q!xk$!#o@%4L!$Bk+1\WS4!vh-X!vh2X!vh2GO3S4N!{;2!u{$O2S4OQ27Q2!tJ$PO2S4QO2S4R!vo-Q!#7-$4S!t,/!vr$X!y@'TO2S4U!vx$S4VO2S4W!tm44OQ44O2S4XO2S4Y!t/-XQ1cQ14O1S4ZO2S4[Q!sw%\!#8U%!s<%]O2S4^O2g02]iS4_Q4RQ4VQ4YQ4^g01V_S4`Q!$;4%TQ1@f0!#@N$!s4%!$WG$]jS4aQ1Tf1f0O2O1i2V1y!sM$V!sS%S4b!u%'!s,'!#Bz$!s3$O2S4cQ4QQ4Xg01^HS4d!t@'!s%/[!tL0!s19[!sS&!t,$g01^n!ts+_QQ1[!tp&4O2i2W1m!s]$W!#=h$S4e!vk$O!tj&4OO2S4fQ4PQ44g01`5S4g!~E%!s%&27Q27!tX;?!sm&!#>{&!v#'hQ21Q44!t3'!x%$iO<S4jOBS4kO<Q4_Q!xc$Q4\Q4]Q!wE=4bQ4SQ4[Q!vN_4e!w@%Q4kQ3{Q4ZQ!u\N4hQ1vQ4Z!uD'ZO2O<S4lOBQ4TQ4T!s>'!z6$mO<!uCA1UQ1U!sY&1UO2!t^'lO<S4nO6O6g02^RS4oQ4NQ2PfLO3S4p!{5&2!|u$q!s4'UQ4E!s:&r!$3m&S4sQ4o!#4o'!sC$t!sW'!s;$O2Q!si/2Mf[!sP&!$4Y0S4ug01XiS4vQ1dQ1eO2S4w!#Qh%1dO2S4x!sm&1eO2!s?'f!tX,y!s/'z!sN'!s\${g01YmS4|g01ZIS4}!t,%f1O3pB0000i2X2H!$^C$XS4~Q4{Q4|!si'fO2S5!$6F+12XS51f1Q3lg01ZmS52g01[SS53!t@'O2Q4xeS54O1S55Q4y!y]2g008aS56g00HJS57g00I6S58g00IbS59!sI%JKS5:!sW$wO2S5;Q!s?&2_CS5<!s1&lS5=!x|$8O2S5>Q!sX&tO2S5?O3S5@!s9'sO2S5AO3S5BO3g00L2S5CO2Q56Q57Q58!t,%!sT'uO2S5D!s:'<!s+$!t++rQ1sO1O2S5EO3Q!s{%FO3Q5CO2g00>US5GQ57O1O3O3S5HQ1o!s5$g00L^S5I!st$!$e^$0M<S5JQ1@f4O2S5Kf2g00MZS5LQ1@O1O4S5Mf1!sT%Q!sO%5O2S5Nf3Q!sJ-OO4S5Pg00N8S5Q!s=$g00NVS5Rg00O:S5S!s;'OeS5Tg00PDS5UQ5Ug00PdS5Vg00QDS5WQ!sQ&Q5TQ!sG$Q!sB%hS5X!u%%S6S5Y!v#$3O2S5Zg00SYS5[g00RSS5\!ty$!sG%!#I/%2S5]!s9&!#Im&2S5^O3S5_O4g00TcS5`O7S5ag00A5S5bQ5UO1Q5R!t]7Q!tt9Q!to'T@S5cQ!~O&S5dg02`US5eQ5]O4Q!t7%fQ!t2^Q!u[&^Q!t6%!~T$5gO3S5hQ5[!ua'!wp$i!tA+j!tABg00nDS5k!t]Vd!tD,1!y_$l!tD+m!saBlQ5e!u=&1c!#N+%41Q!#NN$O1O1S5nO2S5o!sx+pO7S5q!uC,!u#WZ!u#$\!vj-_!s/'!tY$4!u<$rg01dAS5s!s?-!~G$tQ5l!|k%uO3S5vQ5rO3S5w!tr&!tbY!tM%w!t7'ZO2S5xO3!tx-]Q5iO3S5y!t6+!w\Fx!vW+zO7O7O8!s$%g00VK!sd,VO2S5{g00Vmf0f2Q3lg00CiS5|g00GjS5}O2Q1EQ!s6$W_f0f2O2Q5}O3dg00XK!x-$Uf1O3O4S5~i2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#?E$]i2^4__x3!s4$^i2_4__x4!s4$_i2`4__x5!s4$!#<u'!s%+Tf0!#AV$2O2S60O2S61!#:U$!s8%!#V;$[f!#|N%63f6O2S64!#EG&U!s6%5Q1Wf6Q5nO!s\$6!sE%f4!#Gp'f5!sO%7!#G]/7!sU%8O2S69!yh%6:!#KF-6:!xT$!sg%!sM$;O2Q4]!#=/2!s+212\!s+$]!s+$^!s+$_!s+$`f0!#H=%^O1O1p+01E!#IU/MO3Q2Mf^!#F2$^O1f<fBfNf|O9S6<i2a7__arith!w]$ai2b6__sat3!s6$bi2c!s6%2!s6$c!s<'d!s<%4!s6$di2e!s6%5!s6$eO4Q4We!wi$T!s+$Up+01Kf1fqfpO8!s9$Sp+01Lfrf2O7i2f1H!s<$f!#Q,$!#UZ,2!#UZ'4>Q4AQ!#R?+2Q!#NC64HQ22!#N72l!#N7'6=O2S6>!#N7@2Q4KO3Q!#Mm+Q!#Mh5!#M2%2O1S6?O2S6@O2S6A!x[-@!#M2$6B!#Di$6C!#Lr$6DO2S6E!sw7!#\u'41!#:V'1S6FO1S6G!s2%HO2S6IO2S6J!t9-I!#3D$6K!t9&L!yk$S6MO2Q4_Q6AQ6DQ6JQ6M!#F;@!#LM04cQ6@!t'$!#HiaO!s%$fQ6?Q6H!#HiQ22Q6H!#Gv%!ut%NO<S6OOBS6P!#K/$!vx$Q!uk$!uUA6BQ6K!uDc!v1%6P!#IO+!#JF&!#J;$nO6O6Q4pQ4sQ4tQ4uQ4wQ4zQ4~Q51Q!#Eu6Q!#C8+Q5PQ!#B-%!#>f;a!#?0C!#?RD!#>YBQ!#<^nv!#;$%!x,%QO3S6R!#<#d6RQ!#;t'!#;f+!#;9/Q5{Q5~!#:1$!#9}$!#9t$!x>$\!s+$]!s+$^!s+$_!s+$!#9L361Q62Q64Q!#8W069!uG&S!#81/S!#81$!#8$cQ6<!#7:$!#6r$!#6~-!#6t$!#6j'6E!#6jM!s7$ff0O1n2001000010211000!s'$Q3ifKO6Q3yf0O6O4Q1DQ3xQ40O2eQ!#o\1!#4A%TO2S6Ug02a<S6V!sB/O6O4g013BS6W!tR$Q3w!#l]%6UO1O4Q1=!#V`&6!#]h&2S6XO2i2g1q!t{$g!#fZ-!#zM%Lp!#r~&NO3S6Yf0O2Q6X!#7V%gQ3vQ2?Q6!$VV&@Q6Y!#zs%M!#zs/N!ss$!#f='JO1O2S6Z!#zv-I!u[%[O3S6\O2S6]!sy$AQ6\O1S6^!s4$BQ6YQ!sE%_!s7$C!s7,`Q2D!s4,aO2S6bO2S6cO2S6dO2fjQ3vQ6]Q6dg02bL!sR$YQ6\Q3lg02d7g02eG!uC$O2f0g02fTQ6Y!uC%6ZQ6[!#q[/DO3S6efjf1ffO8O6!t'$^Q6cg02hA!uk+!sa'!sQ&bO8!sO$_Q6b!$hT&!$hh;1Q1Q!wO&!sr%p+01PO3S6f!$h},!x8$gO3g02j2S6h!st$!x8%:g01K3S6i!sl&Q!sg$p+01SO3S6j!x=%i!s7$f0O2O3!${U$3lQ1:!s?&T!t5$=!sE$!#o+&gf0!#_|%!sL'RQ5bQ1=!#f\$n10112Q00021012200i2h2q!#8,$hQ6h!tk%Q!tf+!ta$O!sn$O3S6k!tf-R!tf%!z-&1>Q3f!tD,Sg02k@S6!#?^$2S6mQ1:!#?O-56!%6C$lPS6n!u'$!s8$Q6n!tK,R!v8+TO3S6og02m^S6p!$N1$!sY2!sE$nnS6q!sE2!#hI'!#Ms%!s=1l!s=26nQ1kg030=S6r!sB,G!u+$O3O3O3S6sO3S6tO3O3!tQ/!wZ%6l!tN'S6u!sE6!u4+S6v!sE6!u4,6s!t='wO3i2i1b!wl$i!w-1Q6p!w%'x!w%7Q!tS-!w,$!u-&6wO3!sv9q!sv'y!svBv!t#2!t~&!t%0l!sd3nQ6m!s40x!s40y!s4+4I!s='=!wa/Q6r!#FI&!w\1!s$&2!xz$j!u=+f1!s1'1O6!sB'p!sB,p!sB3l!sB,!#G[&6!#GH/iQ!}U&1!}U/S6z!#9z$MQ1>Q6z!#G]%2E!sJ%4f3fof2O5!$]pR5!$'I'T!$Zx7!s@$!$tt$[Q!$Z{25O3S6{!$Ms06{!#=C/{!#On%|!$Z~4!sB&Q1UO3S6}!$]v5O!$`7S6!uE+U!uE+S6~!uH3U!%BG$!uH56O3S7!w7%71!uK,70O2S7!uN-70!u2%!uK4!s?'!uK$7!$`C6g031US74!#43%S!#48'U!$7~'T!#<1/U!sM$!#<1'Q!|L$75!#<1-PO1O1S76O3f6f5O4!$`jN8O3S77!vT&W!xs<Wf8!vQ9!sf$8!xs178!xs/78!vK;8!$9o,!$`mU9O3S79!u1&XO1O6S7:Q!$`i2!sC$f9!u4+!$`l/!si$;!u42!$'W/7;!u4&!$``2!s?'!u4%!$_=+!xI+Wp+01Vp+01Y!xI+X!xI0Y!w:%!xI'!$qy/p!}J&1O3f:f9!xC$!v2F;O3S7<!v2&Z!x=%p!v/5[f<!v/+!$_X/<O3S7=!v/2=!v/0=!v/&!$_L2!s?'!v/%!$]~7p+01\f=O2S7>!tL&!$^+/=O3S7?!tL2!$'s/7?!tL&!$]x2!s?'!tL$3!wS4[!v-$p+01]!wS+\!wS0]!sM$!wS+Y!wS3!$ts%f>f=!wS+!uJ'^!%0U$!uG$!$\n/?O3S7@!$\n9@O3S7A!uT0A!u;%!$\_3!s?'!uT%!$[<<AO3S7B!sy0B!sy&!$[02!s?'!sy%B!vM1_!uL$p+01a!vM+`!vM0a!sM$!vM+]!#4E$C!vP/!$w%%fBfA!vP%!tz1CO3S7DO2S7E!t},!sD+DO3S7F!u2&!$Y{2!s?'!u2%!$X[:EO3S7G!si&!$XO2!s?'!si%N!us/cp+01bp+01e!us+d!us0e!sM$!us+a!yB3`!up&FfE!up+!tg-GO3S7H!tg&!$WE;HO!$Rn-!$Ut<IO3S7I!sQ/X!uB,gp+01fp+01i!uB+h!uB0i!sM$!uB+e!uB3d!uB&JfI!{^/!tO-K!tw1[Q1DQ3\Q3]!tU,!sp$jp+01m!tU+l!tU0m!sM$!tU+i!yf%J!tX/h!#;,$KO3fNfM!t[$3_Q3aQ3dp+020fQfPfIp+01MfOfEO7Q!#a6$IO!$KE&I!}R/Q!$KB&33<!uL$=fR!v&%3S7Lg033PQ1=!#Mi&=O1Q1K!sH'6!s^%hS7MQ7LQ2WQ7LO1O2Q7M!sq&S!u$%3S7N!sE$NO1!v,+21!t~$p+023!v,'22!v,/!sM&!v,+o!w\3n!w\&TfS!w\+=fT!vY%3S7!$BM$=!w=$!u9'!#P{80Q1Qp+025!#Pi,U!#4`$!#9eD1O3S7P!#9e$26!$rF,O!sh+!#5z%27f!}\$!wN$P!wN/2O3S7Q!sV%!#3$03O3S7RO2S7S!|Q34O3S7T!z5$S7U!#kj%R!y7%VO2Q6}Q!$AA/!$A;%70!#5>/2:p+029p+02<!wO+;!wO0<!sM$!wO'28!wO22!$EL$7WO3f7f\O4i2j4LRa'pB112ji2k4SaL!s4%ki2l4Sa1!s4%li2m4Sa0!s4%mi2n3C!s]&ni2o4Hr!s4&oi2p3H!s3&pi2q2a'pB012q!xD=!xf&!xG$4!xG-T!xGJ!}C%3S7X!xJ&5!xJ-N!xJ4!}x$l!xM+OO!$:b0lO3S7Y!xP6!~W$O3S7ZO2!xP2!{K%3S7[!xS&\!xS&Q!w7%]O2!#494!|9%3S7^!#4?,!$Lf0!$I8320O3S7_!~i%0CMS7`!vs=21!vs&;!v-%!sN'!wN+f0!w0&\O2S7a!#Qa%Qf!wG&!ug%2S7!#9U%6!x1/7b!sb&[!wl-!t-%!sb'nO2S7c!t>/!sC&f^O2S7dO3!{B,=!z}+?!{B+>!{B0?!sM$O2S7e!{E&;!{E3!%S}%!xq$f_O4!%An+!u--cQ7a!u#:oO!#s1$Cf]O2S7fO3g034HS7g!sR,C!s1,;!%X7$f0f0!w4$!#\@6r1!#Ri$r!t4+20O2Q7df0!vn&!s:%f^!tb&!s5$1f_!#]|$!s7'2f`!#uQ%CfaQ1C!vW,@!v:+B!vW+A!vW0B!sM$!~s+>!#:K$h!vW/!$q-$7i!vZ%8fbO!#|P$2Q7`!tP&3!#a<2!uE'4O2Q6g!x:/A!tf+!$cs'2!$cs/2!s_$A!ta+?!x73>!x7,9f1!x7$12pi2s3ar!#3U$s!tZ83O2S7jQ7jO!#Qf'28!ts$!~8&!%DO$7=S7kg00^JS7l!tY$!vI/8O2S7m!#Y_/1[g034eS7n!uh%1g0366Q19g036`p,4RN!$k[%7oO2O!#_%/6i!t$$g037mS7p!sg&!#_{2g039=S7q!sE'!#`'3UO!#[,/S7r!#[+%!$$=$@Q1YQ7kQ!uF%CQ!$Hq%!uL$Dp!#8d%1\O2Q2;O!#ZN%2Dg03:OS7s!s3$!$Rv$2:Q2<!#L}%4!#nY,0!t+,AQ1[Q7m!%<_5!#zH$!s%%6FO1S7t!uB%S7!$p]$!s$&S7v!$:Z$1gg03;e!%d_02!sM,wg03=3Q7wO1O2!ut/xO4!#Go&!tf+B!yt/9O2S7y!x42Q!x/%5O1Q!wo;CQ!wj%5!wj5Q!we%5!we&!wH@D!wH0Ep+02;O2S7z!wK4EQ!wF%E!wF&;!wFDB!u@$yQ!vc$!v$%!}3,!{%$!}8$D!}3+C!}30!x}$BO2S7{!}6&@!}63!%\V%p!#?[&6O4f!tO-DQ7z!vx97!vx>E!vx&7!vx<7!vxGG!vx0Hp+02>!{B6H!vu&H!vu&>!vuDE!s|,Fp+02<O2!w%0!tY5H!tY0Ip!vX$2S7|!t\4I!t\&I!t\&?!t\DF!t#,Gp!#;@$!t\,!x],!tx$!yu$H!x]+G!x]0!v@$F!#6j'D!xZ3C!xZ,>p+02:!#Hq$!u`1J!u`0Kp!#7e$S7}!u`4K!u`&K!u`&A!u`DI!t#,Jp!#:I$S7~!uc-!$cX$7}!tc$!~N&!ua&K!ua0L!sj$O2S8!$di%2!$gH$81!ug/!#zG$82O3S83f0!{/9>!{/-S84!{2/!w@&!tz$!xb$LO3!{A&>!{A<>!{A-S85!{D8!uJ&!#z3/2N!t0%!x,'J!x,3!%Y>%S86!wi%f!{q1!t{&!v8$!w}$NO3S87Q7sQ87!wi&D!wi$S88O2S89O2S8:!wr7Q83!$gN$!{{-!$hD/!#pG%2K!v+&=O1O2Q1:!w{,83!wp/BO2S8;!vK&!w&-f0O1Q!vB;!u^'!v=/DO2S8<!un-!u73S8=!u:/Q8;!u;$S8>!u>$S8?O2S8@!uD&iQ7`Q1?!$$o12F!xz%AO2S8BQ1?Q6W!uA$!#KN-2BO3Q81!$X1&!#A|$KfnQ1vQ!$%D&!so%O6!sf&K!sf0AO3S8C!|y2I!xm+G!{6%DQ3{O4Q3v!uL,!vg7!wV&L!z\2!vy%S8EO4Q8@g01TcS8F!}D&KQ8;Q8EQ81Q82f6g01XDS8Gp!|[%!#M%&!|k,Q4o!#Kg/CO3Q2PfEO3!$V50!sI-DO3S8!#\@$!$/6&!$W&$p+01VO!$}x&!sa%!s;'!$W,3p!#cm$!sm0!ss'!$5y2p-!#5$$!$6#1!$SB7xO2S8I!s:'!$Tf'3>GS8J!s1%?0!s-&Q!$Ot&8K!se'!ym$LO3S8M!sj'!$T7&!se$Q8KQ5?O3S8NQ5F!wO%O!#;5$Q!$U$$!$T'&!$7l+!$Sy+!$SQ/6O2S8P!$SQ-f2Q5KO4!$Sy+!s?%f6Q5NO4O4S8Q!$8_C!$J2E!$Q>'8R!$Q>`!$O_-5O2S8S!t$+T!t$aZg03?oS8UQ!$U$-42O2S8VQ5uO3!t8+W!u:de!t,&6FO2S8X!t$+Y!t$`8VQ!u5+8XQ8S!u&-Z!t$D!$;P9mg00UgS8[!sE7f8O6S8\O7!t+,!x,F!v~%ZQ5]O3S8!y2'O8O8S8^!$<'`i2t4__x6!s4$ti2u4__p!$OM$uS8_!~592:Q65!#Ye$f!$M4$Q!$Mn-4O!xs$`!#W]$W!&+m&8a!sY&7Q1[f8f9!#on&29!&#Y$TQ1UQ1[f6!sU%b!$d+18c!$=&7!$=0C!s+$!$rm$uS8df0Q1Wp+02AQ5nO2!#66/IO3S8e!#5Q%[O1!#8q%S!#8q%S8f!s_%!#7D$O!sG1QO2S8gf6fKfwf~!#R|'9O=!$>WFi2v4cstr!s4$vS8h!%,N0T!#=&/Mp+02!%-{'2!$}E$8i!$lf'S8jQ1bQ!&Dn%8O1S8kO2S8l!#<n%KQ4M!sz&81!$Le$8mQ8lO2S8n!s?,4ZO2S8o!s?$!$Hx@8mQ8o!$Hxb81!t\$lQ1@Q81!$kQ-BQ8lQ8l!sB'!tv$pO<g01V8S8q!%%C-2!%%C$S8r!s902O3S8sO2!sQ'@!#<P+Q44O3S8t!s>46HO3S8uO2S8vg01]BS8wQ8rQ8sQ8tQ8u!v1$!$M0$EQ1?O1Q27!sk%O!$}d$?g01WDS8x!t%+!$#U$!wl%!%vs&1f0O3g01Wa!$s/%!#a[$!$tt&8y!u9&!tf+!$rB&p!#HM+z!$r?%4i!$oV%!te;!st58z!$Nr%6NO<!%7B$mO4Q8vQ!#?z$I!#?z1I!#?z&8HQ2PfF!#?m=EO3S8!$1j%8|O2S8}!#?s2W!#?s6W!#?s9!$pO'8~!#?v=!$p+$!{W$90Q!$oy'8kO!$oy&!{n%1000S9!&Sh%S92!$o<%!$od$8k!$od+!wO$XS93!$o^/!zD$9!#G'-XS95g03@VS96!u$&\!uU'!%Gj$1@Q2P!$2+$97O1S98!s<'!sT$]!#hc$1]Q2Pg03A7S99!sA-!#Bf$!v,,!s:'S9:!yL%1000g03ATS9;!sJ0Q3lQ52g03B;!u{+!s`%<eS9=!$#u-9:O2S9>Q1WQ9:!tA&g03BaS9?g03C=S9!t}'^!tN+AeQ9AQ96!xl0MO3S9!$#<%!u_,!sG-NO3S9C!uh+Q99Q9C!u\-!s3&S9D!uU,Q9;!s>%Q!u,2D!uO%9D!sg'9?Q9!t>1OO3S9!$wF%9FeQ9Ff0!x`${f8f0f!${v&2S9GQ4{Q!xJ$!s5$Hf9Q54O1S9IQ91f3!s[&=!s[1JQ4{Q50!s['Kf>!s[&L!#GF$!#<:8!s%556Q57g03DRS9M!#G`0~O2S9N!s:1}O2S9O!s:1|O2S9P!s:1{O2S9Q!s:1zO2S9R!#Gc&I!#Gu,AO3S9S!$@9,3!#I=,!$uE$=!si$c!&]D$2!sY&T!#HX3!t8$2!$;L$9U!sE39!xs$V!s=4PO3S9W!s=&!tq,!s|11yO2S9XO3S9Y!tj';!ts1>Q5DO3S9ZQ5?O3O3S9[!uK1CO2O2S9\!#Kr%9\Q!$wB-9]!#JB>!#JH,;O2S9^f7!#JH,4!#JT0!sS-9O2S9_f5!$wH,9`!#Js-!t,4<O2S9af8!sy-<!s2-3!sS0!}x$bf6!sG,O4O4!#K]C!$sz:YaS9c!#I,UgQ8UQ5d!#F+&6S9d!#FtH8S!#He+!$r9%g!$xl,!%mZ$9eO3S9f!s>'6O2S9g!#I6'O8!#I5C!s=9!trLX!tr<1!tZ$hO3S9i!u,,45O1S9jO2S9k!tuMg00UCS9l!wEV]!to$r!$t8H!sS$6Q!te'7S9m!#Mp_9!xk1S9n!suC!#P3b!#O'&!y>,4O1S9oO2S9p!$bU%^!t]+q!uTak!uT2r!uTDY!uTgSQ5g!uA%9p!xF+!tGB!#Q~Z!#Qv9>O6Q5p!tFE!s|Q?O6!uwB^!x/$!%#l&12!s%f!#vI-!s%J!#vb0O1O1S9s!s93!s$US9tO2!}2+!#UqI!y%%]!$js&g01\4!s?$!vC%dO2Q19!#3p,!s$%S9u!s1'!s5%v!#V:\!s+$ti2w4__x!$hx$wi2x4__x!$i?$xi2y4__x9!s4$yi2z5__x1!#Gw$zi2{!s5$!#Vl${i2|!s5$!#B-$|!s+$ui2}4__p!s:%}!#A{M97g00ZES9w!#IV&x!#V|,!#EG$!#<D$y!#W/$!sM'zQ!sP19yf;!sF/{!#PP'f3Q44!$4h&f3Q6HO3O2S9|!s8&;!$36%!s3$4Q1[f8Q68!$4e'[f:f<O2f7O!$4$%f?!#J8%}!#Y'%<!#M,%[f>Q2PO2!$J4$!sQ$=!s<$f!$LJ&fFQ1Wf=!%%8%Q1DfHQ1Tf=Q!yo$!$5b&1[f<f=O2!$oX$!#Ls+!s+5S9~!sA;!s+>!#YzHw!s+$x!s+$y!s+$!$\m${!s+$|!#ZF$!s+$}S:0!$Fl%!~Q~Q!%4A$!}~g!%r]1:!#S?%!#KB$2Q99!#KU/WO3S:2!#M6%!#ON&i!#Mj&:3!#OO+!s;,4Q2UQ!s['2RQ!$s2$i!tK$:2!sU/6p+02a!t6%2!tP$!tl/!#Tz%]!sP1_O2f9f<fDfWp+01Fp+01Hp+01!$G+$p!$Vb&!sS$Gp+02bOJ!#]s,e!#]g$i2~2z!%,x$~!#^33!&1Q&!#]b'Zp+02X!#]b'!#nG%!z`'ei302H4pB2130i312H3!s2$1i322H2!s2$2i332H1!s2$3i342H0!s2$!%-m$fp!#_X:35!%/,$6!sT$5i36!s6%7!s6$!s<$2vi375Hoff!sy%7O4Q8n!$vX&82O2S:5!#s~+!#{?$:6O6S:7!#`O0!#Ws$!#`O/CO2S:8!%h2$a@S:9!#{o8?!$'x=M!#t#%!$7F&!#{]4!$,?$!$'x,1!zZ%:Q8i!~x%8jQ:8!#y_'K!%b}+8;Q!%Yf02:O!uh$;O2S:<!sL$!uM$::Q!%d;+!#bl%:=!#3~':=!#bA$:>!t7/PQ1q!#_4%!v;+:8Q4PO2!y6&:8!tN3;!tN%?!#d$1:@!t:,!%1<%:A!t:'+01m!#^H$!sW$!#aT$:B!%bH-2D!t73<!t7%!wh$D!%bK12!%bK02Op+02EO2S:E!sm3=!sm%FO2O3S:G!#z-%P!#z-/FO3S:H!su,Pf!$Nf'2!$Ok$3{O4S:I!$|F1f3!tK+RO3!ta$!sg%!$uA/S:J!$v#1f4!t4$p+02S!s^&!yb%S!s^1K!%6'2!sc$5p+02Qp+02T!sc&!$,k$Tf0O2S:!%6A'S:M!{Z3Tp!$+j%:N!xT0N!vT3BO2S:OO2S:PO2S:Q!v'&P!xZ%R!xZ,R!xZ&SQ:NO2O2i383HmcpB1138i393Hpw!s3$9i3:5Hcon!sB%:i3;2WI!s2$;!t~$!%eU&:T!xX0NQ:D!tw%8<Q:C!x5%U!x5&O!x50EO3!y%-!yn&EQ!xj$!x='K!x=-V!x=2!sX&G!v'3?!yY%WO2S:Xp!$&n&Q!x`0Q!x$1Y!x`2!t%&H!t%3@O2S:ZO2S:[O2S:\p!yf3!y-%!yf2]!y-7!t1&I!t13AO2S:^O2S:_O2S:`p!z931!z94MS:a!%iKE2!'7@$:b!|=$!%hn+S:c!%hq92Vf!%hq02QO1O!%hq'2V!tX'1!tZ/d!x\&V!x\0LO3S:e!x_,V!uw&L!uw3D!x,%!&fM$!%hu&!xq&g!|03!t7$MO2S:h!|00h!s|3E!s|%i!sz%!$%W$:j!|#,j!|#&kQ:h!#6o$!{P+T!s+$!%iN&:l!v}5:L!%iB$!%h~+S:m!vr5:b!%i%-!}T$1S:n!vm+Up!yR&!tk$o!sr,p!vp&U!vp0KO3S:q!v&,U!vp&K!ur3!#`?$:r!s,%s!vG%!vo%tQ4!#3|3!xD$LO2S:u!sQ$S:v!vu'uQ:fO2S:w!s?&xO2S:y!vb'x!vb&zQ:uO2S:!s3$|!#:J,u!%Ii$:}!s4$w!s4&~O2S;!$ey&:~!#vB$;1!sk%;2O2Q8wQ:yQ:{Q;0Q;!#vVA:vQ:}!#vVb:uQ:u!#s<%!tU%3!%gG$Q4jOBS;4Q:x!ty$!t5bwQ:w!t5'wO2S;5!t506!%dyB:zQ;1!tTd!uA$;6!#y3,S;7!uz&;3O<O6!$5g2L!$5g$NO3S;8!#s}/!#n}%!#s4';9!#th+_!#Hc&;:!sW'!s>'!#tk7a!sV+;O2S;<!#N-/;=!$5i7!#RL/!#ho%MQ5A!#kR,AQ5?!#i>'!#i2+S;>!#i02JQ1@f2O2S;?!%a$13O2S;@!$4U-O4S;A!$47ceQ!%]4+;B!#[yZR!#[|:5O6S;CO7S;D!t&+!#dYW!$0-'rO3S;E!%\%3Z!s/'r!#fj&t!$0Z$;!$8m$;G!sa&H!#_|&!u$:6O6S;I!#Z+$!#YjQu!s+$!#XQ36!$w]+f2O2f4O2S;J!#4T'f2!#4E$;KQ!$ER'!$0x,!xg$LO2S;MO2S;N!sS&O!'Ir$!#U5E!#TW%!$tB'!#O?-\p+02RO2S;PQ!#7j1JO!zF$QO2S;R!tC&!%Go$S;TQ;PO2!$0r%JQ5nO2S;!|S'dO1!s=%;P!#QS&2BO7pB!%G`G:|epB013;!vj$!%Gf+2O!#FV$!u,$5f3O9!sM$8!s+$!s2%:!s_-Sp!$GF&3frf2fpflfkO!sB%!%Wx02!%Wx$S;V!#K5%:DQ:TQ:UQ:VQ:YQ:]Q!#@{+2Q!#<|:2O2Q!%Wk+S;W!#<|82Q:nO3Q!#<Z,;X!#<Z'!#<J$:sQ6?!#;v&;Y!#;v+!#;\$:w!sE$S;!wP$[!xC&;Z!#;Q$;\!#95%]O2S;^!s`'!#;F&6HO2S;_O2S;`!s`'_!xC&a!s`&b!#;F$;[Q;]Q;`Q;b!#;FF;4Q;Z!ss$!#:@f;5!%W?%6OOBS;c!#:5B;\Q;a!tIc!u6%;c!#:5/d!#:50;8Q;9Q;:Q!#8\F!#8-,!#7PD!#6{D!#6Aa!#63-;GQ6QO3S;e!#5d&!#5Is!#58'!#5-$;N!z;&f!#4g^;R!sl&g!zs&h!#48$!#4'i;^!#4'~!#4'+!%U>9!#F6'8;Q27Q:9Q8!&UJ&1[Q:<!$8^/;i!#Jj';i!~[&jQ8;O2O2eQ80fpO6Q:5Q:6O6O:Q3vQ8=Q8!$9&$YQ3f!#P',p+02NQ89O2!s;+!$YA-N!$YA/Op!#Lo$!#S6-O!$YA,J!#No$S;k!wz&:E!$VR$!&Mj$2O2S;lO2S;mf0O4i3<1l!vY$<!tb$>Q5|Q1>g03E>S;nQ88!vj$!#dM$!$^T&!$Zl&O1!s7'Q88O2n!vr%0020!vl$>!u<&;kQ;m!u]&Of0O2S;o!$VS%Wg03FPf!yJ$<!%'R+@!s8'3S;pQ2WQ;p!wL$!sE+!t]$=O3S;q!sE$q!vQ2O!vQ0P!tr$!#[x0!vQ/KO1O1S;r!#WE$!s]1FO2!v]/3O2S;s!#TC'P!vM%Q;n!#NI%F!sh$\Q;sO2S;tO2S;u!tL&p!#bj$s!t`/!v`+PQ;u!v`3O2!%1t+!#]`$>O3S;v!#b\$p+02!yd'!uq/R!uq&8g!ue&O!zm%w!uh/N!uh%xO3S;y!uk&8f!u_$S;z!$d8-S!uX3I!$_N$;{p!$H^$!u4%!u<%!$Hr';|O1S;}!s='Q;{!uS7i3=3Hk'pB113=i3>2k'!zI$>!#C6'p!$h[%;~!#@{%?!'>1&7`!%0:$2PQ1!$^U&!uA%;z!wr%p!#YR%<0O2S<1!uF4!${6$QO2Q!tw,f0!tv7!zi$2Q3fQ5|Q5}Q5|!t?,!t#3f0Q;}Q;|!sl:i!#ga+!#bh%p+02HO2S<2Q:[O2S<3!sF$E!#<&&!wb'44O2S<4Q:^!{/+!xH%<5!#h$-!s:&6O!$F`$P!$E8%N!$E81N!sM%7Q4oQ8eQ2PfKO3S<8!$E>;JO3S<9!#OQ0<:!#OQ+!$Bd&S<;Q!#OQ-\!#OQ9!$@g&!$Q71<<!%m1>!#Ny%!#Nt1;?f1Q;@!$6}-!#L9E!#<v$EQ;FO3S<=Q5^O3!$3v+;G!s7$!$+p'!#='J!tz,!x01f0!x/$!#Jr%!wB$>O2!%6^&!&Q/,<>O2S<?!sB%!#E{%!#=1/!xX+U!#<Y$G!y_&Y!xl%2S<@O3!#<^F!s+$v!zE/!x,$Afv!&[{'!z>+<!#M:$Q:Z!z;+N!#;^&<A!yj1BO3!}T$@Q<5Q1@!#4K/SQ25!%QC$!#48&OO1O1S<C!#6z':N!#6n,p!#ia%<DO2S<E!#jg&p+02Q!}j&!s3$RO2S<FO1!|v+P!tQ$!#cd2SQ;|O2S<!{y$O!#`#+!#5e$<HO3S<I!#<r7S!#6T%!tr+!v,%O!v,+P!#9K%!u@$<Ef0!tW%3<g03G0!$he%RQ<1Q!tL0!$PT$!s7&lQ;|O!'oA-Q<F!s61!ui%U!t`$!t=$!sB4V!v2$!sB9!#LU$!sB9X!sc$!sB9!yq$W!sB9!#z9&!sB7[!sc$!sB9\!sc$!sB9]!sc$!sB9!y%$\!sB9_!sc$!sB9`!sc$!sB9!#}o&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{b$g!sB9j!sc$!sB1m!sB&!|&$i!sB%!sV'!{-$jO2O!'pj$!'vI-!s7$!'vB-!s7$!'v;-!s7$!'v4-!s7$!'v,-!s7$!'u~-!s7$:!&X|+!'t9$;!s7,:!s7$<!s7,;!s7$!'ub-!s7$!'u[-!s7$!'uT-!s7$!'uM-!s7$!'uG-!s7$!'uA-!s7$!'u;-!s7$!'u5-!s7$!'u/-!s7$!'u%-!s7$!'t{-!s7$!'tu-!s7$!'to-!s7$!'ti-!s7$!'td-!s7$!&\N2S<JQ<H!#YX&`!#Aj'p+02SQ!#6X+!xT&Tf!%sJ$!#6K$!&RX&:_O2!#8h,\Q<0O2Q:_!#8?'!s<&DO2!#8G'!s|%!#G}-Up!$e/$S<K!#881!#ev$!#p%%!tX&!#oJ'!t`&!#8/'f:p+02BQ4oQ<9!&O[&<L!#@O;KO3S<M!#@O1N!#@O+!$[0'<O!#@O/]!#@O9_!#@O9P!#@O8!#@I3JQ1@f1O2!#ghC!&Dz\Z!#h#&<Q!sVBZQ5eQ!&DM'O7S<!$uj+<R!#W<B!xi$DQ1VQ1Wf0!$;h+Q!'ic&!&>4%<S!#Vn-!#HN$Hp!#|T$!#@@F!#J5/BO!#d/&B!#J2%eO2Q:Pf0O!$3]$fp!$&e&8O!z7$6!#<M$3lQ1?g03HEQ<J!xK$9?O;!#MZ4<5O1Q;xO3Q<1Q<IO4e!#?++}!#Lf$5!sx$O6Q;w!tE,Q;np!#OI&PO2g03IR!&yL+!yI$6Q!$#0$7O6pB013=f4f0f3!&,a%r!#AX$WQ;vO1g03JnS<TQ5|!#NB+GQ8`O2S<!$;=&S<Vg00ZbS<W!~A'X!$%r%!s]/!$$l/f5!wZ%XO2S<!&+\$<W!#JT%O!#LZ/!&F0&DIS<Zf0g03KJS<!~0%!|o-HO3S<\Q!sw%]Q1[Q<\!#LA%!'[-$!t,+i!#GI&D!tp&<!&_f%!sI$!$fF'f2f1O3O1S<_!yN%!s@,1f0!'2w$!se'2!|Y$!t0%!}>%`Q<_!sF,3f2!sF0g03Kg!tC%f0!#[U'0012!s-%!#bx$!$m6&<a!u$&<!$BD$V!s+$RS<bf0Q<]Q<^Q!$p01N!$5Z$<c!s902O3S<dO!$p03N!$p0&<e!s>46!vv$fO2S<gQ8wQ<cQ<dQ<eQ<f!$nDEN!sp-!$o:-!#Hz%h!$o:P!st/<h!$o:223O4S<iQ<g!#Q'%OO!#Q'0!#QR%jQ<LQ<NQ<OQ!#6+1!$lB'`!#6[%Q!$l+1aO!$l++!$CW+!#y,&O2Q;;!$i>0!sG/!$iE';<Q1WQ;;!s['!$i=%!sQ$b!#8U'keQ<k!$k72Q!%dg&!$k47RO3S<l!tp0<l!t4'2U!s3'S<m!tt1!s>$!$k41<mO2Q1WQ<m!tu2!t>-SO3S<n!sz&oeQ<o!$k4$9GQ9KQ9I!&AN2!%2J+BQ!&^w7!$f}-AO3O3S<p!%1G1O3!#T,6!%0x03Q5K!$d>F!$czW!$_[$!$\V&O6S<q!$[aM!tAW;G!$bg,!#{/7^!$D#$S<!$aB&O6!$UJV!ws0!#5@&2O3Q!$Si'<s!$Qo%4O2S<!$|>&;N!#zV$!#8d$u!sW-!#lUE_f0!{b&j!#VP$Pf!&RO/2XO3S<vf!&;/$!#;+%!#=@4~!$v~+!#8g1TO3S<w!#9r/!'OZ%Q1[Q!s@1p!#h$%2O2O3O1epB213!$J6$!$KC$!$KU$!$Kg$!$KCA!s+$v!sP$7!#Xa%f!#8`&ZQ5}Q!#:b4GO3S<x!vf&y!tm$xQ:WO2S<z!#:b'eg03LHS<{!$6[/!sa$|Q<|O2g03LeS<}Q<|!&2K&!tB%!sY-g03MGS<~!s4%Q<|Q<yO4S=0O3!sJ+Q!sE0zO4S=1O3O2Q<!u+,Q!sX%!s4+!sG$!tw'Q!#>?'<UQ:X!s='p!#m]&6!&Ee$!tm%WQ<V!#I@$!s4%!#cl-!#e,,f6O2S=2O2S=3!#d%6!#I,$S!$@<-1\Q=!xA%2S=4!#dH;!%B\'QQ!#\d'!%FL$=O2S=5!t<&R!t1&R!#@d'2>!t''6Q<B!#\J+MO1O1S=7f8f5Q4oQ<\Q2PfJ!%&+18e!#I>/!#J0+!&r@&!#J,/[!#J,&9>!|j/!#c<;!#c9=!$2h'!#IyY!#ILI!%:&'7S=!$or+=!#4MIQ!#C1+!#IU$f1O!#IT0f2O!#Ls-!#3i'f0Q1Xf;f:!#bmHO2!#hy,<7Q<8Q<:Q<;Q!#g978_Q!%8u,G!%8u$9E!#>-,<!}L%!#d[+!#dV-WO2f6fQf}p!'H7&!s=$?!%8VH!s+$v!%8K5;w!%8,+=9Q!%7r6<B!#xz$=:!%-\$=;!s?,4ZO2S=<!%7rE=:Q=<!$&Nb<B!t\$lQ1@Q<B!%7r68pO<Q!#CX2!#CF>0Q92Q93Q95!#CR+b!#CR9c!#CR7c!#CR+!#Sq'!s:'S==!#Cd6c!#Cd0!}d%==!#Au$==!#Cl6d!sx+>eQ=>Q96Q!#A~%!tt,!#:7$!#CO+w!#CO-!s3%S=?!#CO1w!tX6!+<^$Q=?!#CO<UO3S=!&t2%=AeQ=A!#CO+HQ!%/9,9JQ9KQ!%-mR!%&A@JQ1@f7O2S=B!%&/-S=C!%&2+!s+$9^f9!%%H,!%&:,!%&74!s{$8O2S=D!%%}-S=E!%&$+!s{%af:!s{-!%&01S=F!%&3XQ!%%@h9!&'M$3S=GQ!%%2/S=H!$BKC!tgb!%%5=2!tg&S=IO3S=JQ!%%#/S=K!#Fn+!$t'c!s+$w!s+$!'Pq$!'7$$!'Rp${!s+$!$sP%!s+$}Q:0f0Q!$k_-U!$k_4]O3S=L!}$&!~Z'o!#30&!~X+!s8/!sU'!$kY'oO1O1!s=$!sR,6p!#jF&]!#ZA$U!$kY5c!sP1e!$kY']p!&^G&Np!&WM&!t9$_p!&6W%!t9$2h!$kY6!s+$!$kSE!#nH&!t[&!#{g%!$kS'p!#Fpa35p!$jy,p!$jp&=;!$jp&=!~I$M!$jp+!#A]%NO6!$jm8=3!$4|%!#Ct&=4O!%tL$2S=OQ;w!#AY$=9Q=!+Pz+!$iZ&!$$]%!sr$=OQ<6!#B-%[Q<6Q3{O2!s[/PQ1q!#X/%!tL+1[Q<!#JU&6O2S=PO2S=QQ27!+]8:!%v#$!s$0S=RO1S=SO!$[6&8f!#iD$!#W?-=T!tj+=T!tj&Q!tj$!%~8$!#Zg&O!'Lu32JQ:!te$U!$i>2U!$_h$[Q<KQ:rO2O3!$^&'!$]r/!$h_,RO!$]U&!$h\7!|`$X!$bz/X!$at-!$hY7Vp+02Y!$bQ/Y!s[0!$hV;!t{$Z!$b$/Zf0O2S=V!$G%&!wr0!uI+!v6$!v3$W!$%1-!$ku$=XQ!wS-=WQ!#Oi1!'uL%!v0&V!we%Y!we,Y!we&X!#EQ%138!s+$9!s+$:p!$hD4=Z!w^0TQ=UO2Q:QO3S=[!$I84!tG%Q!wQ+S=\!$gs8MQ:i!y8%T!vM$!w_0W!w&/S=]!$g[8!$kc3F!ut%p!x\3!x#%!x\0S=^!$gR=O!t$3G!t$,!y%01!y%4MS=_!$gIF[!x{%`!$gI1!$gF:\f!$gF1!'Sy$!#PX&\!tU'!$gF,!wc&\!#St/R!$ly-\!ue&RQ;Q!yM&!$g',!z]9]p!$%z$S=a!z]/@!z]%b!z]0a!ve3K!z]+!$g?%=c!zZ,c!zZ&bO!$g<>=d!vp5=V!$g<2!ve5=`!$g9/V!#54$e!v`+[p!y9&!te$f!vc2!&o>/2!{c$g!v2,[!vf&Q!uf3IO!#Tm'h!$g3+!$g0/!s%%;P!vk/!$pf$=i!vk$S=j!sH$R!$g0$=kO2S=l!vS'k!#M+%mQ=iO2S=nO2S=o!#9z,i!'8D$=pQ;!ss$!$Ka$T!sU&r!$RR$=lQ=nQ=qQ=r!#MVAjQ=p!#MVb=iQ=!&h`$@!tU&sQ=SQ48!'&mQ=RQ48!sn&48O2O<OBS=tQ=kQ;S!$RscRQ;!'m$$@Q;RO2S=u!$gX-=v!$TIB=mQ;T!vId!uA$=v!#Pq-!v]%=s!$gU&<lQ2PfTO3S=w!#Z?/!#NX%!#}L'=x!#ZB+e!#O/'y!sW'!s>'!#}L7gO!#}L7=z!#nF8h!t,+{!#Qu2i!#Qu-:3O2Q:4!#Os+S=|!#QW+i!#QW+S=}!#P$+:!+ac$Q:!';B$O2S=~!#Q]/j!tM'>0eS>1Q>0!#nN2Y!#nN%S>!#nQ9ZO3S>3Q!#R$->3!#R$,!s3&S>!u3/>5Q9;!sA%!u+%>6!u+,>!u+&>!u++>7!#R15[!th+8eS>9Q>8!#nZF!$kA48L!$kA%S>:!#np'9MQ5EQ!s7%!%Ua,>;!#RF8!#nU%!%xf';@O4S><!#PhB<!%KI`!$ke$8V!$&d&>=!$jae<=Q5tO3S>>!$[T+<r!$j:$>?!$EF'!soE>?!'1b'<=!#aY'!#ntc<sQ<t!#8e/;KQ;LO2S>!'I/%>AQ1[Q<!$x%%>B!#<$'>!#^@$Q>@!}V3pB!#nx@22!#nx$XfM!#:i%jp!$<e$!&[c$VO6S>CpB!#nw9!#>_7fp!$>g$S>D!#:r-I!{X%E!uB&!$T^$[Q>!%4M3T!#;x%>G!u_&H!u_,H!u_&EO2!#OXaO4Q=o!$^39U!#I8$<p+02;!$^3HRp+029fxf8fvfrfq!$k88O!'D2-=UQ=ZQ=[Q=\Q=]Q=^Q!#Dg+2Q!#@u:2!$k5/!#@u82Q=eO3Q!#@S5!#@C$=h!$k/+!#?r+!#?M'6?O2S>IO2S>J!w?'I!#?M$>K!#=G$>!zV$!s`+pQ;gO2S>NQ1TQ;h!sJ&O!#?B$>JQ>LQ>NQ>O!#?BF=tQ>IQ;g!#=Vh=u!$jn->P!#=KB>KQ;h!tIc!u6%>P!#=K;=wQ=xQ=yQ!#<,1={Q=|Q=}Q=~Q!#:T$>2Q>5Q>6Q>7Q!#8ZE!#7n,!#7Lf!#6wa!#6i16QO3S>Q!#6iNQ!#6i~!zz$!#6S'6HO2S>!%<o+>R!#6SRQ!#6$C!#5L$>G!t;&S!t;,S!#5/n>M!#5/~!#5/+!$l<B=5!#Ot'<3!$5V/>!#[x+>!#[x&5O2S>UO2e!sg0!#_#$=!,<d$2Q!s_$!sL%!$Y#%=MQ=NO6O:Q;nQ<Yp!#Y3$!$>T+i3?3NEk!uN$?f0O1i3@1s!u1$13@!u1%12r1112K!v~$@Q89g03MgS>V!$>},!$kB$p!&@2$8O5O6Q8:fkQ89O1!$?4&!s+$>Q!&@\->Q7x!&@\%1Q8hQ!%MQ:1[Q:8!&DE$>W!ul&7xO1O1S>XO2S>Y!%LB->WO!#af2!%Kz->YQ!%Ki&:>!sS/!%K^6!t=%7wO1S>ZO2Q!%K7&:A!s`'+01mQ!%Jt'!%JR$:GQ:IQ:JQ:KQ:!#R,0:N!u>&[Q!sw%!|c&:SQ>[O!#\fJ>\!%#q91Q1?Q:cQ:dQ!%?L-1[Q:h!tG&]!tG&!%>t%:kQ>!'L+&!#VS8>^Q:mQ:pQ!%<U1!%;Q$!s{%_!s{$S>`Q:xO2S>a!t%$zQ>_O2S>bO2S>c!vt-_!'t2$>dQ:~O2S>eQ1TQ;1!sU&f!#;b%aQ>bQ>eQ>f!#:6A`Q>d!#:6c_Q>_!#R1%!tU%gQ>ZQ1e!#S~Q7wQ1e!sn&1e!#S~%>h!%:='!%;RH;7!t_&>g!%#H~!%#HG!$+W9;C!$;YC!$N}-S>iO7S>j!#;{B;I!#;CF;HQ!'j`1Z!%iv%7vO2O3S>k!#;Y^!%6r>f4Q1Wf2!$PM&>lQ1qf6!{@&;O!'fw'!&[Z$S>m!#;iI!%$g6P!&U#$!|;%nQ;!#;[&Up!%SX%>o!$#b+p!%$q\>c!%5v~!%5v,!%5f-!#4s;2Q>^Q;WQ;XQ!%4X->`Q;ZO2S>pQ1TQ;\!}]&qO2S>r!sJ'dQ;!s<$s!sJ$a!sJ&t!#3X%pQ>qQ>sQ>t!#3XF>h!%1t'!%31H;d!}l~!}lR!|xle!|x+!|b{!|Q2f!#Cu%!|GX>nQ;gO2Q!|#kr!%1r~!%1rM>Q>XO2Q!%1V&;jQ8>O!%1K7O4O!%jT$;!&d?+Ip!$]k&KO3S>u!&a<-fi!s4-1O6Q26Q>up!%$6$fm!s/%1O6Q74Q>u!$\z%JQ25Q8DO1Q8AO!&yP+=O4ei3A2PD!us$Ai3B2SL!s2$B!$W~$n2!uQ%000121!$W|,fi3C2H!s^%C!sR'1!sR6212N!sX$pfaf1f5O7!vv%!#FS%33!si$4f0O!#J=$4!w+,!s0%n2002!&~K$!w7$1!&zK+!'&]-7f!&|#-!#J5$p!%-m$!u{&=!%1F/>!sM$O2S>v!#IE%:O!%1I1!+uB$>w!vP%4f^!&d9+012QQ7a!tH$3l!'%I+fO2!u>%!#LC%p!sQ$j!s+$!,mN$l!s+$!+=s$n!s+$!+ZH$pfUf0fSfIfEfAf=f9f3O=!s@$!$`Y'7OO1g03OF!'6G+UO3S>x!'16/jO3S>y!%4W+HQ>xQ>yO3S>zQ2WQ>zO1S>{!sG/!su+VO3S>|Q7XO3S>}!sT$}O1S>~Q1q!$NY&!sU-W!$K-,p!'1g%?0O3S?1O1S?2Q1DQ?1!{},!#gA&fWO3S?!$XS%7!#}i+7Y!s9%?3!#^v%?4O2f0Q?!um$f!tP6XO3S?5!tS0mO3S?6O3S?7O1S?8!tS$7!tS6!sb$!%,d$Q!'3P,7Z!tS&9!tQ%:O2S?;Q3vQ?7Q?:f!'@Y&?9Q7ZO3S?<f4g03P@S?=!t$%!zW-!';|:9!'6[+p!'@O$!&#h%=p+028Q1Zf!'ys$!#b'+1h!t^%>O!'<SI2O!'W|%!'3|&RQ2Fp+01CO!'7/2<f!+R^%!#7'$DO1Q7RO!'6w+7TO2S??Q1TQ6|!$6;+!&kE$2Q7!'6+%p!+[P$!so,HO!'=G,7O3S?@O2O2!tJ0Ap!%6^$!}Q,A!'V3&!ut/!'S0&!$/b&BQ79Q7hQ27!$4A%7iO2O1O4!y<'=fdf:!$f_&!yJ/eO3Q7<!ux+34Q7=!wD'fgf=O3i3D2E!#Mx$Di3E1E!s1$Ei3F3NEa!s3$F!#N>,Si3G3LR!s?%Gi3H3SaL!s3$Hi3I3Sa1!s3$Ii3J3Sa0!s3$Ji3K2C!sY%Ki3L3Hr!s3%Li3M2Eg!s2$M!t,$Xp+01n!yqC!$U>'f1f0O4S?A!z%&!,g^$7c!yw/;Q1Z!sW,2f1O4S?B!w93k!z/%C!z/J!sw,3f2O4S?D!z?+>!z?1FO2S?E!zB2?!sf,4f3O4S?F!zR/G!ya-Q?FO3S?GO!'>Y4!sk,5f4O4O3S?!#k:+!sK56f5!sK%I!$>V1!+sQ%!tp'!t/77f6!sb%!,%J/!{n'K!{n/K!u3/!sg+8f7O4S?K!$Yd%!t9%7{!{o,D!sR,9f8O4S?L!|#422!|#2E!wW6:f9O4S?M!$/W-Ep!${t$!#;D%A!ue$!|\+!#;K'@!v#%!|h1g!t%,;f:O4S?N!|x7h!$\v6f<f;O4!$g&$!}7%C!v:6=f<!sK&!#6TMJ!'F1,j!ztB!'KE'K!'Ey,d!#5p3L!'KE,eO1Q!'K8%!'Jx$!'J`'g!yD&!'J]'!#~W%2M!s0$!'J]%!v]+7!u^,FfE!u^$!vZ'77!vP6GfF!vP07;!vP6HfG!sK-=f:!sA,IfHO4S?O!#pR$3D!#4}$!#4v+2j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pfj!wOCQ!#3{'M!wP-m!#3FJ?B!#37'N!w[-g!w[4OQ?D!w\+h!~w0DO3!~t-?G!~Z+?H!~@-fj!~=3?I!}{3fl!x2+lO1Q?J!x20Q?KQ?O!{[6Q?L!{\8JfI!x20!u%,M!$eR-!sV+KfJ!sV%g03P`S?P!{o+O2S?QQ?N!sR,Lf:O4!s5/KO4S?RQ7g!t/$Q!$'X%?SQ?QQ?Sf0f;O1i3N2!#Ru$3!sq-;O3S?T!sr-O3S?UQ?PQ?SQ?T!s%$U!t#$HQ?!%&i%S?V!sD$Vf0f<!#I,$!sy-O2S?WQ?WQ3lQ?VQ?WO2O6!sh+Q?Wf;fLf1O6O6!s>&@!tu$Uf:fKf0!s<$!w9&NQ?RO3!#OI$!#KA$E!s+$F!#H4Li3O2z!ul%O!s8$J!#L'$i3P1p!#jh%P01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PM'B013G!s+$H!s+$I!s+$J!s+$K!s+$!#M|$M!sV$X!s+$P!s+$K!#N6'!tX4p!'b=&]f{fwfsfofkf]f\f[f4!s\$=!wB&DQ2WQ?<O1S?XeQ?X!$2N-fYO3S?!#H6%!$2K3fZO3S?ZQ!$2H-?Z!$2H,!s3+!$]G-!s;&Q9<!$2?+2VO2Q1WQ2V!sW&!sU%g03Q>S?[!,Zg&!sI$PQ1UO2S?!,56&2PQ2!$AB%!,W+$!se0eS?]!,We'9!%#D%!$Uq-f]O3S?!'Ty,!sb+RKS?_Q!sA'!sb+2fQ2e!uG,9!,Us'1@Q2k!t+$6!#?l-P!$bf4!#Ft%!$bf1!,5%&S?`O!$W7,!s=,aO!$bi5!,5_'!vn0!sc'!,4s&S?b!v]%?b!w$0Q?[!sP2Q!vw0!sn'J!sn+!w1&?!w11Q?]!sP2!w31!#@f+!w,1Q?_!sC3!w/,!tK'!,55&S?d!s8,!wH0!sM0!sb0!,5%&S?e!wa'!xg&p!'_v&!{B8p!%`<%?f!{E1f!v]&!{E$!s3'!{E0f!wU9!s~->O3S?g!te&h!w^&h!sr&S?i!wa,!sL&!wZ4!ss-?O3S?j!ss&k!wc&k!wc4!sI&!{i8!#C?$3S?l!we7!s<'!w^0!s`-AO3S?!%+`$Q?m!w]/!s<'!sZ5B!w>'1@f5!&t5$Q!+fG$!v|&9<eS?nO1!$rd,!sA&f=Q!s?+TQ1Uf8O2S?oQ1Wf8!sI'E!sI2@!w&$f@!t+'8q!#<u1fqO3S?pQ:H!#<`&g00B1S?qQ?pO1S?rQ?qQ:HO1S?sO3S?!#h1$HQ!#@n%HO1Q?!%5w%O1!s?$HQ!&}w'?qf1!sG$f!&}w+H!&}w&3S1!&}w7?uQ?pQ?r!#st%?rO2Q:HQ?s!s7'sO2O<fIO4Q?t!%7r2M!%7r$?v!s902O3S?wO!%7r3M!%7r&?x!s>46HO3S?yO2S?zQ8wQ?vQ?wQ?xQ?y!%6|EM!sp-!%7r-MO1O2S?{!%7rP!st/?{!%7r32O4Q?z!$wy/g03SRS?|!xW,tO3S?}O!%84&?qQ?}O1O2Q!sK-p!%as%?~!sN0~!$IW$!+O,B!$E//!&tN08IO3S@0!&tC28L!&va+8N!&NO%3!sf,9X!s/&!sa+!'@2/EO!&w24EQ5A!$FC&@!$|,$!tc2!tU5!'@~+N!s{/!tU>!u8,MQ5D!sX+!t?'!%6~;!s+6K!$q=-f6!s=&8P!s=/S@2!&v3-!s+%N!sH13!$r,0!$s&1;@!t53!sQ,!$rS~1!%8S'!$rS7!-1J$9p!&tW~!&tW05Z!t\,=JQ9h!tIN!%;IW!t>%!%+G'6!$LU_9h!&px/!srap!&ql0@4!$MIe5ZQ5gO3S@5!'HF/!saH]!sa&6!%Ro/!&kr+!$vY`Q!#4\4!&iP'2!#@y'f6O2S@7f3!#@j-!sM0@7!->+$!sC&!s@&f3!%=_,!s;&6!&i6$@8Q@8!#jv'f5Q2P!-\:&!s7$6!s7%5O!#xf4!s+5!$?+7!s+$!&gz%f0f=fKfJf<Q9!%>Y+fzO3S@9fBfPfQf^!#DN$;!#x|$i3Q7__sat1!#sp$Qi3R!s7&!$u5$R!s='S5cstr!#t-$Si3T!s5$!$?Z$T!sr$!$uY%i3U2E!s>%U!#tk$i3V2H!t,%Vi3W3H1!sl%Wi3X2!sx&Xi3Y2q!s2%Yi3Z3H1!#x@$Zi3[3H1!$@Y$[i3\3H1!$@l$\!sk']3H1!t?%]i3^2!tc&^!tc$hi3_2H9!s8$_i3`2H8!s2$`i3a2H!&cc$a!ti'b2H!uk%!#{y$N!s+$g!s8$!$B;AO4!#@V$3Ef0O1Q?2g03T5Q?8Q?;f0O3i3c2N!#Rc$c!#{b'!$?5:1qQ>{Q1DQ>z!#qH5!yl$!'9C$!#E3-1jO3S@!'Iq&[Q@!+A9%@!,nN%O!ta$Op+025!#xN%!s'$!%Xm$!#xN'4!#xN/5p!'tT%@!&/y&!$z'$@=O!#xQ,0O1O1S@>O3fVfUfW!|o$!&/`$!&,|%!%X$$fX!&#x$@?!tB%2S@@!tB%!%>f$7!s=&!&&J'7Q@?!&-+61E!%@S$!sL%8Q1ZfY!}{$\Q;lO2O2S@AO2S@B!#E3%WQ!%Z5$@@Q!%Yn'1Zp!&d;$!#l=0e!se%CO2S@D!%Z8/@Af!%Yq11q!xO%Q!%De6fYO3S@E!#vt/nO3S@F!%DE$1[Q?Y!tL/!%=4$O2Q1[Q7[!tf3f!tf%!$s]%!tT$f!#_O'HQ@EQ@FO3S@HO1!%[Y%!%DG$!ti'f0!%Gk&OQ8`!t4&_Q?>!s~%I!%[<03l!sh%O2!uI0ZO3S@J!uI0oO3S@KO2S@Lg03V:!t?&@L!%[h/HQ2!s]020O3S@MO3!-qJ&!u@-JQ@KO3S@NO!%[|'{Q2JQ@MO2S@O!%[a0VU!sW&2f0O4!$G}%!|p$Q1DQ@H!|N,!#Zm&7[!|1%7\Q?Y!w8'DQ@N!sQ-!#ZI%7^!|\+!+-s%S@PQ?Z!sZ%!xb'@OQ!v]+!#{>%HQ2a!ue01O3S@QO3!t2-^!}x422O3S@!$P_+@R!#Pl%!%_{$3fQ1!+2c/23O3S@S!s6$!z?,f0!sJ04O3S@T!z1+2i!z10!-G\%S@UQ1!%Mv0!s^$V!zD3!|k&WO2S@XO2S@Y!yN/KQ!%bk3!z8%!sM1iQ<aQ<bf0Q@UQ@X!#QM,gQ@T!#fz'?qQ2gO1S@ZQ?qQ@TO1S@[O3S@\!#Q;??u!sn$!,?w&@ZO2Q@TQ@[!s7'[O2O<f2O4Q@\!#PO2!-]9$S@]!s90!w^$^!#PO4;!#PO&@_!s>46HO3S@`O2S@aQ8wQ@]Q@^Q@_Q@`!#OYE;!sp-!#PO-;!#6|$b!#POP!st/@b!'QW3`O4Q@a!#PO%<O!%a@0!,{c$@c!#P7-fbO3S@d!#P4-@d!#P\68O3S@e!sN0!$s5%!&\b09O3S@fQ2Pf~!'R_=:!#Y4%!#Z~'!$tJ'!#^A+!s^%!#^k'!$tG6N!sS&!#BN0!'RS0!tm,fhO3S@g!$v/%!su03C!t]196!s9'!#_>+3!+&7$!#_-&3!'Mg'3F!#^~0!s@$!%Ef13!-Qx$Q3F!s\'!$r[$!,~^%S@heQ@h!#eN+SO!#eN8T!#eN7T!u~+!v:,!s:'S@i!#eK6!sE%!tt2@i!tt%@i!tt1!sY%U!sx+jeQ@jQ96!'X9$!tt/8{!tm0!'X3%O2Q8|!tT1!s@$!tM+8}Q1WQ8|!tE2!yH-F!$up&@keQ@k!'QW'<!'Pz/@lQ9Kf=!'Pn$@m!,$16!%eS1!'L|';O3!#Ws+<pO!'o|+!#Vt0!'OK-!t_%n!$vm%!s?$@n!%fC%!t27A!t2+!s:+9XO3Q5@!t=+!#VtLN!'M_2!s2+!&<G2!$RVO8RQ>i!#QHD!#PhV!#PZ%^!#PZHh!#PL1!$yMfS!#SvJ!$j=+!%i2c^!'rR-!%hq$O!,'Zk<S!#QG+!}T%!$:8$!s7$!|@'o!%\,&W!,=p&@pQ6!&>n+f4Q<XO2!#Qz$!'<x%!%iB9!#QyI!%iT']!$Ke$CQ<MfO!#70+vO3fNfHp!-#F%2;O9!ut$!$Kx$!$Kf$!#Nw$!%iX8frO3S@q!#A7/!%8n&<z!%i;+!#Ou%p!#Oo'!%I[eS!s+$!#S-/!s+$U!tx,@UQ@X!tT$O!%iy=e!w2$!#C423O3S@rQ?CO!#J=+eQ<{Q@SQ@SO2Q<}Q@S!$L8$df1O6i3d2P!#|k$d!#Qn%!$KQ01!$KQ2!#Ql%!sD'!$NP/!#Lm5!$$h'Q?5Q1[Q?9Q<?O2O4S@s!$+%6Q?6Q!$DF$@C!sM%t!%j_3!s`%!s4+t!%j_8@?Q@D!%j_-5p+01\!%j_0@@!%j_11E!#Qc'!&-m$6!#Pl%9p+027!#QK,9Q1ZfZQ;tO2O2S@u!#QU1@u!#M\-1>Q@BO2!#PN$!s}$!$n%-Q7s!#T9%5p!+I+%27O3Q@?O2Q!$mc/7!sK,Q@?O5O6i3e3Hk!$''$ei3f2!s2&fg03W6!sU/=Q@>fVfUp+01RfT!#Co%1!#Co11!#Bw&7YQ2Pfq!#@{1!$I#%S@vO2S@w!#B`-f~!#B]2!-1H$!#BZ5A!#BZHOQ2PfG!tP0c!sY'f2!#=?%x!+/OJ!'ea'!%{x+;O3S@y!#=Q+!+-QB!+,^D!+,1D!'Z2D!'W~D!+,=,!+$:b!s+$!%[y$uS@z!+$&;1EQ!,u+$[f4Q;MO2O3Q@pQ?oQ!+#%g@{!%m2&1k!%m2$@r!yC&EO!%[C&=p!#\u&|!sO%!zq%9!sG1;O2f7fafhfxf!sN$c!%m;/!#7;$!#7M?!%mA7!#^K'!s'$4O2S@}!tO&!,u}$@~!%mb+A0!%mb7@!'C;%A1!%mb$A!#U:'=!%mb$A3!%mbEA1QA3!$r2b@=!t\$!#Rj$=!%mb;!#Rw$>~Q1DQ>}!#be5VO3SA!%??$!#be/kO3SA5!#Wk'A!#ih$QA!+-F$A6O2SA7!#SR$!#;A'?qQ>|O1SA8Q?qQ7XO1SA9O3SA:O1SA;Q1DQA:Q!sb%<O2SA=Q8wQ>~QA7QA;QA<g03XcQ>}QA:!#UsB>|QA!%I:&A8O2Q7XQA9!s7'9O2O<SA>O3Q4_!sw$6!tI%QA>Q4aQA6O1O6O6f0O4QA=!#V>22!#V>$A?!s902O3SA@!#V>42!#V>&AA!s>46HO3SABO2SACQ8wQA?QA@QAAQAB!#UHE2!sp-!#V>-!zo%AD!#V>P!st/AD!#V>3WO4QAC!#9M%3!#9M13!#Un&@E!#U^/E!s>+K!s>0K!#9}'_Q2Pfu!#Uf=1!#Uf;C!#Uf6C!#:29E!#:2D!%v+-!#Ur-aO3SAEQ2PfM!tv0s!#Uj-!-cL&!#TC+y!#T<0y!#Qw&2{!#S{1y!#St42{!#Hb$2{!#RU8fdO3SA!#V/$SAGeQAG!#Uw+L!#Uw9M!#Uw7M!#Uw+?e!#Ue6M!#Ue6?!,uC%?e!to2!sY$!#Ys&SAHeQAHQ96!$8H+!tb'?g!t[0!$7s%O2Q?h!$9&1g!tM+?i!t5&!$7z&AIeQAI!#UH$@lQ9HQ@m!+#U-A!#UY-Q9KfBQ54O1!+#CU!$+X,!+#3&!+#$'!'~u'!'~j'!$+|'5;Q!'~Q:!'~6'!'}x'!'}j'!sn+!'}s+RO3SAJ!s=&@0Q!'}&8AK!t|&AK!%NG/AL!#V,7!%yH,!'|J$!s1%^!%xp-!$,?/!%x|,!'{t$!s1%a!sW3!$,G~X!v1$!%xt@!-h?$3Q!'z}~!'z}N2!ta-!'ziMQ!'yID!#EFD!'w_D!'w2f!'zL,!'p=1AMO!%{8~!%{85!&&hNzQ9{Q!'n>'3Q1[f!,np&=PO!$aC$1TQ1[f9f;!$'Z&!sR$!-j}&WQ!/HN%9}Q!'lr~!'lrMAN!%~0$;~Q99Q<x!#6y%!#8A&!+=j&Q8~Q2U!sF+!$f/'YO1O1!s=$!sU,6p!&Yt&G!%nn$?!%}_5M!sP1O!%}_%Jfufw!#H}&Ep!'j;&!sJ$!s^$R!%}V-!#Hs%!%}\$~!#I9,!#[<&!#I#1Jp!%tO$!tR&F!#>?$!%}V0!#[3v6i3g!'is$!$,B$!$+p$!#[I5i3h3PG!t?%hO4QA!,a]'@>O2SAO!%~9+!$&B$AP!%~9:!#Ki%fWO2SAQ!w}%@~!#A9$A0QA!%{e$B!'hb02MfNO1QA4O2SAR!s;$!#aN&0!si11[Q@~Q3{O2f0!sp+!-MS-!#Vp'1kO2SASQ!#y01c!#9|$TO2!t5/!tS&OO1Q?3O2SA!+A@%AV!'$x-!#F4%W!#Js+W!%I9$AU!tZ8Mf|O1QA5O2SAX!t=,!s{$Q!-Ny2p+0!-4t$SAYO2!t@1!$zN+AZ!t@6!#M7$A7!t-2!tR&}O1!$|e$!s~5[!s~,[!s~/f0!$2X$YLSA!&am$!#^U%!v}%!#[K$O2SA]!#H+-SA^!$mi5!&'~%O1SA_Q?5fPp+01TfZfLf0O:!wH,A^QA_O2Q3efP!|/$1TQ3cQA!/<`%q!|c38!y~$!uH+!/%|$A`!tP63!$o;'!t+$Q!t+'!v=%QO1Q7]O2QA`!t63MfRO1Q?ZO2SAa!zF%!vw-p!#\6%!$&|$!x71gO!#d-$!vI'!tj$b!w4,b!w4&a!w4&!uR2!#`z&!sf1c!uR64!uR1!&+8$!&p%$!sq%:p!,&9%A!#T]$!t7&!{:+7!t&%e!t&66!x$,f!t,%TO!#F%&P!z{%!t2-0O2Q?>O2SAgf^O6!uI,A!'7}&6!t9%h!t965!u=1S!u=4;!v5$!}k%!$uP$<!#}x/2O3SAi!uO/8!sj$!$~o+W!u@%j!&r+'^!u7,!t+$1!x55i!x5%SAkf_O6SAl!tJ&;Q@Q!uQ$k!vd/QAfO4SAm!u/0<!tl%2SAn!wF/!tx%?!$w8+!/$i$Ao!v;68!wN,p!v>%V!wN-!$yo,DO1Q@RO2SAqf{!wI/1[QAq!uS3j!zb0!/+c$ArQAj!t2%U!wJ-@|!w>,>Q@!yZ,@!,VW'!%5g$!u4,>w!$y=$!tt5EO1Q@rO2SAsf|O6SAt!t$&=Q@S!t|'s!v:4QApO4SAu!v|0>p!,4x%1!&]T%Q7e!#6X7m!x6%v!$ZF'Pfb!ta,FO1Q@VO2SAwf}O6SA!$Y?&>v!t\$w!u_$O3SAy!%S+2!-ST1f`O3O2SAz!#357!%$e-p!$@=$O2QAvO2SA!,+C&!$0%$A|O2SA}!#36&|!#`E%~QAzO2SB0O2SB1Q1qQ!sJ/4ZO2SB2!sJ&3O2SB4Q8wQA}QB0!s+$3g01`ZSB5QA}QA}Q3lp-0QA}O2O3!#a&A~QB2!#a&bA|!uA$!#]y$|!#a&0AzQAz!sB'zO2O<O6SB6Q8!#:r$~!--N%!#6B$B2!s5+SB7!u0D!yk&{!sC/!w4,!sk$8!sB/4ZO1SB9O!uggB!#`s&B8O!$yy&!s=$O3eQ3{QB9!uv%!-1+2!$8&%B7!$5#,@c!$3x27O3SB:Q2Pf|!#]8=8!#]8;J!#]86!&zB$!ss+?d!#p5@34Q2PfR!tN/3>!t9+!#p-=!#p14!-Lk+?!&l}&B;!#os1SB<!$,08K!$\J1=B!+T$-SB=!$\J4O!#U]E!$UJE!s+5^Q5lO3SB>!s7'!&l&-i!#Xa%8VO3SB!%|D$SB@Q5[Q=I!$Xcf=IQ5[Q!+rr'!sr`!'la%!+M<'BA!#SM+!$/m8!'jE99O6SBB!t;A!u{%!+t{+7!#s`i!#TI$u!#Sz<!#;p,1[f2f3O2SBCQ8`!$Wz$SBDQ4Z!$X?'f7Q60O2!%p[$f:!se,69f8O2SBE!%[p'3f4O2SBFO!$Xf:!#SbNu!#DY/MfaO1Q3CO2!#9c7PO1Q?g!#@c326O2O2SBG!#<M'!/4N$BH!#>6$a!#S2'D!$-}$6Q?g!sy-3C!tH&f8fGfs!$Yv&!#Q9,!#u1A!s2$4O4QB!$-f$2!#QG$!sn%f!s21!&#0+!#H}&RO1Q7VO2QAc!#@,'!#FY'3uQAe!#Ex,!#Ea+3}QAhO2QAlQ!#C#'!#Bp-2MfVO!-i+&V!%2N%Ao!#BD,!#B2/2MfU!sU+U!sU'rO2QAtQAuQAxQ!#>i$B1QB4QB6!#7k%;!#nT1;!#6h$!#7z06O3SBIQ2Pf{!#7z1B:!#7m9I!#7m6I!#7m0!#n#'KO!$%3F33Q2PfQ!#7|/7!#7|I!#7H:!s+$B=!$=R18P!#73oZQ9hO3SBJQ5[QB?!#5Zf!$fK$9h!srJ!#5yD!u>F8!$go%BK!u>1BB!#5l~!#5l4f0f6O2QBD!#Qt&f!#3u$f7!#5W&!{z&B!,p>%BE!00{$!#5Dp!#50-OO1Q?f!#5045!#L@/!#vf%!#7-$Q2Mf`O1Q@g!sH%!}o$`O1!#5C'C!#5C$5Q?f!t4-@g!s_&f:fPfr!#5CT!#5=P!%a`8!sL$Qp!$[X+?4Q!%WM$?:!#KR2QO1Q?YO2SBL!#8c7@O1!$\$$@G!#Y11BM!xO'QBM!#WE$BL!#WE%!$\C'2QQ7_!sN+7_!#em%O!vs$7`Q!$[x$1HQ1!%CG:f0!%C;%<!%C;,UO2SBN!$Yt&fPQ@Qf!'$U%!%D59@Q!%WT/3t!'IH%!sT9Ai!tC1!sL'!t,+f0!tX&VO2SBO!tX&Q!s='!#Sc$2SBP!vb%!th0BPQBNO!%F20!s['EO2SBQ!t7/!/;Q&XO2SBR!$_0-!x/%YO1QA!s]$S!x/8HO1QBI!{b41n!{b0!$X<$B!&,C+B!&,C%BS!#8F+f!-'s/BQQBO!u=1?E!t{&WO2SBUO3Q!,e$$!sC$2F!ue,;!w1$F!,e$%1H!,e$1N0!#M+$r!v7,GO2QBR!,d{&!s:&fX!tN%!s5%HfY!$bg&!s7%IfZ!&>B$2Ff[!tN$!vY1\O1QAFO2SBV!vY4!|F$@!#3:51!vV0?!vV%!#f`+B!#f`%BVO!#eF&NQ7`!t`&JQ!/@t5p!/>A&LO!%KO0D!/a7,1O1Q!/a&&TQ!/`Y'2O1O1SBXO!$j1&!/M6$3O!/O>'BY!sW$e!0S#$!sr$4!#5-+!v025!#DN%SBZ!v055!#DN&!#D94!#g>+B!#g>%BZ!yN&12ji3i3NK!'ok$i!s9$!%Ol$!%Of%i3j3r!,sD$3j!v<8JO2SB\QB\!v?2Cfd!v?'!vc%!x>%!#u6&!#?y$O!#re,!/LF'!vJ,p!$+>&!/T6%!%YX&NO!#\q,NO1Q3<!vP+!$59&C!/:P02!07]$!vs2p!#G-'O2SB]!#;:%!%[}+BH!vP&!&0G$+01h!sx,D!&l74?!zP3!-gg$B^O2SB_!&lL2J!&dk$[Q7~!s^38!s^%!,AW$!#_8$KQ!,QJ/!&la,G!vV%7Q8BO1!&lf9Jp+02M!&h,/Mf!&lfB!,WS&f!&ge+Nf!&lfGLp+02O!s`&;!+4]'!wE6!/<?-fpO3O2SB!#kf8WO1Q8{O2Q:!,_0+K!{J%!#kT+B!#kT%Ba!{J'!&6bCBc!w\0IQB!/w@%7|QB^O2O3SB!+P2&!$s70@O!%_<,J!xr&@Q!w}$!tp'FO!#dy/!#g/'E!#jD'4SBe!&m48BQ:;!#{E$!,]z&!x,-L!wP/SBf!&m48CQ:?!si%!xp0!+b:%!si1!x>8Q:Dp!xy31!xy4MSBh!&:9/!&l^9!/;R$Bi!&l^IQf!&l^1!077%!sE'!tU'!&l^4QQ<|!wb,Q!'?e$!&lG'!wU5L!wU,!zc6Z!zc/s!zc%j!zc8ZO1Q<\O!'|<$!&lP+Bk!z`,!&h{$QBj!z`+!&<{6B!+>h5;o!&lPDBi!&lP/!'eU$Bm!vR+P!xg'!te$n!vU2PQ!+c//!y[&FQ!#4M1!'A$%O2SBo!&l@$!vp+;rO2O1SBp!&lP4!v@%YO1Q@qO2SB!/{k%Br!vc3YO1Q<xO2!'Fz$B!+UX$SBtO2SBu!ve't!#je$BvQB!st$wO2SBx!t?&!sz%Bs!&Y3$ByO2SBz!s`'y!#j{%{!s`&|!&3;$BuQBwQBzQB|!#hS@BrQB!%IB&BrO2SB}QBt!s~$!#h0`BsQB!%J2&BsO2SB~!&k4-C0!&4LBBvQB{!tTd!uA$C0!#l?-BqQBq!th'qO2SC1O<O6!%N<5rO3SC2Q<|O!${z,C2O1SC3Q?qQ<|O1SC4O3SC5!$M,BC2QC3!tD&C3O2Q<|QC!/?J&C4O2O<fGO4SC6QC5!$x[/sO3SC7O1SC8!vG$U!tT$!#{f$C9!$xa2IO3SC:O1SC;!sT-:!sT%<Q!'lR&!#>l$3SC=!'?f8!$HT-yO3Q2PfeO3SC>!#ZV/@!+-E1C?Q96!s<'SC@!%`&5{O3SC!/c#$!$EW&C!-Hn$O2Q2U!s3'SCBO!$Eb'SCCQ9;!sA%!&kL$C!0OM+QC!'i6$QC!+XM&SCE!$I'2|!$tW&CFeSCGQCF!$I'+!'@P'CH!$I-2eO!$I-6!&px&O!$x#,!&q4'CI!u-/J!$IC+!sH%!u5&K!u5-I!u5&I!u5+L!$II/f!t%+MeSCNQCMQ96Q!'@r&CO!%[k8VO3SCP!w-1P!w-/!s3%SCQ!t~/R!w-$P!tw,S!tw-Q!tw&Q!tw+T!tw&!+}z%SCUeSCVQCU!$J6+KQ!$x@7!s%+!$IY2!$HN&!$H@-!$H`%L!#q1%!$IC:W!sj3!,Gp'!%P1+yQ9Z!$I55!%Ry;9QO3SC!,Hi4!$cy'M!%RG7!tc,!$Kg&!sj5!,I</!$yp&8L!tl/!$yu7SCX!#snC!&rE%8Q8P!'E%6!#t5&!'EN,!,H</!'E-0=D!sC08!$K70SCY!%QY~1@Q5^!%O{,G!%QF0SCZ!$J{~1!%S#0!,HP'6GO2SC[!tW0\!$HwCl!#f`Z!$}4P!'WM,C]!#h-_C[!%Q;0C^!#wYf!'|;'C_!suC!%RT,!t?;q!#iJ_!#i<$!#{o5Z!+?m$5uO3SC`!&yL$Ca!wMI!sh$Ca!&KJ'!#y-3!$mpk!$NY%Q!#6\:!%R{'!'%-+f8O2SCb!%S,-SCc!sP2Cb!0eg$!sF'!'Dt&@o!0em$TQ63f3!#8S$!'vg%f8!%SW$CfQ!'jl&f9!s9&g!%ij+9O2Q1Wf9!&W1&Ch!#G~-f7!tm%!0I#%Cj!#Gu'f7!-hU&!%#B'!0<w&Ck!#GA$Cl!#K_'Cl!#k#$CiO!#z~:!$Ozgf0!%no2\O3SC!%mw%99!/X0&Q4rQ2UQ!s?&p+02TQCm!sD$Mp!-W8$f6f<f[fkp!-o:&Z!#O2$?SCnpB!%&e9!#KY4jO!-PM0DO3O2SCo!vo&pQ!#Kf1jO1Q<vO!#b^3P!v{'q!v{&r!v{,r!v{&oO2!$OM~!$O1-UO4QBx!&R69J!#ZG$!-[_$!&R6HG!w<$fmflfkfgff!&}u8D!&}u-B_QBcQBdQBeQBfQBgQ!#U~+2Q!#RB:2!&}uABi!sd$mO3Q!#Qx;Bo!&}u$!#Q?0!#O~'6?O2SCsO2SCt!wi's!#P`$Cu!#LQ%vO2SCw!s`4HO2SCxO2SC!,#0&Cx!#P`$Cz!s`&{!#P`$CtQCvQCyQC{!#P`FB}QCs!ss$!#PUfB~!&~3-C|!#PJBCuQCz!tIc!u6%C|!#PJ4!#P?%!#Ni$C8QC9QC;QC<Q!#Md:C>QC?QC@QCCQCDQCEQ!#KJ$CHQCJQCKQCLQ!#IP$COQCRQCSQCTQ!#GpQ!#DE,!#BqD!#AmD!#@^D!#?CD!#>nD!#>A~!#>AUC`!'$c$C}!#>$N}!#>$~!#>$ICcQCdQCeQ!#<n$CgQ!#<H'!#<4$Ck!~M&!$\`+C~!#;l~!#;l+Q!#:`C!#:6$Cq!tq%D0!tq+D0!#9b~!#9b<Cw!#9b~!#9b+!$&8:!&=`&3i!s2$!&=`$!&=Z%f[f1f5fSfKfCfAO;p+01J!&b%X1!&b%&!$#^4BUO3QB!%a5%!s`$QQBO!&`z,!#}4$U!&`z1o!s+'!%@Hh!#@n&A!%_R%!#@I$AXQAT!#nU'!$LX$D1!yK,!-1\$QAR!yK$QASftO6Q@<fYO6!#g6%5fVO2fFO6QAOQAP!%&H$FfVfUfTO3O<O!$h%$!u9%F!%m%/0!%m%4!uk$ji3k2_!&@z$!',u$i!&@V,!uh%!uq2!s+$k!&h4B!xq%!sLHm!sLHn!sLHo!sLG3j!sL712R!sL$212r!v@$!vl%!|/$!&g5%s!s+$qQ6_eQ3vQ6`Q6aQ1=g03[6SD!$P`$;QD2O!&Mv&D2Q1GQ1!1X:&D2O4Q!1XK-D2O4f1g03\FQ!/Hz+D!$jo$3g03]Xp+0!/IS'Op!'n[&Q!%pk&1P!%pk-!/Eu$!+b6'1!1&,/p!#}|'3f2f1f3g03_D!s\$!s6$mf0!/>OT3!&O`&1R!%J%$!/8Z5R!&c'+f0!&c$,DQ2[Q1DQ7!#`@'[Q7RQ1cQ16O1SD3O!/8S6RQ!s?$!$vM$DQ2\Q2_O2SD!15i&!s$$!wo$!/>OU4!uE+S!uE<S!#P^$!uE,T!uE1??!uE-TQ!u=:T!u=-!u27g03`mSD5!t@$!xZ&R!xZ0S!xw%!xZ'!'o,$D6!x]/!+hi$D7O3!&`%$!/>#'!/@r$!/@B$!wK&!//x,70!u+;0!u+<!w#J7!w#+V!w#%!/<l5V!,k9$[!$1S&?!/5g'2l!ts'U!s<$!u%,?@!u%&!/<e2!s?'!yF+mQ!0u3&!u/&!w&%W!w&&V!w&0Wp+01UO2SD8!w,&S!w,%9!w,/R!|d&8f7!/<f27:!/<>7Y!1Lq$[Q!/<>2:O3SD:!uf+t!uf,D!/nx/D:!uf&!/<D2!s?'!uf+uQ!0sS&!wo1!tY'Z!-Hj$!$46'!tY+;O3SD!/@z'2|!tY-!/A$/D;!tY&!/<Q2!s?'!tY+}Q!0r1&!w?-[!w?&Z!w?0[!vD$!{C+W!#4w2!$O~$3!&br$!&r9'!/>d'7O1Q!/>W+38!u2,!uU+>O3SD!0F?/D<!t~%!/<<3!s?'!u?'39Q!0pa&!vp'3!~S+UQ7!zX07!z?&!/<?4!zX23@Q!0o5&!v;+_!v;&^!v;0_p+01]O2SD=!v>&[!zT%>!vA/Z!vA&@f?!vA'!$:a$;!$7:%!v36BO3SD!/Aw/D?!u5&!/<B2!s?'!u5+GQ!0n-&!sP%!/==-7D!sl&!/<E3D!sl2LQ!0l`&!uy&c!uy&b!uy0cp+01a!y6+_!y63^!us&DfC!/?2,7G!uQ/!ul+FO3SD!wm'Q!u^3!wm3PQ!0kI&!uV-H!sd&V!uV3H!sd2UQ!0j3$!uT&g!uT&f!uT0gp!&+e$!uT&c!uT3b!uT&HfG!/>n,7I!}?&RQ2S!1Ks%!t\1!uh+JO3!tf2YQ!0iC$g03bUSDA!%0|%fEf9O!$#1&3e!0h_$!0i:$3g03cop!/=D'!u5,!s6$i!u5+g!z[%!+H&+1f!#:6$CfLfK!$Z,$!#\J$!zK%!s[,!$Z,11b!#}m$g!$j~<1cO3SD!%ui&!#J$$!%\A%tO!$Z71ftO!$Z44fvO!$Z1C!&K3$@zQ!%Vh,`!-Vk31hO3SDEQ2MfyO!%4Y&!$?l$!$?s$`!ua&n!sD020O2f6fVf]fmfqp+01X!+E/a!w^+l!wn$!w^+h!w^%F!%Vi+DG!%Vi7D!+EM%DH!%Vi$DI!s?,4ZO2SDJ!%ViEDHQDJ!#]xbDB!t\$lQ1@QDB!%ViA1!#dC%1g!%SJ$DK!s902O3SDLO!%SJ2!zI$44O3SDM!s>46HO3SDNO2SDOQ8wQDKQDLQDMQDN!%RTD1g!sp-!%SJ,!|0'P!%SJO!st0DP!%SJ3LO4QDO!|m&h!|m2h!|m'!|:$fh!|`>d!$t`7fu!|]4u!|]7w!|]E!+Io3fz!t&'!$-[,f{!$-X3!s9$2!$-U,!s7+SD!$+R,!$-O$!sB&!%Pi1DQO2SDRQ1WQD!$+S&!$-I'f|!su+SeQDSQ96!'4Y'!th+7!&k<07!&k<'@v!tQ1!s@$!tM+@wQ1WQ@v!tB1!/@L&DTeQDT!+I=o!%NT,!+G=D!+EvD!+DT,!%HB~!%HB8Q!%EJ&!x3$p!$Yj$Q99QB!&x\%?`Q?aQ2U!s7+!$Q^'HO1O1!s=$M!s5&!#6z%!$l^%2!st$!%EE5<!sP1>!+C~'dfffgfkfsfwp!0yY&!-gm$!+CoUAc!%D|2!+CTtDI!%DA&DCO2SDU!%DA'!#=/&V!%DA%!%A2&FO!#J6,LO3O2SD!&Gy$!#^'%f0Q1cQ9oO1SDXO2QDFO!#]p'F!$H~41!'&V%O1SDYO2SDZf!%D12!'b;62Mf!%1,-fM!tX%[Q!tB0DGQD[!st+!#8A$!#Q8,!&}|-p!/]G$O3SD\!$db&I!t',SD]!s3$!#R5:!$do&1m!$do,HO2SD^O!$do&C!t;0bO3SD_!/EO'!#S38D_!s}&l!s}-GO2SD`!$e1?!t7/c!#Sn'm!$e>BIO2SD!/K@+!s='tO2SDbfp!ty1DbQD!/GN&!$\:-fuO2SDc!t-/!s@'KO2SDd!&'Q,!#S$0DcQDa!sx7vO2!s0&JO2SDe!$czGfx!$cw@fwO2QD!/Iq'2FfwfK!tL%2FfxfL!$cn+fyfM!$ck'NQ2F!u7$012N!$[{-1!&F</!yg%2O2SDfO2SDg!$[{24!$T0$!$Na&4p!#Bp%!sj2b!sj%hO!$\/+5Q7X!s_,5!$\/,!$__%7QAO!$\/;!%~F&f!$W$+7!$UW,g!wc%!$YX7!u603QDg!u7/3p!#Ia%Df!tz-4Q>y!u[-!vH&jQ!uG$!u,'0O!$Tz7!+TH$!$Tz&!$YN51lQAY!+Mn%p!$}:$!uL-6!uL0!x'%Q!$gB2!|F1?6!$nQ%7!#a&,!uj-!$lC&!#41%1!$qn%O3Q1TQ@PQBXO2QBYQ2uQ!1K_-6O!%#|&!%HL%SDi!-Do1DjQ!$gh$7O!$gh&7!%@N%O2!{x58O2SDk!s3&Z!tP$9wi3l3Hrb!w~$l!s+$Gi3m3RBC!s3$mi3n4RBA!'En$ni3o3RB0!s3$oi3p2NK!s2$p!s+$!-60$!s8%Li3q2rapB013q!v\?0!/`]5!/`,%!vc-7!#4:$!vc'RO1Q7Z!vc'7\Q3|O!$k/0TO!$g`+!161&!%FG$1!#R,'!%+X%P!#R#'TQ4@!15%2!0Hb-!%Ci%@r!w#9YO2SDlQDlO3fN!tY,Z!tY&g03e]Q9wf6!#MF&mi3r3HeqpB213r!vJ$!,cW$!&4v$m!s+$n!s+$!#sf$p!s+$!'2u$!'2o%f}f4fyfufmfefa!'27%8O?!sD$!#w@31p+01XfWfVfUO9fz!'YFa!#8c4De!&;|/012QQDa!#vC2De!#vC03l!s+'013EQ2WQD\O1SDneQDnQA\!}n%D_QDFQDYQD]fGp+01IfOfC!%V;,DZQ3efGO!#uo+!#>2&!|W$!0?k$!#>%$O!$pq,7J!%P+,K!%Q3+H!xp+`Q7JO!$qK3!/lN/O!#?4$o!#?4$!#S;'np!/c2%!{%%j!xg%p!to+Dp!#w`$DoO!%UW-Dp!#515i!#51'!tm$!%24%!%KL3J!te/P!te%q!te2o!|^&SDr!th&k!th%sO2SD!$5k&D!$5k%DuQDqO2SDvO2SDwQ1qQ!sJ/!#Ts$x!sJ&yO2SDzQ8wQDtQDv!s+$yQB5!s/$t!%K/%Dt!}s$!#UH@uQD!$5ecDs!u<$!#UH$s!#UH0DqQD!$]n&Dq!%K/%D{!%K/%DuQ3efJ!xr'Dx!s5+SD|!u0D!wT%Dr!sC/!w/,!sk$}Q!%JwfDsQD}!u;'}!#56'!s=$!%Jw4J!%Jw$JO!0zL,!/KX$<f0O4QD|!#UH%lO!#UH0lO!#_75gO3SD~Q2Pfl!#UX1DE!#UK6yO!#UK2y!s}%qQDR!#^n@!&;^HLQB;O!/BeBM!$U378P!$U3/6!$U30!'#DM!$5UDB>!%I_$E0Q5[Q9e!%:7f9eQ8U!$P8+!srC!/C~ee!-m|+SE1!$9GB8\!sxA!v&%!$8\5!&>Jd!#X19TQ1[QBC!%ID$5!|G'f6f!yI$aQ8a!%II-8b!%I?'4f5O2SE2O!$8Q@!&>nIf!%I?0RO1Q?9O2!#7V$A^O!%fL&Q!&Em&7p!&4C%A]Q?9!sZ&f7f<fBfb!%:6/!#fjA!#=~$O4QD!$7a$!%H/+3bQDp!#9R$DwQDzQD{!~u&k!~u2k!~u7f!#k-$k!~r3~!~r7x!~r4xO!#a?5!#`b&!#jvB!x[9!%E]?@2!&\1=!sI&3!~cn!%Ef%>!~Ug!$Yr%]!+/=%D!%3O$!%EyN!}qE!tOF8!tO+X!tO'!uV,8\!%E~k!~&?f0!}|$BC!#B:&f2!v-$f6O2Q@p!#A\+BF!|k%67O2f9O2!}th@~!%E7-Q!%y5%O2Q7]Q!%vy%!}p%2O1Q@}Q?3!sN&f7f=faO:!}nM!}h3!%DZ@213!+<B,DW!#^+%!+XI%DHQDWO2O2eQDUQDV!$>+&1kfLO2f>O6fwfLfKfJO3O:i3s3LR!$Dp$spB013ki3t3Sb!'V?$t!$=SBi3u3Sb!s3$3u!$;rBi3v2Kb!sR$v!sREw2C!sR%w!$<rG!$>ZCi3x2r!sx%x!$=FBO7i3y2H!sT%yi3z2gh!s2$!#hP$iQ6`e!#RS%!#Rg;f1Q2K!$<t&!-Q%$lg03f<Q6kQ6k!#}~%Q!#}~/Rp+01P!#Jz'NO!#}~1!1GI%f3!0}f%3gig03i;Q6k!$bi$Q!#}?+2f0!#}?-!sn$Mf2!#}?%jOQ6j!tA$QD6QD7f4f3!#8`%!,Xw1!$8W$!#8`2J!#8`$O!#s-=KO3SE!#s17\!#8p3!-&w6f^O!#|hWH!#|h4PO3SE4Q!%_=%!w2%Z!w2&!sY%!ua%V!sD1XO2f6f>fEfUfYp+01@!#|hjT!wA$!xW+!-i`$E5!#|h+E6!#|h8!,-e$SE7!#|h$E8!s?,4ZO2SE9!#|hEE7QE9!#Kmc6!t\$!#Km$6!#|hJ!,-m$SE:!s902O3SE;O!#|h3O!#|h&E<!s>46HO3SE=O2SE>Q8wQE:QE;QE<QE=!#{rEO!sp-!#|h-!$A+$E?!#|hP!st/E?!#|h/fsO4QE>!|j&P!|j2P!|j'!|7$fP!|]>L!#|e8]!|Z4!,s&6f_O!#|eU!,GS6f!,GP4f!,GM2!s7+SE@!#|e3!,GG7E@O2SEAQ1WQE!'Zj'!#|e'!%,u'EBeQEB!'`y11T!v8&!%+471UO3SE!/PC0E!/PC-!s3&SE!/PC1E!/PC5E!/PC%E!/PC<1VO3SE!/PC%EFeQEF!#}Mz!#Fw4!s+%9a!/Ju=!/JV/!&M$29^!&Ln~!&Ln79i!&LV~!&LVN7tO2SEG!&LT;!$$e~!$$eJVO!,F;21^O3SE!'-,&!}E$!,F80!s50E!'{C/!,F2$EH!sL+6p+01h!s|%2!t>$!$%/4!%8;$!sP,f!$%/'LfNfOfSf[f_fgp!$VY&i!$%+U7C!$%+~!$%+$E8!$%+'7O2SEI!$%++!$RE$EJ!&FG72vQE5O2SEKQ1TQE6Q!2BF&!$#G0f4!#|n/IO3O3SEL!#xy/JQ!#x51BO2O2SEMO2SEN!#xy11U!#xy/!x~%KO!#xy3!&YB$EO!#v}+1!-zi/1LO!%Q]+1!,Cr,1!&>`$!#ht4Q!$&{'EP!#yE8!t[%!,D6/1X!#yEU1TQEN!u[/T!vE$O2QEM!uF-!-y?/1K!uF/!-0p%1KQ!ux$!uQ'Q!uQ176!uE%Q!#yI:M!vt3EO!#[d$!tb'!,B9/1W!#y[21!$&\0MO3SER!s6$!$+jCXO1O6QDk!#ws%{3Hr!%_v${i3|3ri!$ee$|!sp=QER!sq&W!#w$,!'bg$!$+[HN!$+['X!$+[B9O2SES!$+[3_O2SETf[!$+[0ET!uN%1!#vf2`O2SEU!t-/!s@';O2SEV!$+[;EUQES!sx7aO!$+[&:O2SEW!$+[Hc!$+[AbO2QEV!$+[,bf;!$+['cf<!$+[,df=!$+['>!$+[2!s:'!x2=!wU/U!wU+_!$#w71`p!#8i%1!$#w'EE!#|:&1!0Wz0W!#Ac&!$$40!$#`9!s`/\!+?E,!#xD&kQD`!wc'13{!s+$G!s+$m!s+$n!s+$op!$#99!{1$q!u}JT!u}+^!{>->!$#@2!$Wt$U!v++?O1QEC!v+-!#B{%!$TH$3T!$#4+BO1O!$#40!&q[+UO3Q3Z!vB&E!vB+E!vB2[!vB5!tu%FO2SEXQEXO3fEQ3^QDmp!#~b+{!s+$!#~bNef1faf]fUfMfIfEfDfCf5O?fe!#~>s!|J$!#~>1ES!#~>2EW!#~>1!uI%{f8f3f6!-8Z$!$$K31Rfxf8f7f6!$y:%EQ2WQELO1SEYeQEY!#~g%T!xv0JO3QE5!#:F5O!#:F+Zf5f4fpf7f3!&VI0E5QEZ!#kI$4!x]$EKO!#~w-5QE!y,$e!2V8$!x_$0Q75!sK+Di!#<',!zU%!#<-/SE[O2SE\!t>'!%ps%!$1v$O!#~P-E[QE!zF$e!sA%!/4:0!}6&RQ2S!37s%2QD9O2SE]!sI&D!2+^$SE^!sT&O2SE_O2SE`Q1qQ!sN/!#Uq$a!sN-bO2SEcQ8wQE]QE_!s+$bQB5!s/$]!#}j%E]!#}jDE^QE!-v'cD9!uD$!#VJ$9!#VJ0!v$'!s,%!#TZ%!u>&O<O6SEd!#}v%E^!#4o%!w~%Ea!s5+SEe!u<D!#}v%8!#}v4S!#}v%Ef!#}vh9QEf!u?&Ef!#3x'!s=$!#}v4!uk$e!ur-!uJ'!#}v%Ee!#VY%T!#VY1TO!#`E5OO3SE!'U@7E!,Gg&!#V\/!-:'&!sN'!s8$!#V\$EA!#qnS!#qk9;@!#}?/!%TA35!#r&0!s=%!%TM%5!0A=%!#qxa!#zK$EG!#qxfEG!#}OO!#|XE!&G[87!/izB!uK%!'y^3!#Qx]!#qd7TQ1[Q6!%3k$!$zi$EQ1@f5!#|e$W!32e'qf!#c3&E!&6z$!#i%$!#qcW!#q]+!#=x%3OO2QD>!#6M$?!#36$f!#Qi'[O1QD=!sR&f7f<fJ!'Mo/!#|FJE`!#|F-E\Q4MQE`QEcQEd!}=&S!}=2S!}=7N!#j\$S!}:3g!}:7`!}:4`O!#`p5!#`;&!#|>R!-2285M!'X|J!#Yd?]!#y//SEh!{RCEh!/+k%!zdX!z^5T!#y>$1!#y>'!vS$60QBF!$+S$!z1F!$'X06p!13a&\O2SEi!xV&Z!wZ%Z!#>&$>O!#S]+ZO1QEi!#=a%>O1!z[%>O1f7!-?f;!#xs8!z=0!#w;,!#xsC2M!&3-$!tQ$!&oZ%!#k{$1TQE7!sF&O2O2eQEIQEJO6f^f4f3!+fQ$O:i3}3LR'!s~$}!#CT%!,=0${i3~2!0qx$3~!s+$|Q6ae!'/p&!+z2%:!s+$;!2Uf+Jp!&|7&LO!%3A&KQ25Q3zO1Q6TO3!#[@%!&AR%G!sa,Hp!2V+&J!sa+I!#vE/!t'$!&|C'1!-pY$!#vE,!&&K$!t0%!#H@+!%9_F3o!sLHp!sLHH!#zwGI!sLHJ!sLHK!sLHL!sLHq!#|3Bi402SHpB0140i412GR!s2$1!$#:C422A!sR%2!sRE32GL!sR$3!sRE42CX!sR$4!sRE52WF!sR$5!sR?2!sR$64Hof!v4$4!0R6$!%Fk%i472Hv!s>$!|A%Mi482Hk!s8$8!s~21!w+72X!sLH0!wR21!wR/!sL+1!sLH2!sLCi492M!wf%9i4:1!uW%:!sC$Li4;1!v$%!#OM$!+^Z$Wi4<2st!s>$<i4=<CEIL_RANGE__pB214=o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#'cCp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001N!s4/nhg010:S10g010]S11g005ZS12Q!s%1g004>S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00?OS1;Q10Q11Q!sP%<O1S1=O1pB1000S1>Q1>g007BS1?g03l>O1g01hSS1@f3f2O2g00cLS1Ag011YS1Bf4O1Q!s5$5VS1Cf4f3O2!s7$2CYS1Df3!sF&2EDS1E!sF/FmS1F!s7%g02HWS1G!s4%!s$'g03mIS1Hf2!s>$3g03nVS1Ig00^JS1Jf5f4!s<$ocS1K!v`&f4O2Q1@f8f6O2!uM%!s+/f0Q1Bf6!tc$Q1Cf7f6!t^$Q1D!s<+E!s<-F!s2'G!s/%!s$'!se&8f7!se+7!se+!s<,F!s2'G!s/%!sc'Hf6!s7$3Q1IQ1Jf9f8O3Q!u;,8!u;%<f:!u;;Cf:f9!tJ+:!tJ+;f:!tJ+!s2&G!s/%!u/-Df;!sW+<f;!sW+!s2&G!s/%!ty':!s5$!ty'=f<!ty0<!ty%@f>!ty;Df=!t<+?f>!t<+!s2&G!s/%!tk+Ef@f?!sK+!s2&G!s/%!t_%>!s3$!t_'Af@!t_0@!t_%DfB!t_;EfBfA!t0+CfB!t0%!s/$!s=+DfC!s=%!s/&HfB!s1$!tE'EfD!tE0D!tE%HfF!tE;FfFfE!sz%GfF!sz%E!s1$!sz'HfG!sz0GO2fDQ1BfK!|T&0?5S1LQ!}S$P@S1Mg002fS1NQ1NO2O1S1Og0418S1PfLO1g00`lS1QO3!}Z%1;S1Rg02KiS1SQ1LQ1;Q1S!~B$m8S1TQ1RQ1Sg01mLS1UQ1Rg01n>S1Vg01oQS1WQ1SO4S1Xg020MS1Y!sW$VQ!s?+Zf1g02MXS1[fNO1O6g00FBS1\Q1Sf0O2S1]!tZ'YQS1^g00XjS1_g02NkS1`f1O1O2S1a!wK$LQ1Ng02S<S1bQ!sC%g003`S1cQ!#5c3Q18!#5^$dO1!s$'S1eO2Q1_O3S1f!v_%3DS1gQ!t@$QmS1h!t@%!t=$gg005=S1i!t:+2PXS1jQ!sL&1S1kO2g02WNS1l!#7X'O2S1mQ1Lg00CiS1ng00_WS1oQ1Q!so&Q1kO3g00GjS1pO!#58'S1q!y3%i201rpB1120i213rid!s3$!|B%RQ1S!s+'!ww+Q!wr'Q1XQ1Zf3Q1[fPO1O6Q!w2%!t,$rO3!sZ>2Q1[fQ!sZ-!u@$s!tx$YHS1t!sb$Rf5f3O3!w@$4cQ1gQ!v>%5O1Q!v9%5!v9%uO2S1vg02ZNS1wf3!vu%!sU'3!sU+!#:L%xO2Q1w!sc$2!|?'S1y!|B/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vQ$M!u^$NO2S1zg01khS1{!v#'{!v#&zQ1{Q1Ug01f5S1|g01m`!{4'Ng01nWS1}O4S1~g01o0!{O-NQ1}g01ooO6S20Q1{O4S21Q1YQ1|Q1~Q!s:+2!{s$0fS23!{s%!w-${!{n$24O3g01kNS25!wY$S!{X'!ws8g02M;S26!uO%f3O3S27!xb-]O3S28!{+%!{C%P;S29!sU/:O2S2;!sI'iQ2:Q!|+%!w\$0!w\$2<!{q&L!u]$b!sK,_!}m$Q!y'$g02S\S2=g02TmS2>f0!|:$V=S2?O3S2@O1S2!t5%wf0O1!xq&0O1Q2!#9~'!{g$2BO2pB0120!xq'i262a!{r%6i271a!s1$7Q1zg03[6S2C!vC&2C!x7+2CQ1U!wC,2CO4S2D!wW0!s:%Ef1g03\FS2F!wW,2C!wW%GO3Q!wR/!vm%2@!s+$!vV2cQ16O1S2HO2Q!vR%!vO-!s<$1_!~F'S2I!u[582gh!uP$8i291b!s1$9!#;J&@fMfKO2f0!s}$OQ1PfNO1Q!#7m%!~jD1!~6-]O3Q!#3l&!#3g$!#3`WS!st%!#3VET!sP%sO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W621Q22f1Q23!uH&24!wm2!t^<Q!|/%S!|/-JQ!z/5!z%%!y|+Q!yw:2DQ2Ef1Q2F!tW'!yF4JQ!xX5!xR%!xM1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-K!x0hR!x0:K!x0FQ1@fQfO!}U%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-L!x6hU!x6:L!x6H!w>PX!w>LY!w>|V!w>YX!w>-M!w>hV!w>:M!w>DQ1@fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-N!wDhY!wD:N!wDF!ubJZ!ubY\!ub-O!ubhZ!ub:O!ubBQ1@fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5BN!s%$gQ1if1!#Fv$PQ!#R&02Qg042L!#W%&\f2f1fDf0O6pB0000i2:1n!t1$:!s+$7!s{&!s^$3j!sW%O3!tK-:!uy'NQ1?g027:S2RO1g017=S2SQ1Jf^!t\$4S2T!tk&2g014VS2Ug01a@S2V!#T0$O2!t|3Wg045?!sj%`f_f3!t~$HfGf4f3Q2UQ2Vf2O1O1f0O3O:i2;2HB!u/$;i2<1H!s1$<i2=2cs!s2$=i2>1A!s1$>!u%%Q2RO1Q2TQ2WQ!t}%!t5$O4!#3f3=!s+$>g01THS2XQ1Bf^O!#bI&^f\O2S2Y!s5$Df\!s?&E!s?'Z!s5$F!s5'[Q1G!s2'!s'$]O2S2^O2S2_O2fWQ2XQ2YQ2_!{w$!te$]g018LS2`g019nS2a!z^$4!#Yf$;[S2b!sL$Q1iQ2`Q!#Y;0g006?S2!s:%!#TR$2!#Y@%S2e!s,%fO2S2gg01<gS2h!t'+Q!s~?Q!sy%2c!s/$!t#&iO1S2j!#ZF+O1S2kO2S2lg01>=S2m!u0/?RS2n!t0G!s+&!t3&oO1S2p!t3/O1S2qO2S2rg01@]S2s!u:-!t0B2cQ!ss5tO2S2ug01B6S2v!ss&!wR&!tz@j!sp3wO2S2xg01CMS2y!sp%!#S,&Q1Cf_f]O2fS!z>'Q2`Q2af`!wH1`Q2gQ2hfa!s=4lQ2m!s=-n!s=&rQ2s!s=6uQ2v!s=&!t>%`Q2xQ2y!s:%!te,!t/'a!tF&b!tF1a!tF&b!t/1a!tF&!s=5!tF$b!tF-a!tF&b!tF,Q1CfcfaO2f0!t5&c!tL&d!tL1d!tL&e!t51d!tL&!s=5!tL$e!tL-d!tL&e!tL/!t,'e!t,&f!sn1e!t,&!s=5!t,$f!t,-e!t,&f!t,'Q1Cfgfe!uQ-g!t3&h!st1h!t3&i!s=4!t3$i!t3-h!t3&i!t3,!sU'i!sl&j!sl1i!sl&j!sl-i!sl&!s:$!tw%kfi!tw%!s[$k!sr&l!sr1l!sr&m!sr-l!sr&m!sr'!sS'm!sS&n!sS-m!sS&!s:%1Cfofm!tE-o!sY&p!sY-p!sY&q!s:%X!s=,!|A$r!tp+b!s=&!yS$!s=$S2z!s@0!wB$!s@&{!tw,p!uc&!s@&|!s@0!t^$!s@&}!ta2!s=&~O2S30O2S31O2S32O2fD!tl,fAg01\WS33!#dl&!#6N<!#6Z/!s;-2dO1S34!#3k135O1S36!s2%7!sA18Q2Ug00K4S39Q!s%~!s%~!s%Yg00KSS3:!u}%;O1S3<O1S3=O1S3>!v='?O1S3@!vn3A!s71O1S3B!s95C!s95D!s95E!s93!s$SS3FO1S3GO2S3H!#A\0!y_&38Q2fO2S3I!sE1g01V_S3J!#DL,Nf0i2?1xpB012?!s9%!#j6$]jQ1g!#Dj$O1i2@1y!sJ$@!sP%S3KQ3HQ3Ig01^HS3L!sz'!s%/i!t-$!t%'!s19i!t?'0AWS3M!tJ%^nS3N!tX+_QS3OQ2PO4O2i2A1m!sb$!#C@$:S3PQ38!s%$MQ1NQ38O2Q3GQ2fg01`5S3Qg01I=S3R!tg,2UQ2U!t_:3R!so&2Uf0O1!#H3%?S3SQ3FQ2f!sD'fO2O<OB!w#/!s20!sM%!#FB03TO<p-0!ue%>US3Ug00HJS3VO1Q1?Q3VO1g00M<S3WQ1Nf!sZ$Xg00N8S3YQ1N!sE$NVS3Zg00O:S3[!s;'OeS3\g00PDS3]Q3]g00PdS3^g00nDS3_Q!sQ&Q3\Q!sG$Q!sB$QDS3`!sB;hS3a!tz%T@S3b!uF$!#w67!s%U!#4o+!s%1!sA>!s%0i!{o%c!s,%d!|15eO1!s$cS3fO2g00SYS3gg00S6S3h!u{$3O2S3iO4g00TcS3jO7g00UgS3k!vi7f3O6O7S3lg00A5S3mQ3]O1Q!w>9Q!w9'RSS3n!{7$b!{='S3o!s4&!z<$3S3pQ3gQ3iO4Q3jO7O8g00VK!s},^O2S3qg00Vmf0f2!zR$nQ1pO!#o-$ng00W_f0f2O2Q1pO3dg00XK!uY$_f1O3O4S3ri2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!|E$Ei2F4__p!s4%F!{b%Q1AQ1gQ3ff0O2!{J%s!s7$If1!#R&/E!s+$Ff0Q1g!|v1!zD~!s%&!yWgO2S3t!u//ftO3S3ui2G7__arith!vR$GO4!#7_,UQ2V!#@N&!zD$v!#Rj2e!#tO&`Q!sC6!#AB%zQ32g046YS3wQ1Jfofq!#A:-f=fYfXfEQ2gg01cdS3x!vu$5O1S3yQ2Ug0156S3zQ1:!#Am&2!uI%{g006dS3|Q3RQ3zQ3Rg01I\S3}Q3:Q3EO2S3~O2S40Q3R!ty'gQ3xQ!t#$!#6T$S4!#U93!#7v%42Q!t%&EQ42Q!#AT'3I!si+Q3EO1S43O2S44O2S45!#6g146!s[3!yI/2oO1S47O1S4!$+x$49O2S4:O2S4;!#<?1!#;s2!#;n+3KQ45Q4;Q!#;B^3P!tq$I!#:[&IO2Q44Q4:!s|93x!s|E!sJ$!sS$!sy%!sb+OQ3x!#=f%4!w4&!#<2%Q3y!s%$!sW%yO2S4<Q43Q49Q3QQ!#<$KS!wy$9!sn&49!#;h$S4=!#;m>!#;Y'Q3UQ!#;O-Q3XQ!#;;%Q3Z!#6&8lQ!#6LFQ!#6G%pg01dAS4>Q!#6U+!uc$?!s4&!u%$3S4@O3!#6W1Q3qQ3r!#5Y$!#5M$!#5D$!#5<$!#54/!#4{$4;!#4{8Q3u!~R+46!~$+gQ44!~E540g01J8S4AQ3EQ3!z_$BO6Q!}L$g01JWS4C!wf$:!}<%K3S4Dfsg01LDfs!|{+O2i2H1i!tu$HS4EQ3~O4O2g01MTS4F!sh&!s>'6!}j-{!#3e43O:Q2XQ2{Q31Q!#3b/!#M\&f9!#3b&l!}i-!#3P$m!#3P,4G!~H&!#30/lQ!~y=H!~y-H!~y,!#68%kO2S4I!vh$S4J!~q3K!sS&4IQ!~I%L!~IPJQ4L!~Ic4IQ4!~I'4!~I,!|/~!|/Q!s+%!#?K'kO2O3Q!{thL!{tFKe!xq-!{t8Q!{d,Q!{_1N3S4Mg01O!{]01!{X'N!{X&Q!{S,N!{S2lQ4G!{S=|Q30g047oS4O!{X-!#Ut&f5!{X'r!{R'=!#V7&2O1S4PQ!#;u,Q!#;p%CO2S4QO2S4R!{f-r!u6+!{j9S!sq'CQ4S!{j4qO2S4T!tS$CO1S4UO2S4V!{r3W!{r'TQ1cQ17O1S4XO2S4Y!{zPVQ4Y!{zdTQ4T!{z'TO2Q4UQ4X!#9nRC!sZ$!sk%XO2O<S4Z!|c~!|c^q!|c$!#9f%!w:$[!|nfY!|nFW!|n+rQ4U!|n6RQ4AQ3C!#9_%\!|y&=!|y'=!|y%PSS4]g01Qd!|y8^Q4Q!|y/=Q!s9'6!tM-P!|y=}Q2~Q!|t0!#_P&f1!|t'u!|t-v!|t,_!#9F&!|^/u!|^B`!|^-`!|^4tO2S4a!vN$S4b!|V3!$Fe&4a!x:&d!|NPbQ4d!|NdaQ4a!{a'a!|N+!{e~!{e`t!#9J$!{Zgd!{ZFc!{Z+u!{Z<!{O8Q!{J$S7!{J8e!{J5e!{J2uQ4_!{J8fD!#gJ+f0!z-4wO2S4f!{E$AO1S4gO2S4h!yl2!z3&fQ2HO2S4i!z3PhQ4i!z3dfQ4!#^H&4fO2Q4gQ2H!#7[RA!sZ$!#_5$H!#_5B!zq~!zqBw!#7X,!w7%j!z|fi!z|E!xU,!#Uj$y!#Uj'4k!#Uj;xQ!sC6O4!s$,Q1CfrfpO2ei2I2C6!tk$Ii2J2C5!s2$J!#P3$n20010!s#$12!s/&!sF$<i2K2C4!s2$K!sR+1!sR;L2C3!s2$L!sREM2C!#7>$M!sREN2C!}G%N!sR=Q2X!$&`&2^Q1!$%u,49DS4lg008aS4mQ2Rg02;0S4nQ4MQ1_O1O1Q3UQ2RO1O3S4o!#sQ%!se+:hS4pQ!s`&4<QS4qQ4]!s`6r!s`3=_S4s!s`'2lPS4t!tB$e!s`3u!s`3?GS4v!s`%Q!s[$g04@mS4w!s`3x!$$',4w!sX+g04BUp,4RN_!tu4y!#{?+Df]O1fO!sh&_Q4lQ!uv1`Q4pQ!uO1`Q4sQ!u$1`Q4vQ!tY-`!tY$y!#|O/!s?$a!su5a!su5a!su2a!su/Q1DfaO1f0!sC&c!sy5d!sy5d!sy2d!sy1!sM'e!s`5e!s`2e!s`,Q1Dfe!tY-g!sd5h!sd2h!sd/!sK'i!sK2i!sK'Q1Dfi!t/-k!sO2l!sO'S4z!#{\+l!x55l!vC'S4{!s<0!t~%S4|!s<0!t3%S4}Q4zO2S4~O2S50O2f@!t%%f=Q!#zh7!#lD$!#y}151Q2UQ3=O1S52O2S53!#;%75!#fj$4O1S54O2S55!#;1N53Q55!#;1b51Q5!#r+&51O2Q52Q54!#;1R=!sZ$!sk%4!#;1~!#;1Qb!uM+!s1&4!#;3$!#:{`55!#l8;!#j/1pO3S56!#;81!y3%2VQ4o!yC%7!#;4:4lQ!sC6!#ix$4{Q50f@!{K%f9!z[0!#lR$!$&0112Q35O1S58O!#l71S59!zm$9Q!#~}%5:O2S5;!zr99!zr$3O1O2S5<!zoP;Q5<!zod9Q5!#eZ&59O2Q5:!t_'!ztS!uf%!sd,!#zq$!uS'O<S5=!{-~!{-U9!{-+!wH->!{6f<!#C39!zy59!zy'r!y?%?!zy<pQ!sC6!zy&|Q4~f@!#70$f5!#6V>!s%%!$1b$!zq1@!zq$?O1S5AO2S5B!zl9@!#iz$5C!zgPBQ5C!zgd@!tL$!zg%@O2Q5AQ3y!zbS?Q3yQ4<O<S5D!zK~!zKU@O2Q4?!z;fC!z;L@!z;'u!xq%E!z;<sQ!sC6!z;&}Q4zf@!#>/$f1!z;<!$Gs1!#6H2!$9J1!z^5FQ!zV%G!zV9F!zV&H!zVPGQ5H!zVdF!tL$!zV%F!zV+!yu~!yuWF!yukH!yuLF!yu'x!x0%I!yu<vQ!sC6O4f@!#Er$!#XF/!yl4!yW%!#<t6J!yI&K!yI9J!yI&!#r7O5KQ5!#r7c5J!tL$!yI%J!yI~!yI`J!yIkL!yILJ!yI'y!x0%M!yI<wQ!sC6!#W\+i2O2G!#WF$Oi2P2G!#V~$P!#WRDQ2G!#V~$Q!sRER2G!#V~$R!#V~DS2G!#V~$S!#V~@2ZQ2]Q1|!$b:5|!$b:1`!$b:'fNf2!s}$3!#SW,g02ABS5Nfaf2O2S5O!#Ub-Q1ig034eS5P!%3Y$366S5QQ19g036`!#UM+2S5RO2O1O1!se-Dfag037mS5S!%4V$!sD,nQ4Mg039=S5T!$_B%1Q4oO3!s$$4Q1A!|:$!%,#%f0O2Q1^f0g0227O!tv$U!u7&b!|`$iQ5Nfcf4O2S5Vg024US5WO2Q3xg025gf!tp$XO2g029WS5Yfcg03:OS5Zfcg023GS5[f4!sn$WQ5XO2S5\!#VQ$!$_N&i2T1k!zQ$T!vY'!sU$O!$8G5!$>:0S5]O2!#Z:&3;eQ3Cg03=3Q3C!#3P$!#Y#'5^!#U}2aQ5Nfbf3O2S5_!w`2Q5Pf2O1Q!w@8bQ5Sf2!w;5Q5T!$bo$!w67!vs+c!vs,df5O2S5`Q!vn$5XO2Q5YfdQ5ZfdQ5[f5Q!vH3!vC0a!sm$_Q!uz$!uV%g031US5afcfaf4f3O4!#YY,5`!u\64!u\;dQ5Sf4!u\94!u\Df!u\,gf8O2!uY1gQ5ZfgQ5[f8!uYAd!sj&ef6O2S5b!ub/!tA3g!tA,hf9O2S5c!tD1hQ5ZfhQ5[f9!tDAe!sm&ff7O2S5d!tD,Q5afgfef8f7!vy$!tN/i!tN,jf;O2S5e!tN1jQ5ZfjQ5[f;!tNAh!sm&if:O2!tK,g02JAfjf;f:fcf9O5!$maJ!%8k&<O3Q1[fk!$r'+5f!sa'NQ5Nfkf<O2S5!vh%!%7>%9!sc,S5hO2O3S5i!#3E'Q5hO2S5j!s7'iQ5h!%8g$!%9$3!s?'!%9$&2A!sE$^Q1_!t;&O2S5k!sZ0!tS&!s^-!tj0<!#9w2S5l!vv%S5m!w#&2O!$pE'!vNS=!vN%l!vN-n!vN0lf=O2S5o!vN7=O3S5p!vN%q!vN-pO2S5r!vN-p!vN;p!un-!uE5Q5aflfjf=f<!zI%!uLK?!uL%n!uL-s!uL0n!%Mo$!uI5?O3S5t!uI%u!uI-tO2S5v!uI-t!uI;t!uI:!u1J@!u1%o!$~I'S5w!u10o!%OJ$!%Hv&!u1,@O3S5x!u1%y!u1-xO2S5z!u1-x!tp&k!u13x!%@~5Q2=Q2>!t8%!v;${O!$rY$!%Kl$fQ1!uZ-!u^$5afpfnfAf@!w{%!ujEB!uj%q!uj%\Q1Sf3!u>%|!uq0r!%QC$!uq$4!uq/CO3S5}!sY%~!uq-}O2S60!uq-}!%C}-4O1O1S61!u}3}!u}=4!u}'62!u}&!~:'4!}R$63!sq0!tv&!~:64O1Q!tH%!~:064!vk2!uu/s!%Sm$!%KH'!uu+DO3S65!uu$66!uu,65O2S67!uu,65!tY&u!ui2!s?+!ui65!ui+8!ui25!u%%9!ui35!ui4v!u]3:!yH3tfrfEfD!yH+!ug$u!%V#$!ug$7!ug/FO!y6%6!%Eq'_!sC,GO3S6<O2S6=!uq-<!xh/!$M9$6>!u}3<!u}=8!u}+?!u}28!uI%@!u}38!u}/S6A!xk,8O1Q!tK%!v41B!xi4!uP1HO3S6CO2S6D!uP-C!uP/9!uP%E!uP3C!uP=9!uP+F!uP29!te%G!uP39!{:99O1Q6!#Za3S6H!xY1xfvfIfH!xY%!uW1JO3!uo,i!s>,KO3S6I!u^/<!u^%J!u^3I!u^=<!u^&!u[2<!ts%K!u[3<!x,1L!u^,<O1Q!tH%!u^1M!x'5!u:-LO3S6N!u:/=!u:%O!u:3N!u:==!u:9=!tO%P!u:3=!wo9=O1Q!tE%!u71Q!wm/|fzfMfL!wm+!uA-NO3S6R!uA/?!uA%S!uA2!sX+OO3S6T!uN=@!uN9@!tf%U!uN3@!uN9!s=$!t^$@!t^%V!uZ5W!wi0!tw4PO3S6X!tw=A!tw9A!t'%Y!tw3A!tw9A!tw+A!tw%Z!tw5[!wQ+p+01Af~fQfP!#5v,!u+/RO3S6\!u+=D!u+9D!t8%]!u+3D!u+9D!u++D!u+%^!u+5_!v{-!tO-E!tO9E!s[%`!tO3E!tO9E!tO+!$sw$!tL4a!vP-Ep+01CfUfT!vS%!t\-G!t\9H!sk%b!t\3H!t\9H!t\+H!v,%c!t_5d!v'+!t3'I!s?%e!t33I!t39I!t3+I!ui9f!ug+Ip+01GfYfX!ug%!t@'K!sO%g!t@3L!t@9L!t@+L!t@9hO2!sq3M!sq9M!sq+M!sq7!u-&Mp+01Kf]f\!{D11`fO!s~9P!s~+P!s~8!$,8&p+01NQ5Np+01Pf`O2S6i!#Uv5_!#Uv9!s]$Q5Sf!s|$!#Uy4_O!#Uy0S6j!#U|3!sj%1!#S<%p+01RfbO2S6k!#S?+S6lQ5Y!sB$Q5Z!s-&[fb!#SH%S6mO2S6n!#SN0S6o!u[/1iQ6iQ5]O2S6pQ5^O4S6qO2faQ6iQ6jfZ!#iT+6iQ2UQ3BO1S6rO2S6s!v]2!sM+1cQ48O1S6tO2S6u!sM2!#i9?6sQ6u!#i9b6!tT$!#i9$6iO2Q6rQ6t!#w4RB!sZ$!sk%t!$-fEg02^RS6v!#6]+`O3Q1efEO3S6w!ue$_!zU$S6x!s4'!#73,a!sT$O!%lG+6yQ6vQ1`fR!{5&S6z!s^'!s;$O2Q!sp/1`fT!sP&!#iI,!sp${!vk34mQ3Vg00I6S6|g00IbS6}!$vl$JKS6~Q1NQ3=O2Q!s<$Q!s7&;O2S70!s:1!$+w%2!s6':O2S71!{>$72O3S73g00L2S74!#bS$3VO1O3S75!$}|,L^S76Q1NQ!s+%!$~0$4O2S77f2g00MZS78Q1NO1O4f1!sL05O2S79f3Q!sG+S7:O4S7;!#n6C!#n'EhQ1NQ!%AU&2S7<!s9'dO2S7=!#n>%!${P$2!sL+>!#nN%S7?!#oA+!tSW!$+-$_O2S7@g02`US7AQ7<!t,+B!t,a!uZ-1!w4$C!tA'eO2S7D!uU%7=!t>+E!t>aig03?oS7F!tI&7<Q7CO3!t,+G!#rgOi!t{&!}S$3S7H!t{$!wB'O8!s$%!#rp@i2U4__x!#[~$Ui2V4__x!#pq$Vi2W4__x!#qS$Wi2X4__x!#qm$XQ!#4J2gQ1if2f4!$}\%7I!#<6$f3O2S7J!sF&!#S4$f6O2S7K!#:O$f3!s?$f6!u:%!#JL%f4!uL$f5!}~1!s+2!#t[&U!s+$V!s+$W!s+$Xf0!#;/%TO!#[2/cO3S7M!#30'!#4p,!#9[$SfcO2f3f8fDfLO9S7N!#u\$i2Y6__sat2!s6$Yi2Z!s6%3!s6$Z!#u|'!#8s$2VQ6j!#<Q6!$&v%6oQ6qQ1NQ5UfcQ6lQ6nfX!#t%$!$U\/1iQ6k!v%$Q!$}&$2eO1S7Of1O2O2S7PQ2UQ3DO1S7QO2S7R!#:077PQ7OO2S7S!#:$N7RQ7S!#:$b7!s%$!#9;$7PO2Q7QQ7O!#:$RD!sZ$!sk%O!#:$EQ!#9{-b!#9{$GO3!#8{/7M!#8w/!#9`%!#96&!#9]+T!#9]6V!#9]7!#|G%!s%24mQ3VQ6|!#9+$g02_C!s-&l!uG'!#91&>O2O3Q73O3Q!#8|0!$#4'!#8t-77f2!#8S%6O2!#8g$:O4!#8EC!%7f7Q!%3v98O6!#4;@7>Q7A!$<X+!$2V'4!$I['S7TO2!#4D&7!#7Xe7C!#9|&oO2S7U!#7M%!#8e&!t0`7@Q7AQ7C!srg!t|&=Q!#9@'U!s}hiQ!#98+CQ7=!#98'!$]pT7HQ!%%9-!#3,$VQ7>O!zC$V!vy2!#9K&!$,?GU!#9=$!#95$!#9,$i2[4__x!$\V$[!s+$F!|D91Af6Q1^f1Q!yT$!#4y%f4f6O2!&CT$^Q1_f5!s@+7!#9R$8O!&&6%f4!s<$f8!|b$!#6P,f5!#6O'7O!&B<$!un$f7!#9c?!#9iC!s+$[!s+$!%9]&_!#CJ$W!#:&%V!#:&0eO3!#3R'!#4o+f4!#:%%UfeO2f3f5f:fFfNO<!#:$$!#9v$!#9l2lQ7Q!#9b3!sC,!$1/%!#Na0Rg02k@Q6m!#Nd0!sE/m^!sE@nn!sE4!$,8$2=O!s@%1!s@4<>!s@4!$]U$30=!s@,!$&{'!s$-!#<=6!uY36n!#<d9i2\2Hk!z0$\!s+$TfaQ6pQ5^fU!#OI,p!$r<$7X!#OA8p!$r9$7!${aO7XQ7!${ac6pQ6p!#NL&p!$r9LQ6wQ6yQ6zQ!#Lr4!#KI+Q!#JLD!#IAD!#H\D!#GfD!#G%Q!#G/05]!$sW/!#G1Q!#4b:!vT4IQ7JQ7KQ!#F'&!#F-$!$34$X!#F3^Q!#ED&!~B9p!{J&5^!{J:O4O4!#[b%Pp+01Nf`f_O4ei2]3RBC!uE$]i2^4RBAL!s4$^!$;MD_3RB!s3%_!sSE`2NK!s2$`!sREa3Sa!tT%a!$<ODb3Sa!$<P$b!sSEc3Sa!s3%c!sSEd2Ca!s2$d!sREe3Hr!sS%e!sSEf2!sR&f!sR712?000i2g1e!xV$gi2h2A!#N8$hi2i2A!#NR$i!t7Ej2A!v9%j!sR'1!sR62120i2k2H!tc%!#5a$!#<w$7Q2ZeQ2XQ2[Q2\Q1|!%yk5|!%yk1`!%yk'fJ!$@,'25Q1=!s%$!$;O,_!$;#0g04CaS7Z!$;+2qf0!#8F-S7[!$8J$LQ1Ng04E1S7\Q5QQ1<!$?=$cQ3cO1S7]O2S7^g04EOS7_!s|$3O2i2l2w8!uT$l!$1S%!tg1bQ5!#;W/fcQ7Z!&J^$O1Q!tK/Q7^Q7_!sA$3!$0/%lg03`mS7`!$;R/!t,/dQ5b!t,0eQ7Z!&K>%!t,85!t,%!sh,eQ5d!sh0fQ7Zf6!vS3!#;s2!s|+!vK'1O2Q7]O2Q7_!sd$3Q7`!$9^/!$;$&5c!t=0hQ7Z!#}9$!t=/3!t=C4!t=-9O1O3g02]O!wD3iQ5g!t<0kQ7Zf;!v==;!wD/f5!$o2+hQ5e!sp0jQ7Zf:!u-35!u-C5!u--:!u-%3_D!$;X;!$:{$!$:K$!&H|$!$:F1!&Ht,!#la,!s?'!#sr&5kQ5lO2S7aO!$$P,!u\$!$9J2!$8m$!$8=$!t@&!$880!t@:p!t@-!t57!vf&jQ5o!vf0lQ7Z!#}z$!vf/7!vf3!$8l'!$87$!$7b$!tn&!$7]0!tn:t!tn<!sj$w!s+$y!s+${!s+$!$6P0!sc%!$6P5!w-01a!$6,1!ul&nQ5NfpfA!$I_&!ur&pQ7Z!#|2$!ur/;!ur6!$6#$!$5R$6!tR$!$5M1!tU$!$5A6!tn063Q!$400!s;$6!s+$8!s+$!$3T0!sc%!$3T5!s|19Q!$2O-!uj&rQ5NftfE!uj2tQ7Z!#zw$!uj/?!uj6!$2[$6?!s+$!$2I0!ud%!$2=5!tf1@Q!$1%-!s9$F!s+$!$0m0!st%!$0a5!st1GQ!$/P+!uZ&vQ5NfxfI!uZ2xQ7Z!#zL$!uZ/C!{:7!#{9&;!#{9%!tg'_Q6I!t_&!tu%I!tu&!$/x5!tu1KQ!$-g+!st-N!st0!%2t$Q!$-Z6!st1PQ!$,L&!ui&zQ5Nf|fM!ui2|Q7ZfL!ui3G!ui7!t^%R!t^0T!t^&V!t^3T!t^2UQ!$+P&!sd-X!sd&Z!sd3X!sd2YQ!$'=$!uB&~!#Ra%AfQ!uE1!s;$Q7ZfP!uH3K!uH:iQ6\!t;&jQ1hfC!#]$$b!t`2!#TC'SO3!tj2]Q!$&{$!sV9T!sV4`Q6a!u@'p+01C!uC&EfU!uC5EQ7Z!#bA$!uC/O!zP9!tI2V!tI4bQ6d!tw%6eQ6f!tR,G!tR&IfY!tR5IQ7ZfX!tR3S!~X7gQ6hf]!ss&Lf\O2S7c!sv3LQ7Zf[!sv3V!sv1S7dfR!#T#+7cQ2UQ3@O1S7eO2S7f!#i@8c!#bB&!$Dr$7gO2S7h!#T<OfQ7h!#iMccQ7c!#h`&cO2Q7eQ7g!#iMR@!sZ$!sk%g!#iMR\!xl$!$PV$!$=c$HO!#i,'!y<-]!y<&!#i_'!uk2!#hm0!#hX&<O2S7iQ72!#hYI!#yr$f2Q77O4S7j!#zC13O2S7kf5Q79O4!#hqE!#e+G!#g&%iO2S7l!#UI1!#f6fUQ!%B{&7l!#f6s=Q7U!#f6X!#X<&!yI$!#X76!#X5k!}&$f4!yU$!#e@$LQ1Nf2!#e_$5!#e/+f3!t\$f4!#XH9!#wOFO!#dK0^O3!$47'!{m-!#4$$Nf^O2f2f;fGO8!#Y%$i2m!#w7$9!s6$m!#Y,'!#3`$2VQ7d!#Y,9!#5}+J!~7$dO4e!v2$]!s+$!#XrC!s+$!#XkEn3Sb!#X?$n!sSEo3Sb!#U+$o!#UXDp3Sb!s3%p!sSEq2Cb!s2$q!sREr3Hr!sS%r!sSEs2!sR&s!#X?<!#X:$f0!$q}$t3H!#TS%ti2u1R!s1$u!w6Hl!t2B0i2v2H!t^%v!s+$!t7%9Q2[e!yz$!&drC`!&R?+5{fJ!&OK%0O4Q1Ag04FeS7m!#X2$1`f2!$;a'!$km$4!|X'!#Co%!$%L$n!#o9$61!#?7$Lg04H0S7og04ICS7pg03i;S7q!$hc$!'4i$4JVS7rf1!#6{$Ag04KiS7sQ!$gs&1`f6O1f3!#=o$1=Q4]!t\$3UQ1=O1S7tO3S7!%Dc%!tZ%!tK$^f2Q1cQ1dO1S7vO2O2S7w!}w1i2w1v!}^$wi2x1o!s1$x!#?H$!ur%bQ!&|U&x!ui/!u_'1u!u_&Q7oQ7pQ7q!$io$!tP$!uK-Q!uF%!$lH$`f7!uF&!u+$!tc3!t^%!tY%g04M7S7xfdfbf5f4O4f0!th&dQ!$X`&u!th76>!th4if:!th<!#sB$`f:!thKfDf8f7f6!#JX%!$DB&7O!#Oq2!$YY%1!$Ja/!#=\$h!sU-g!v9,!y~&7!#A8$y!#5$2!t%$nQ!'+9'7O1Q7yO3Q!'+4-Q!#NE$1AQ6A!t@08!t@'6B!so3!$Y4%!so/Q7xfifgf:f9!$Fz0:!u^7;!u^<;!u^4;!u^+;!u^%z!u^C;O1Q7z!tm11AQ6L!t80<!uV+M!sg3!$V]%!sg,Q7xfmfkf>f=!$GH3>!uB<?!uB4?O1Q!$TQ$!u6?!sL&!tM-!s|/@!u-+W!s_3@O1Q6V!s_+Q7xfqfofBfA!#O>,1hfB!tg4CO1Q!#Ly$!tg?!sL&!t-+1AQ6_!sK3DO1Q6^!sK&Q7xfufsfFfE!#NG,1`fF!xD+F!#<{6!s{3G!sU+GO!}G&pO3Q2X!~B&vQ!$Ou%6c!#4+7!sa$J!t8%O2S7{!~N0{fL!~N2S7|Q!~Q+z!u&&L!~Q%S7}!#4>GN`Q1Jfw!tj/fBf^O!&c8&7{Q7|fE!#9D/!t@&{Q!t2/!s>,|!tX&MO1f4!#85-3O1Q7tO3!#8&-!$%R$f3Q!#7z$!sl5NO1f5!sl/4!sl07WQ1^f4!se&O2f0!sf&~!sf&OO1f6!sf/5!tT66!tT%6!tT'2X!sl%p+01@!so&QO1f8O2S7~!sr,7!sr&S80!su/7!su%7!su&g04P7!tb$p+01A!s{%7~Q80f1fhfTQ7~Q!%r3'80O2O1S8!%?d,7~Q5:O2S82!#Pt8~!%Ij,83!#PlN82Q83!#Plc~Q7~!#P#&~O!%N4/!%M<C!$:#%QO!$:#2Q!u4$!$:#1SO!$:#F!#P217i!s/'0Q!$Kp$!#P2Ajf1Q7k!$9Qr6!$9QH!$63'!#O|g3iQ!$9#v!%<1'!$%5W7>O3Q!%QS&!$6k1!#OtW!$6S4Af4Q1^f1!'RI$!|7%f1f4!$6L/!s@+Q1if3!'R3$!|W'!$%M;!#P'<!$5]+:O!#`N&SO1!{[1f:!{-&f8f<fH!#Ov+y!#Ov$1!s6$y!#Ov+~Q8!#9o3eO3O9f0O4i2z2H!#JN$zi2{2Bt!s2${!#KZ11!#|H17i2|2Hc!sR$|i2}2Ho!s2$}!s+$w!s+$xO4Q7x!$q<+ei2~2_!&ri$~i302!$'$$30!#P'C312L!s2$31!sRE23!$'s%32!sSE32!$'r$33!#OU>2127!sX$;i343HWr!sY$4!sY=i352r!s_$3!$Of$\i362H!s^%!$#j$!tQ%1Q2\!%C/-372T!zn$37Q1@f]f[O2ei381D!s;$8i392WG!sm$9i3:2WA!s2$:!tY'1!#Qc:3;2DJ!sR$;!sRE<2WR!sR$<!sRE=4Hres!sT$=!vbB<i3>2H!}#$3>i3?2WM!s2$?i3@2M!}K$3@i3A2S!y;$3Ai3B2G!tX%B!x:EC2A!sR%C!sRED2G!y:%D!sREE2CX!sR$E!sREF2WF!sR$F!sREG1!v%%Gi3H2m'!s2$!|+%Ai3I2s!}@$3Ii3J<CEIL_RANGE__!xw$Jo").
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
