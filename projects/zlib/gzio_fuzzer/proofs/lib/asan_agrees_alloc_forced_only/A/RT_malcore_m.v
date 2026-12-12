(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/punycode/proofs/lib/A/RT_malcore_m.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 54 of its 414 lines of code are new or changed and 33 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_malcore_m.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs R_glue_defs
  R_thread R_m2s R_poison R_leaves R_setshadow R_depot_defs R_unwind_defs R_asan_defs R_allocate1 R_allocate2 R_allocate3 R_asan_malloc
  R_comballoc R_refill R_comballoc2 RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_facts RT_icfacts RT_malstate RT_maltail RT_freelift
  RT_geo0 RT_fkit RT_freestate RT_freeA RT_malart RT_malcore_stmt RT_malcore_p RT_refillstmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_malcore_m () := KReplay.lz_vm "#%%#I4ELinuxProcessSemantics?!s<23Run6config00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib5RzCPS3AST!szi1A8RT_iface8SEGTOP_A!t$ostate9rtA!sG$w!t%k:RT_maltail9tail_post!waK5State5Model00I47Corelib4Init5Logic3and!w}k!w%-4ARTM!s|k6RT_rep3RTA!vuv6tl_clsC56Stdlib6ZArith6BinInt1Z2leK!vX+7Numbers7BinNums1Z02!sD=8positive03!u/k;R_sizeclass7ClassID!t&n!sH$defs7needed!uSH!sKH1!uxw9!ux$Size!x,<3add!wCxrz!s3$!|d82eq!|~/!yL60!u#<6modulo!z2@!vkl?!{n%core_stmt9!s0$post!|xv5tl_fp!vO29Datatypes4bool!#4:l!ws/<from_primaryK!tOA1C!x@78eq_ind_r!tmw6!|{%K!ya;1!yC<7add_0!tdm!#5n1geo!#;js4l_SB!s|t3lay!~b=mul!sC=p!#=Dl!t]+6p_abeg!~C=to_natC4!sF&5Lists4List4la!}4m!t_+2ca!szt5l_PR!x9u7l_ACEIL!t#k6Layout@K_HIGH_SHADOW_hi!#>0=!wFu3l_T!wGwTCX!s}wDNB!s}wS!~Xm6Shadow3SHB!#;q?3!#5qydep!t$k<R_depot_defs8!s1%ok!zAu!u%n!}c,dep_invC!#<C:3fstI!vGw5!s1$!#>nl!t'09!s1%put!t,x3d_n!t#x5d_tot!#9m<of!#9m$!ws:6length!|Av:tl_s!}h$s!~`r4shad!#=t<div!t?k;R_glue!x0%ru8!s~n!s<$ate27size_rd!#E[73no!#Hfv7tl_roomI45stdpp9bitvector;definitions2bv00!#6i=N02!xHr7u!yH%!w-os!#R>%=!#N}%_mod16!t0~e_range!~LmT_freestate;!#6{%_pu!#Dy+9micromega;ZifyClasses;rew_iff_rev!#Qi2Peano2le!xM/!#7l2nat!#U>-!sE71!tQB5mkrelI!sj@!#Ru34Znat5Nat2Z6inj_le!t4B7!u_&!sMB9and_morph!t@>9is_nonneg!#Qk<pro!#_#q!#M<%iv!ua79SatDivModCZ_mod!tn&!s,&!sWCdiv!sW2!#66:>pow_po!uv:!#4=$4True!#Wp=:pow!sf&!#Sz<list01I!u/5:ZM!x#,!t#$!vv$!#cN3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr02!stD3Op2!tg8!sp21K!vbA!sF=6option02!wk<8B!uI&C!z\@CZ!sT$Checker_sound!sXA=!sX0C!zP<4fin!#cCmT_malstate:mal_hit_wf!#4hs5r!s}o!u+/7!u+&!#3SA!ys7!#3S:!zGE5Psatz06!sOK!tLO1!#4Y?3!sD@!|tF!|MF7!}?I5!y<oiface:USTACK_TOP!#c}9x01I!#<DsrtsA!#u`92ex!#u_wSTA!#wVJ>Riscv!sE+=machine!u2%!#;?=!#4y&!u5u6ret_stC!#J8?7Z_to_b!#M~k8R_thread3tp!#x@k!#y;%5ART!#~7j3Lib3Mem7mem_inv!s|m6ImageA5asegs!s}m5Frame5wmono!s|s3stk!z=t7rt_pres!#:Cs6frames!xvq5wr_a!#TOk!#cg&accK!#KD@1!v=t7rtA_sp0!#7#s7layoutA!#MHu6credi!#^:<3sub!z_t5mco!#qdu6p_ub!#ML3!$1$,1!}unRzCPS:AST_conseq!#3vsmunc!#b2v6W_tail!t$v:tail_fact!#4%k!#as-4ahdr!t#w6lch_if!#5,p8bytes!#50m!u$/5faru!#j&x!#l2%r!#o\u6DEP_BK!u,x7hash_of!t'x4d_hs!t$ncach!x7%8pc_cell!t+y7pc_add!$0Lw8MaxCount!#5Or<munch_weake!{Il9!#4T$art5W_mal!u's7outsid!#i#k6RT_sep;not_!t%'!#Q&&!$-t,<nth_error_In!uJs3ivl!tC79!tC+!#S0D5K!#d1<1!u#s6sub_fp!#PFJ<MemImageType7Segment00!#}&<app!#8rp<!#8r&_app!#tj76!$;G$!}wm!#on$lift:farun_lenZ!$;/<div_pos!}=u7mal_AR!$1Tk<!$B1,p8mc_hash!yxt;wmono_tran!#Mto!#Nu$aclien!#V5A;bv_unsigned!w]u9ma_!tT&!t&j!#DN,<tl_chunk_!#RTk!wa,9stk_split!v4u:stk_wr_at'!#8/k!#Q^$;acc_!#}Gq!#92%7mod8_of!$FD@mod!#o-E!#cwI1!#aY75False!#qN7!#g275!sOK7!}9ostate8rt_eager!#t\'7Sorting;Permutation!s2/!#t\,!#;i,6filter!tnt4vposC!$\vO7vm_map!s\R8m_vm!s]$!u9s7rt!t^V;vm_reservedC!$dQMAs!#=m$s!sd+!za,!wv%7ListDef6Forall!#>>>snd!u+Q:live_bytes!$K:7incl!sxQ=vdso!v$T!xB+kerne!tAR8!tA$top!#4Nnrep8iv_apar!#[Nt7VMLIMIT!u^Sm_lim!#96j2AS8AsanAcct:eager_us!#=Il!#S[+E0_MAX!wcsartm_sy!#Zgm!#z0+=!#|6&!v5$!u0r6ARTM!$m{u5l_sp0K!#7xsrtsA!#wZu5regst!$3,=3eqb!xKw7upd_reg!wGt2pr!wDuckst!$-J,!#7C,:remove!$[]w7ca_ini!$X>usec!#AKtsec_n!#sVv2a!$a:t2ql!szv!{5u3fs0!s{w2!s{w4!{iui!{i%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Ltac pieceW W Hx k := let Hy := fresh "Hy" in intros Hy;
  eapply (not_outside W _ _ _ (nth_error_In W k eq_refl)); [|exact Hx]; cbn [fst snd]; unfold cstat_alloc, pc_addr in *; lia.
Ltac pieceWr W Hx k := let Hy := fresh "Hy" in intros Hy;
  eapply (not_outside W _ _ _ (nth_error_In W k eq_refl)); [|exact Hx]; cbn [fst snd lay refillΣ]; unfold cstat_alloc, pc_addr in *; lia.

Section Post.
Variables (Σ0 Σ : rtsA) (PMc : Model -> Prop) (mX0 mX : mem) (B : Z)
          (gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A : word) (fc : bv 32) (n lo : Z) (tr : list Z)
          (kc : Z).
Hypothesis MST : mat_stable PMc.
Hypothesis Hn : 1 <= n <= 64512.
Hypothesis Hlive : Z.of_nat (length (live Σ)) < LIVE_MAX.
Hypothesis Hcr : MEMK * MCOST_PRIM <= kc <= credit Σ.
Hypothesis HA : ART_A Σ mX.
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0x1000 <= B + -144.
Hypothesis SPT : B + 16 <= USTACK_TOP.
Hypothesis SPA : B mod 16 = 0.
Hypothesis Htr : In tr T_MAIN.
Hypothesis Htrl : (1 <= length tr <= 5)%nat.
Hypothesis Hca : ca Σ (ClassID (needed2 n)) <> [].
Hypothesis E_live : live Σ = live Σ0.
Hypothesis E_frames : frames Σ = frames Σ0.
Hypothesis E_lay : lay Σ = lay Σ0.
Hypothesis E_credit : credit Σ - kc = credit Σ0 - mcost n.
Hypothesis PRES0 : rt_pres (live Σ0) (frames Σ0) (B + -16) mX0 mX.
Hypothesis WM0 : wmono asegs mX0 mX.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation c := (ClassID (needed2 n)).
#[local] Notation i := (Z.to_nat (last (ca Σ (ClassID (needed2 n))) 0)).
#[local] Notation AB := (p_abeg (l_SB (lay Σ)) (ClassID (needed2 n)) (Z.to_nat (last (ca Σ (ClassID (needed2 n))) 0))).
#[local] Notation S := (ClassSize (ClassID (needed2 n))).
#[local] Notation D' := (fst (depot_put (dep Σ) tr)).

Theorem post_of_tail : forall c1,
  AST SEGTOP_A (rtA_allow Σ) (tail_post Σ mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo tr)
      (fun mo => ARTM RTA Σ mo /\ PMc mo) c1 ->
  core_post Σ0 PMc B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo mX0 c1.
Proof using MST Hn Hlive Hcr HA LOW LOR SPT SPA Htr Htrl Hca E_live E_frames E_lay E_credit PRES0 WM0.
  ltac2:(KReplay.run1z (kr_t_RT_malcore_m ()) [] "#,y~p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000eg0029S10g003SS11p,2ΣO1g004nS12!s5$p,2mXp,1Bp,2gpp,3s0Ap,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9Ap,4s10!s,%1Ap,2fcp,1np,2lop,2trODS13g006KS14g007AS15g007\S16g0092S17!tc$f0O3p,3PMcf0O1O2i202mopB0120S18f0O5g00:E!t-&HnO2Q15Q!st$;_S19g00<;S1:g00<YS1;!uk$=>S1<g00>ZS1=p,1nO1O1S1>O2S1?Q19Q1>Q!sY$@6S1@g00@[S1AQ!s%&;!sT%BO1S1CO1S1DO1S1EO2S1FO2S1G!tP$9Q!t%'g00A@Q1>O1S1HO2S1I!sG%g00B^S1Jg00C;S1K!sT%!s+$2Q!sP%L!uC%!st$:Q1@!s%1!tW&MO1S1NO1S1OO1S1PO1S1Q!sg$!s^$H!sa7!s%5!s]$RO1!s$'S1SO1S1TO1S1U!s9'VO1S1WO2S1XO2S1Y!w/%DWS1Zg00E1S1[g00EOS1\!tG$QO2S1]g00EoS1^O3S1_!uH:!vv,`O1S1aO1S1bO1!vc+!uC&!s4&Q1JQ1Jp,1n!sl$B!sF%:Q!t}%cO2O2!xw&ZQ1[Q1\!s`-:Q!vK%dO2Q1^O3!t_1!va$eQ!wT'!tE&K!sc-!v5$fO2S1gO2S1h!t2-!sM+eO2S1i!t,$S1j!t]%S1kO2S1lO2S1mO2S1nO2S1o!tv&GQ1og00FMS1pp,3Σ0!{]%!}G~!}G'3mX0f3OEf0!tU%!t^$IQ1nQ!tY~!tY>7!tY%!tP%5Q1LQ1m!tY~!tY?;!tY%!tP%5Q1YQ1l!tY~!tY??!tY%!tP%5Q1_Q1k!tY~!tY?C!tY%_Q1kg00Gop!#6{-Zg00IHS1qg00IhS1r!#5['KIS1sO3g00KiS1tQ1qQ1s!s+$!|O%<Q1Jg00LGS1u!|W'qQ1[f0Q1^!|k+n010!s#$20000O2O1!s`$!sX&O1S1vO3i211bpB0121Q1t!t+$!sy+[!t>+f0O1Q!sU%21z!sU$2g00MbS1w!sH$vO2Q1J!sb-^O2g00N!t>/O6Q!uZ'f0O6!t''>!t#$S1xeQ1xg00N]!#<S2!#;W+HA!v\$p,3Hcap,3LOW!s+$Rp,3SPT!s+$AO<!#4T&Jg00P7g00QMS1y!#=a%O1S1zg00RbS1{Q1>g00S?S1|!#6d&!#6[%}!#7:%~O2O2S20g00S\Q1z!sX%U4g00UTQ1[g00UmS2!#>g$Q1>O2S2!#6,$O1S23O3S24O2S2!#69'JQ24!#:S$26!s4$0!#9mH!s%YBO1S27!#:K+!s$SS28!uw%9!#8s/24!#7a$2:!#7a$2;!#=@'WAQ!w2/2<Q1zO2S2=!uw,1J!vg$|Q1}!ur$A!ty$AQ1MO1S2>O1S2?O1S2@O1S2AO2S2BO2Q1c!y{%2<!vOLA!s2:@Q1V!uX,CO1!s$ES2DO2S2EO2S2F!uA&2Eg00XX!uf1GO2S2H!v,+Z1Q2<O2S2I!#>A$[QS2JQ1^g00[m!s`1KO2S2L!w-1K!um$S2M!w-&N!y]-!sB%Q!t@%OQ15Q!t$']B!t$1PO2S2Q!sa-PQ1W!sa+RQ1!#Ao:!s%>A!s/-bO1S2SO!veHTg00^Y!tn1UO2S2V!tn-U!y4-!t=/!}S%2WO1S2XO1S2YO1S2ZO2S2[O2S2\!uI&]!wh'Tg00`0!t<1^O2S2_!t<-^!zJ1AQ!t/%`O1S2aO1S2bO2S2!wN$d!t/&e!{41!t{1!s`%f!t<%gO2S2hg00aGO2Q1d!w=+i!tr'Gp,2loO2S2j!s|+!s9$!{Y'p,1Bg00bZS2k!wH,2?!vs,l!}[%m!sf-1B!}Y$!uQ0!uD%nO1S2!t>$pO2S2!#9M'\!s[+S2r!z-&sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2!~<${O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37!#C[$25Q37!#=:~!#=:=JOEf0!tP'5Q29Q36!tY~!tY?N!tY%!tP%5Q2;Q35!tY~!tY?R!tY%!tP%5Q2=Q34!tY~!tY?V!tY%!tP%5Q2FQ33!tY~!tY?Z!tY%!tP%5Q2HQ32!tY~!tY?^!tY%!tP%5Q2IQ31!tY~!tY?b!tY%!tP%5Q2LQ30!tY~!tY?f!tY%!tP%5Q2NQ2~!tY~!tY?j!tY%!tP%5Q2OQ2}!tY~!tY?n!tY%!tP%5Q2QQ2|!tY~!tY?r!tY%!tP%5Q2RQ2{!tY~!tY?v!tY%!tP%5Q2VQ2z!tY~!tY?z!tY%!tP%5Q2]Q2y!tY~!tY?~!tY%!tP%5Q2_Q2x!tY~!tY>p+01!#SG$!tS&5Q2eQ2w!t\~!t\BG!t\%!tS%5Q2iQ2v!t\~!t\BK!t\%!tS%5Q2jQ2u!t\~!t\BO!t\%!tS%5Q2mQ2t!t\~!t\BS!t\%!tS%5Q2qQ2s!t\~!t\BW!t\%qQ2sg00c8!#X/-2tr!#X#%4HtrlO!#kY%dRS38g00f0S39!#L&%Q2UQ2^Q2GO4S3:!sN%gES3;Q!sI+O1S3<Q15Q!sc$h^S3=g00i;!#WO$jX!sP,!#mu$2O3S3>!t#0?!vO$J!#Y4$l7!t&/Q1}!#Jo+eO2S3@O2S3A!sU%!sX%mP!sX/g00nkS3Bg00oKS3CQ1[!tG&S3DO1S3E!#h]%;O1O2Q2[O2S3FO2S3GO2S3HO2S3I!#JB$3:Q3I!x2~!x2B\!x2$!tS&5Q3<Q3H!t\~!t\B`!t\%!tS%5Q3?Q3G!t\~!t\Bd!t\%!tS%5Q3AQ3F!t\~!t\Bh!t\%AQ3Fg00ok!#b,hZ!|Q$11IS3J!#`S&!#oa'S3KO1S3LQ1JQ3JQ24O1S3Mg012]S3N!#oU,dO2S3OO2S3PO3S3Q!t%+Q!s|%3Kg013:S3R!t%'O1S3S!sA$PQ3NQ!s?'!sq&T!}x%U!sn84RS3V!sn,!sk-V!sk0W!sk%XQ!#Wy'3OQ3TO2Q3NQ1H!sL&YO2S3Z!sJ&3W!sG$S3[!s['}Q!uN%\Q15g015nS3]!#VW-nQ!#sN'S3^O1!sB'JQ3W!~`-3TO3pB1000S3_Q3^!uL'!u$'!v7+!sL+`O2S3aO2S3bO2S3cO2S3!u#$eO2S3f!#3C%QQ3f!zQ~!zQBm!zQ%!tS%5Q3UQ3e!t\~!t\A21!t\%!tS%5Q3XQ3d!t\~!t\B5!t\%!tS%5Q3ZQ3c!t\~!t\B9!t\%!tS%5Q3[Q3b!t\~!t\B=!t\%!tS%5Q3\Q3a!t\~!t\BA!t\%!tS%5Q3_Q3`!t\~!t\BE!t\%_Q3`g016G!sI&!$-W'!#er$K!#3>2!$+_%3g!sK6!#d^$!sE$h!#6P,BQ3Cg017bS3ig018ES3jQ1N!#BL$kg018cS3l!t-'S3mO1S3nQ3TO3S3!#~c$5Q19p,1n!tV/2J!#7t,!$'%%dO2O2S3pO2S3!#en+!#8D2!#es%3sO2S3tO2S3uO2S3v!#5B%gQ3!#K]~!#K]@2!#d~$!tS&5Q3hQ3!#K]~!#K]@2!#e%$!tS&5Q3oQ3!#K]~!#K]@2!#e+$!tS&5Q3qQ3!#K]~!#K]@2!#e/$!tS$g01::!yz'jg01;\!s4'hg01=>!#JW1fip,3Htrg01>_g01?JS3wQ3Dg01?dS3xQ!s%-g01@CS3y!|>%zO1S3{O1S3|O1S3}O2S3~Q19Q3EQ1:!#q0$40O2S41g01@bS42g01AGS43!}C$wQ3BQ19g01AfS44Q3D!s`$w!sC$EO2S45Q3}Q40!s:&40O2O<S46g01B!#GS$w!tf$yO1Q3DO2S47Q3~!#3;+!#?q$!sr&8Q41O2S49g01BoQ!sQ$Q!s<$Q42Q!ta1Q44!t#+!sl'!$%U%!#@m+!t|$45O<Q46O6!#O[&4S4:Q!t3$CXS4;!#3v$D=S4<!se$[O2S4=g01D]S4>!#Ms&2S4?O1S4@!u,$^Q3BQ4?!s>%AQ4;Q3DO1S4B!sD'!uF$C!s?$mO1S4D!s?'nO2S4Eg01F3S4F!#3r14G!sM'!#4g'S4H!s:&!sH%I!sH'rO2!#Bs$!#By%4JQ4Fp!#sZ'4K!sO%p,1BO2!si'!s@$L!s4&2!si4Mg01FdS4!#Fx24OQ4HQ!tJ,T!s_3Pg01GUS4QQ1}Q2AO2S4R!#{f$Q1}O2S4S!tB'A!#72$1^Q2B!sl3T!tu'!sY$Ug01H=S4Vg01HYS4W!t&%f1O3pB0000i232HapB0123S4XQ4UQ4V!t6'!t'/!sF$YQ!tl&oO2S4ZQ!ta,o!ta,p!ta3[!s|&!tL&o!tL,!tF'\!tF1p!tF3]!tF'gO2S4^!tF-g!tF,h!tF3_!tF1g!tF5`!tF1h!tF3a!tF&1QO2S4b!tF,!s7%c!we'~!tI3d!tI01Q!tI5e!tI0!sh0!sF$fQ4F!$&''4g!tq'K!zF,c!s1+2M!tN3h!sd$!$-q%4i!sN'4O2Q!zy,:!s\3j!w,'ZO2S4k!w,-Z!w,,[!s\3l!w,1Z!ub5m!w,1[!ub3n!tF'bO2S4o!tF-b!tF,c!tF3p!tF1b!tF5q!tF1c!tF3r!xM'!vD$sQ4SQ4L!t>&3@!t>3t!xB1e!t>5u!t>0!sh0!sF$vQ4F!$Fz'4w!x7'HO2S4xQ4c!s7']!tI3yQ4!#TB24z!sT'!#U&+4{!#3f,O!sk3|!sk$!#R{%4}Q4x!sT-Y!sT3~!tz$!$F4/50Q4{!yV,1i!sZ251Q4!#TY25!zb'!#U-+!tD-W!sh33p-0!#W]$I=S54g01I]S55O1g01JIS56Q!s3'iS57Q1[f1O2S58g01KGS59Q1[!sE$KeS5:g01LIS5;!s;'M4S5<g01MSS5=Q5=g01N3S5>g01NSS5?Q!sQ&Q5<Q!sG$Q!sB$O7S5@!sB7f3O6S5Ag01O[S5B!se:P?S5C!uJ%PjS5DQ1[Q1;O2S5Eg01QMS5Fg01R4S5G!#><'4g01RWS5HO7S5IO7g01S7S5JQ5=O1Q5IO8g01SY!t@,>O2S5Kg01T;S5Lf0f2Q1w!$A|$O2S5MQ1ZQ1qg01Tmf0f2O2Q1sO3dg01UY!t_$^f1O3S5NO4S5Oi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{m$7i284__p!s4%8!x>%Q15f1Q19f0!uV%2Q19f1!s2$!|0-7!s+$8f0Q48Q3EfLO3i297__arith!t:$9i2:7__sat22!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=!s7&5!s7$=i2>!s7&6!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@i2A!s7&9!s7$Ai2B!s7%30!s7$Bi2C!s7&1!s7$Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7%4!tx%Li2M!s7&!tx%Mi2N!s7&!tx%Ni2O!s7&!tx%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qi2R5cstr!sy%Ri2S!s5$!tA%Si2T4cstr!s4$Ti2U5Htrl!sC%UO4O5Q3;Q3>!}\$V!#n',Q1>p,1nQ3>p,2kcp,2HAQ4:Q49Q4@Q4AQ4BQ4CQ4DQ4EQ4GQ4JQ4KQ4MQ4OQ4PQ4RQ4TQ4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4dQ4eQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4tQ4uQ4vQ4wQ4yQ4zQ4|Q4}Q4~Q50Q51Q52Q53Q1[Q54Q55O1Q!#4f%Q58Q!#4R%Q5:!#366Q!#448Q!#3d8Q5C!t4$G!#I%/S5PQ5FQ5EO4Q!#3H$Q!sfBE!sV$!sl%EO2S5R!sa&O7Q!#3{'!tg:!t&O!$?S$CO1S5SO1S5TO2!t7+O8S5UQ5KQ5O!y,$!z#%!yt%6!#3`$S5V!#3R$Q1!#Ld'f0O2S5W!#3b$1E!$Zz'!sG,!v0$X!#3w$!t@$!#3y/S5Yf0Q1>p+034O!{f%!|G%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!u{%P!s+$Q!s+$R!s+$S!s+$T!s+$U!#lu$!{w~!{wp!#8Y%!{zmQQ5AO7S5Z!zc,QO8S5[!y]A!#:71Q5W!y:%\Q5X!#:+4S5]f0!#^J&!$JNDAQ5!$J4<2S5^p!#a''3S5_!tf$!z-~!z-qS5`p+02Op+02Dp,5Hlive!zC$rfff0O@g01WWg01Xnp,!$Us$!#7e-O5S5aO1!zn~!zns!y;'!s%3g01ZJS5bQ55g01ZjS5cg01[VS5d!sD%\?S5eQ1[Q3xQ3}O1S5fO2S5gQ!sG$Q!sB&}O2S5h!s4'yO2S5iO3O3g01\hS5jO2!|<'O3Q!#Fz+]TS5k!sm$k!t<%^2S5l!|/$f2Q!sA-Q!#GI$5O2S5mf3!s5&6O2S5nO4f7!sL'!sb&7!sG&7O2S5oO4O4O4f1!sw1!s}-4O2S5pf7!sf'!sx%!s27O4!#;=}eO2S5qQ5FQ!#H&$2?O2S5r!#9O%Q!#I199O6!#:{-:!tMTg01^PS5s!tX$!tG%XO2S5t!tf'cO2S5uO3!th$!sM-!$U'&2S5v!sR&2lO2O3!u$+!tc]!#<]&t!srh!u'/DO2S5wg01_3S5x!wE-!{&$yQ3jQ2aO1O3S5z!uj&E!tSh!v?%TO2S5{!s}$w!s}m1^O2S5|g01_VS5}!wg-AQ1`O1S5~O1S60!#@5'!tBD!{,]QO2S61!{,,1A!#qg$2S62!{2B:!{21!y6F!xH%!z=+k!$u2$63O2S64!zH+O8!s$/!#<C@i2V4__x2!s4$Vi2W4__x3!s4$Wi2X4__x4!s4$Xi2Y4__x5!s4$Yi2Z4__x!sl%Zi2[4__x!#=9$[!#=?$i2\4__p!t$%\!#7;=!#C~&ef4O2f7!#^\%Jf3!$\C&f2!|x%2Q19f2f4!sH+9Q2cO2f3!s7%2Tf:!#\e&f:O2S6!$i@'Qf9O2f>!sh%7Q1Jf8Q63!#E&/!s+G!#?C&V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#?g$!s+$\f0Q1XQ1gQ2^Q2K!#Z7,H!#p1%1BQ2GfOp+01Vp+01Zp+01bp+01fp+02Bp+02iO!#?#$!#?W~!#?Wo!wU$G!$`k&!z^%6O2!#Oi~!#Oir1!#Fp5!#<3,2O2S67f1!#;s+S6!#G7D!#7]EEQ5q!#7/%v!#4l3!sfH64!sf2!~bC!~Z%!}C'!|h$0Q1eO2f!%%b&Jf1!x4$f2!#[?5Vf0g01`=S69!#yI$3SPTO!#W$$!zp~!zpu66Q69O2g01aYS6:g01b3S6;Q6;g01cKS6<!#4_'g01ceS6=Q17f1!#|=$g01e;S6>Q6<Q3iQ3jQ1RO1S6?O1S6@g01fBS6AQ3kO1S6B!#dg%6CQ6C!sv%fdS6Dg01h<S6EQ6?!$mh3@!s51!s+15~O1O1S6F!#L3;1O2S6GQ!t&%66O2S6Hp,2gp!s9%g01hbO2S6I!#~Ml!t$%!yK$,2fcf0f1ODS6J!ug%j7S6Kf3f0O2!s7%kLS6Lg01lbS6Mf0O2S6N!s@%n9S6OQ6M!$#8$f0O3S6P!sA%oOS6QQ6Mf0p,2loQ66O4S6R!sC$20cS6SQ4>!$%,$O1g022<S6T!s6'Q66!sy+5S6U!s\%3TS6V!sy$f2p,1nO4g024hS6W!s;0!%1y$O!~h$XO2O2i2]2m'!|\$]O2i2^2ms!s4$^p+02aO!#:,$ZQ56Q4=O1S6YQ4>f1O1Q5bQ4=g026;S6!$0X$[f0!t4%!u4-O3S6[!%4K%!sl%!zO$43O2O1S6\Q6T!st$!uV,!sS+1[g026[S6]!sH%]!sH3g0284S6^Q1y!sH$1y!sj99OS6_f1!vi$:gS6`Q6_!v|-;D!#o;'6a!s`%!#<~$!xS%!$3-'!#3g%!%6k$2JQ1J!uf&2!}9$!vs%b!w$,O2i2_1p!vl$_O2i2`3Σ!w1%`Q5aQ6:!#?2+!}L$Q5a!}M%Q!}H%!|w'Q!z<$Q6KQ5a!yy%cQ!x+%!w~'!wx,`!wx+!wp$Q5aO1S6dQ!wK-!w;$!s?$!w<0S6e!ud,6]!sG&!w;-S6f!sh'^Q1y!sG%!w:/S6g!sh-_!sh&aO3S6hQ!v81!v3%g02<[!%'|$Q23!yR%S6ig02>3S6j!v4CDQ6GQ!~o+!~btQ6iO2S6k!~f-!tE$c!s+$N!s+$P!s+$R!s+$U!s+$!};%Q6i!{q&!}7&!s7+!u|/S6l!x23S6mp+02_O5S6n!x8,6d!|~%Q!|y'!sv+S6o!|}2p!xX%!x=%!wz%!w_%6hQ!{B'!uR$!ws,1\Q6i!{D3!t1'!{E/q!u3/rg02>NQ10Q!%HX'Q13Q6mQ18Q14!t,$6!x0%!%F~2!uc$0!u`$p+02^Q6>Q!%I6~!%I68f0OE!yi~!yi63KO2S6s!yi'2!yi$g02?iS6tg02A?!uz&!$SQ$O3S6u!v/$f0!xD&!#9I$!s8/!zH%Rg02BYS6v!sg'n!uY'!z1+S6w!z,'!ul~!ul1!|L+3ODQ!{U/f0!tL~!tL'!w/+4ODQ6w!{Y%!t?~!t?'1f5!#33%tQ!x/'1!x/4!s8'LQ6M!#F5$5Q!#>V$1!#>V+Q!x@41!x@,!x5~!x5:7!x56!vn~!vn&3!tF$!vn14!vn44!vn/4!vn/4!vn?4!vn-!t115!t145!t1/5!t1/5!t1?5!t1'!ww~!ww:;!ww6!uX,7!uX48!uX/8!uX/8!uX?8!uX+!su19!su/9!su/9!su?9!su%!vM~!vM:?!vM6!uD,;!uD/<!uD/<!uD?<!uD&!sa+=!sa/=!sa?=O4!u}~!u}<C!u}6!u0$?!u0/@!u0?@O!}90A!sR?AO4!uZ~!uZ:G!uZ6!ty$C!ty?DO4Q6:!ty~!ty7J!ty0fEQ6j!tG~!tG+EfI!#6u%KQ5afE!{%/E!~I03mX0fE!|+&!vc$E!vc-15Q!#R1/Q!#R+6E!#L$$!#Gg$E!#Gg2E!#Gg7fA!#Au$D7S6xfEQ6`Q3K!#q]$6y!#Aw$!sG%EPS6zfEQ24Q!s?&4!s?%FkS6{!t/%3LQ!$\V'!u&%!s?'Mg02HBS6|Q3OO1S6}!sF2SQ6|Q3NQ6`Q6`Q1H!%_]-!$^Y-d!#RS$~!tK'I\S70Q3>g02K;g02LSg02N0!$xc0!$09&O1S7!$zC%fEO5g02OJS72fEg02PhQ2K!%R=$73!u|$BQ3CQ1[Q22!$n[$!$1#'74g02RE!%fF$75Q1HO5!vo,!x[,F!x[/F!x[5F!x[/F!x[SF!x[/F!x[3F!x[90Q6xfGQ!xH-Q6zfH!xC2!w]&H!x>;HQ3MQ!x11H!x1$!w]%Q!wX$Q!w1+HO5Q72fHQ73Q74Q!vP9zfI!tT9I!tT;I!tT5I!tT>I!tT%I!tT9!w|,J!w|/J!w|5J!w|/J!w|SJ!w|/J!w|3J!w|<zfK!v=9L!v=;L!v=5L!v=>L!v=%L!v=>!sj$M!t>;M!t>5M!t>>M!t>%M!t>7!wS,N!wS/N!wS5N!wS/N!wSSN!wS/N!wS3N!wS<!uS$O!v#;P!v#5P!v#>P!v#%P!v#<!sh$Q!s{5Q!s{>Q!s{%Q!s{5!vz,R!vz/R!vz5R!vz/R!vzSR!vz/R!vz3R!vzAS!ud5T!ud>T!ud%T!ud:!sf$U!sf>U!sf%U!sf3!vJ,V!vJ/V!vJ5V!vJ/V!vJSV!vJ/V!vJ3V!vJAW!uO>X!uO%X!uO7!sQ2Y!sQ%Y!sQ1!ux,Z!ux/Z!ux5Z!ux/Z!uxSZ!ux/Z!ux3Z!ux;!u:2[!u:%\!u:1g02SbQ6ug02U?!#={$!%8^&4Q1HQ2GQ66O8S76!#Kh$]!#ii$VWS77Q76f0O2Q6jQ3!%_Y&73f!$ut$f1Q1JQ73Q1:!%fX$78O2S79O2O2S7:O1S7;Q15!s`,!%cZ%:!#r69AQ2XO1S7<!#qy2S7=O2S7>!tF0!sp6!sm$!%c,2S7?O2S7@!td%AO1S7B!td02G!s~,66!sM%CO1S7D!sM14!sM,2!sM&EO1S7F!sM03M!sM,3JQ26O1S7G!sU%HO1S7I!v11!%~81!#u;1A!vC1@Q!#u@?!uf&J!vF0!t0S!s>+!%cf$!t19K!s73LQ!xk%M!u`%NO1S7O!u`@!s+$7KO1S7P!sr1Q!yv1Q!$_A$7R!t%%SO1S7T!wa1U!wa-\!sM%UO1S7V!tPC!v$C60!tc'W!uh3!zi$Y!s:1Zf1O2S7[!u3,Z!u3&!td&]O1S7^!xpB!s|3_!x>=!s\'7X!tm3`!wW&a!tG%bO1S7c!vT1^!vT-!%$f$7dO1S7eQ4VO2S7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2Q7:g02WoS7oQ76Q73Q79f2g02YJS7pg02YkS7qQ76Q3y!#n?+!sM$O4S7rQ1wQ6AQ7qO1g02[?S7sQ!sV'O3O2O5!$/k~!$/ku!$/n;!$/d$7Q1[f3O2S7tO4S7u!$D_wsQ!$0-/!$W;&7WO1S7vO2O3g02[]S7wQ1!$YM-!yk$2!zC$S7xO1S7yO2Q5vO3O3S7z!$=K0!#Oy%{!$1''!ta?7{Q5}!ta&7z!tA&!zf%|!$<v+7S7}!$1s'7}!$1>H!s+$W!wD,!#9h'1Jf0Q7vO2Q1{Q7yf1!{P%~f2!{c%2!}^$~!tU$O!#Ai%!s`+1!s`/!sE$S80f3!s`%3Q1JQ80!s`+!$;7:f0fOQ1>Q2KfMO!u7%!$2?~!$2?q!#>2&!vM+!#=w%81eQ81ef1O7i2a2Hy!wH$aQ7;eQ6jQ7BQ7nQ7AQ!~p&>Q7@f2Q7p!~6'!%&g%!~k,>Q7@O4S82!~k-Q!~f,!sV%!~k~!~k}!~h368!~N~!~H'7=O2!$;X3!sf@v!}S,!sl,?!$Nj,O7S83!}P+83!$;hP!|e&f0!ti$!#:r-f0!t6%!}4/f1!sM%!}\-f1!sM+!$<<6fO!|p%!$<1~!$<1w!|p%>!|p-!#F'$84eQ84!|p$!|j'B!|j%DQ7mQ7C!|j&2GQ66!|j25fO1S85!|m,!#I\$4S86!|m885!#<U~!#<U~!#<U2!#<;yE!|X0S8!|[N7{Q!$Pu-7S88!|S,8!#:}]f0f1O2S89!|W+2!$N^%!|W'f1f!y`$:!|R+3!$Jv$8;!#:P@p,1BfOQ2G!#:Q~!#:Q~Q2G!|_,!#O=%8<eQ8<!|_0D!|_%FQ7lQ7E!|_'4Q2!|_1}!|W-4Q2!|W$=!#:F8}!|W~!|W~!|Wn8!#9_P7{O3S8>!|,-?!|,,?!|,\!{|-0!#CA$!{{%!{r-1f3!#C@BQ1HfOQ24!{m~!{m~!#W]$!{m+!#W]%8@eQ8@!{m0F!{m%IQ7kQ7H!{m&3MQ7G!{m/5f!{m,!sC$O4S8A!{m85f!{m~!{m~!{m~!{m9!#MP'O7S8B!{_,B!{_cf!{X3f3!{QB7GfOQ3M!{Q~!{Q~!#_a$!#Ay+!#_Y$8CeQ8C!{Q0I!{Q%OQ7jQ7N!#Ke&Z!#bu5!#]-18D!#8a/z!#L%,ZQ8DO4!#8^8z!{o%S8E!%1A~!%1A~!%1A~!v]$JO2!$pQ1!#BiB!#95'!sg%LO2Q!#V@/!%1>C!tdFZO2S8F!%2z08G!tjH!sg$8D!%1f,S8H!~/C!}u&19Q7Jf0!{/%0Q!#e$$Q15Q!#b5&!s~$2S8I!~%/f0fOfMO2S8!|^%!#Lm~!#LmwZ!}r,!uW'KeQ8K!}r0O!}r%TQ7iQ7S!}r,!}Q$!|o~!|o~!|o~!|o,QO2S8L!|rZ8L!#aR&dO2S8M!|u7!{DPQ!{D-R!{D$!{21Q!{&~!{&y!zi6T!zi%VQ7hQ7U!#Jw&UQ2\!#9</{!#Jw,UQ2\O4S8N!#9?8{!#^:~!#^:~!#^:h!#JtQ!%'<%!%'1$YO1O3!#T0/O!zy,O!#]]R!#Jx-Q2[!#Jy8!s?+!#]A:U!#]A~!#]A~Q2U!#Jq,!#u/$8PeQ8P!{g0V!{g%^Q7gQ7]!#7R~!#7R~!#7Rp!#>}I!#6u$FQ!#6jeZ!#6j,\!#6j~!#6j~!#6jB^!z%%cQ7fQ7b!#>U~!#>U~!#>U~!#>U8_!#HFb`!#HF;!zcP_!zc-a!zc~!zc~!zcEc!zc%eQ4VQ7d!#>O&^Q2d!#>O/|!#>O,^Q2dO4S8Q!#>O8|!#>O~!#>O4!{9/!{Q/!#>O~!#>Onz!#>?/R!zi,R!#>?`c!#>?:c!#>?@^!#>?~!#>?~Q2^!#>?,!$2X$8SeQ8S!{W0eeg02\@!%M/$!s$3Q77!$yE%7r!s/&82!s/'6!s/'=!s/'A!$yr27JQ7MO4!s=4QQ7R!s=+8N!sF4ZQ7\!s]6_Q7a!s],QQ54Q4=!#Dc%!s$4f1O2eQ77Q6u!s1$i2b2Hx!um$bi2c1!s1%cg02\\Q6uQ76O2efUO6Q6tQ!$A\'O3Q56g02^3S8TO1Q6!zs%6!%4Y$8UQ8!$}d${f4f3f2g02_2S8VQ3kf1f0!{2$!sE%5!sG%O4!s3&!#rD$!$Yu$3kf2O2O1O2!$qj$S8W!zM%!t%/f1!sb%4f3!#sJ$!sb+1!sb&0!$g%$!t:&Q!tT%2f1O3O4!%6Q%8XQ8WQ6{f6!tR$!sI%3f2!sI,g02_O!t@'f0O5f0n20!'3J&12!s-%0i2d3bs!$bF$di2e3bs!%p'$ei2f1!&&Z$fi2g1m!s1$gi2h4seg!%2Q$hQ56Q!vm-!ve%8!%D\$d!s+$e!s+$f!s+$g!s+$hf0Q6Mf_!$MK$!$QJ'Q6j!$JA%_!$Me'!s6'1JQ3M!vF+Q6}O2O1S8YO2!$R1,f;!'5H%3OQ1[!sb&`!sb%f0!sQ0!u3$2g02`j!sW$L!sW-f0!sO4f?Q3Pp+01UO6Q8Yg02aFQ3Og02be!%{?-!%cr~!%cr~!%crc!#8f?q!#A'1A!%CrK|!#aD1Z!#90G!%dk,!%N/$0!%Cj,^!#}Y$[!#8t38f0Q1g!x<+p+01F!#8~~!#8~w!#HH~!#HHn!z84!%J}$!z=,!y,C}Q8M!yg+!y$9!&4l&dO2f!%wr$!x6~!x6qO4O2O6O4O6i2i1!t'%i!#4N%^Q3M!#8=$!#6;-O3O4g02cF!%5g+!%iU&66!%z7~!%z7t5VQ!%uL,kO!%uL~!%uL|5`p+03Ffefdf_Q3>f1fSfGfCf0f7f2f3g02d`!&I;1p+01bO3p,2kcffOI!$]a%_!$Zo$!s3%`!$]n-`O2S8\Q!$]q1`O3S8]Q!$]t'`!$]t+S8^Q!$]wG`O5S8_Q!$]z'`!$]z2!s7,O2S8!tW$aO2S8bO2S8c!$`~$jQ8\Q8cfP!s1$]Q8bg02f>!tx+!#Bx$`p,3WM0fTO6!sN$^Q8afL!s1$_Q8`Q6@g02gZS8d!u'<g02i3S8eQ6?f!%d=$1tQ6B!%62&1Q6BQ1ZQ6Bf0!uV&2O1O3i2j1!'_8$jp,5PRES0f1f0O2fbf1O1f4f1g02i]!|b~!|b~!|b/!#>'A!&$h$!&6W$5MQ5NO4S8!&5v%!s+$!#VH0!}U-nO!&#{~!&#{~!&#{~!&#{~!&#{2[Q5KQ!ws=!#AH$Q5]Q!%}e~!%}evp+03IfhfgQ!~7%1O2!~5$Y!~e0YQ8df0!~m$!%Jm$66!sV&2O2S8gO4i2k1l!u}$k!sf$\!#3B/\Q!#3^/f0!sg$g!#Ip%k!t%/p,8E_framesO6Q!&UN'p,6E_liveO6O>O2O!w?%!%ms$fQ8_eg02k9!#3J+p!&&A%!&uB-f`fTO8!#7V&!$@B&Q6j!#6}%a!#6l'S8h!#7$%!s:/ig02lYS8j!s?%24Q3KQ26f0!{O~!{Ow1!$7yp!#K^F!$JA+k!%tp:5!%||b!%u%,qO3S8lQ5F!$9@+!$/c`!%v1-EQ5vO3S8m!#h/G8mQ5FQ!$CP,O!$LKO!#N&0[!#N0/1!%t^+1Jf2!%k,$3!$LT'!%uE$f3O2S8n!sM%8n!s:%4!#`S1!%tA<!#No&!%6:+Q24p+01H!'37$!&E&$!#Ij~!#Ijp7!#C8+!}x&O4!s6+!~,$!%AU0b!sK2b!sK'!#3:%cQ3!v6%4!%@5'd!sY2e!sY+!#3@$fQ3KQ1J!s_'2S8o!#3L~!#3L~!#3O7!&2D/pf2!&2-,1Q7tO!&2#D!~CH!$M8$p!$k?,MO2S8q!~N4!#4{mP!#3Y1!#4x86!#4x0!t7V!#3;$!#{y%m!ua&r!#3vHr!#4Y/8q!#m7,!#4%UX!#4/6!%x$&1f2!#3x-!%@\&f3O2!%T3&!#3{&Q8nf4O2S8s!#48%s!#48$5!#48KX!#4>'5^Q1Hp,1n!#4B13j!&AK$!&R5$!#4B~!#4B{!~z$8o!#3B'fQ!~{$!#4B0g!sK2g!sK'!#4B%h!#4B4i!sY2j!sY'g02n3fk!sX&f1O4i2l2_H!xe$li2m2X!#i+$m!#Ns$n211!#iS'!s/&!u=$fi2n1!yD%n!sc%!sW'0!sW:Q8heg02oP!#6{&!xA%!'vM$\Q1J!'pA&dO2S8t!+%80!s:$uO!'gA%1!'vs%f0Q1^O!#DD$2S8v!st'^!sH+!t$%f0Q!sc-!sX+!sU;!%s{%S8w!sX5!&uA$^O2S8xQ8ug030kS8y!&c}-!#ag~!#ag~!#agV5!#6~+!#MG8!#ag&e!#ag~!#agxS8zfk!%xm,!y7%eQ1{f0!%PS$!y++}!y/'{!s2$dO2O2O4S8{O5O6Q8tQ8y!&pi$Q8zp+031Q!sA&1\Q3K!sW$g032BS8|!'Aj-!#od~!#odq!ycCg032cS8}!#;cUMg033GS8~Q5|!#:z&6!#ho;!wm&d!}l$g033nS9!#9`%!#i$~!#i$y6!#DT~!#DTq!&BF?!#Di$bQ55Q5c!&R10xQ85O1S91O2!s?'!&RS1|!s@,!s7%{!s7'g034K!s-%54!t4$!'}5H!+$]<S92O!tX$!&T:'yO1!%#+$iO3S9!$%x'Q!&Ss0S94!#G98!s+/!&S<%9!%4k%8O2S95O4f9Q5pO4!&T8'7tf9!sY'of9!&Rt-!&Se:m!s{+9O2S96!s{%!#HX'9!sT1n!sC3!t//S97!#I%`t!#Ei,!#Hy$aO2S98!$xP-S99!#I%Y!#VQ<;O6O7S9:!#VT`!#:v$!%7B'a!xl$!u'';!t&a!%8m0!s%KA!s%RU!{B;!s$KS9<!$AL%!u}%bO2S9=!u{+>!#ZUe9=!&PX&DO2S9?!%0t%!&W+&S9@!t3`9=!u5,2fO2S9A!t$+B!u5gAQ!%>0$62!$Sl/1P!~j%C!#3$$!$&G-9D!#QZv!&UV12>!zm-!|6;<!|6%E!#S:|!&V~C=!tQ%F!$-2N!#_h'!&Vc0!#RD[Y!s+$Z!s+$[i2o4__x8!s4$oi2p4__x9!s4$!&>9$!s@%\i2q4__p!#D$$q!#;<G19f2Q8;O2S9!+T:'ef2O2S9Hf:O2S9IQ6!s=$9<!s6%J!#Sw%;!|+$f6O2S9KQ19f<f!sm$!'/u$Jf<Q1{f:Q!+Au$!sM%M!t0'Qf<O2fAO2S9N!#T^1<O2fCO2S9O!$14$Q1Jf9!tH%PO!&W=P!#TtH!&WI4o!s+$p!#U:$!s+$\!s+$qf0Q1F!&W^&KQ2<Q1zQ1H!#xr$BQ2G!#bw2E!#b|&3:p+03>p+03Bp+03Jp+03Vp+03ap+03mO!#C6$!$E>~!$E>q!'4_$KO2e!$:b~!$:b~!$:bL!&w7+!$9GQ5\Q!$9/6!#w@~!#w@wfAO8Q8ieO4i2r2C!t+%r!$JK+i2s4ART'!s>$si2t3SH!'/`$ti2u3MU!s@%ui2v2PC!vA$vi2w2DR!s2$w!#Z='!$EC$1!#Z=-012ii2x3RZ!#[C$x!#[C1!sS6y3RZ!$Ei$y!#[?1!sS6z2US!s2$z!sRE{2HL!s2${!tSE|2HD!s2$|!s~=!vZ%}2TF!sP$}i2~3ST!&N~$~!v3D303MI!sS$30!sSE12WM!sR$1!sRE22MU!sR$2!sRE33RS!tS%3!v3+!sS:!s+$]!v,712c!sL1^Q14Q18!+Vu$!&IZ%p,2Σf1!&I\'1!sB-Q5af2!s@+!$M'%!s]/3!sC+4!$JX$!s]+5O3S9Q!sC&5O!+XT%g035]S9R!$#L&1!&]u$377Q4<Q6@Q6@O2S9Sg037bQ!s-$8=g039SS9Tg03:IS9Uf6O1O1O3g03;@Q5a!&V4&6<Q56Q9SO1S9VQ9!+Lf$ZQ9Vg03<YS9WQ9Uf7!#Fl$XQ8V!t-%=SQ6MO1f0O3!&-2%3>QS9YQ9SQ9SQ!&N6'8eQ6?g03?2!tv%!sW$2S9!%o;%!#b''!sN$Q3=!sL1!&x9$Q!+fm'!sT'9Z!s?29Q10Q9[!#k8+JQ9<!sJ%!s<%!s9%[Q!tG$2p!#j|$!s$%i342iv!yL$4!&K'&3wQ3CQ9Sf0O2Q3z!s~'g03?O!xv%!#KbB7x!#JS92!vL%@H!vg%@ag03A]f7O1g03BT!w4+O2Q9XO3Q!vr+!s/$g03CK!tP$!w_%8!xC%!u4%Q9!se-3!uX/52rx!sJ$5!uA-Dcg03F<Q!y2+!sA,G3f6O1Q1Jg03HPf0O2O2g03IhQ5af6!t$,!|-$2f1Q9R!yi$g03K@!ze$!',v3O6g03Lb!{L%2eQ9Qef0O4i362HP!tj$6i372H!~w%7!~K20!}v80O:Q6ne!|Q$ZQ6Y!$ZI&o!$/G+O3S9\Q!&U{&!&[U&!$0~'!&[W-9]!y{+g03N8S9^!+TY-Q!s5&!sV&1S9_O3S9`!s~'!sS-!&[m09a!z{,!&_s%!$Am&kcO2S9b!&[|$9cQ6qO2S9dO2S9eO2S9fO!$3=8!ud1!zt$6p!#e=%kQ1wQ6YQ6pO2!$2G7Q6jQ9]Q9f!$3X7!vA$!$3@%!u9'!s~-!sU/O2!$3f:6jQ9`Q9e!t0$!vU/!s4$!v$$9^!{,%_!t,/1[Q9_O2!vh,p,5E_lay!sz&aQ9d!sz;6^f0!w?0!u+-!x$0!t,=cQ6q!u?$creditQ6j!'Vp&KO2S9g!#43/!&<h&9h!'pO$9iQ2JQ8oQ69O2S9j!&vJ~!&vJp!#N\G!#`E,!#^6D!#]KD!#\lD!#\2D!#YWD!#XlD!#X4D!#W6D!#UxD!#ToN}!#To~!'+$%!$JW$!#T_/!s+$!#TWH9GQ!#T9$9JQ9KQ9LQ9MQ9NQ9O!|=&!#R}~!#R}ufNfQ!'An$+02Hp+02Lp+02Tp+02`p+02kp+037!#Rw~!#Rww9geQ6jQ9iQ9j!$##/2:Q1iO!$:x$Q!#~M?!sM,!#~MB8w!sN48xQ1if5O6Q2:p+02;O6Q9hQ!#wb2!#~G~!#~G~!#~G4!#w]V5qQ!#wXPe!#Fu$!#wS~!#wS~!#wS~!#wSxQ!#5a=!s%+!#wY:!s%89!#J'%S9k!#J8/!sb/9k!s7285!#xF5h!t>1zO2Q9!$yv/Q!'Kq8!#vy<nf<!#uI,<Q5m!#vo,!#vj'4!s1'7Q1[f<O2!s\/!s^%!s4-!t=8!#x2%<!sj&:O2!s^%!sD$95!s?+;O2!sk$3!s_5!sQ%6!t<1O!'LBE!#vS_!~+@vQ5!'_:'f!%TB,!#mZv7{!#o:,@Q7<!#o:E>!$Ouc!$Og$!'O+,!sr^!#s'%8!';W+!%Gp-!$m1%!t5k!#r[+7O1O2S9lQ!'M#'!'NTh!wV$9l!srJ!#{kb!uK-2aO2Q9?O3S9m!uFns!t637<O2S9n!wm1@!%-z$Q!'SX&9m!tKnEQ5r!'TW/!yH%n!#yM%!xB&OO2S9oQ!#yE&!#{w$8!'ThN!#yI\!$J^H5r!~w-W!~wO!}B@p!}BQ!u\:!#318?O6!tLA9o!tL$!'nP6!u'@r!%c>+!$'jR92O1!s$AS9p!v|,8!s$=!#M`pi385__x10pB0138i39!s5$1!s5$9i3:!s5$2!s5$:p!#N5-!#?IL19!%62$4!&&V%Q15Q9H!$]%%fO!&&f+4f=!'Ri'!sW%1eO2!&z,$!s7$8!#Hy$2p!s8+?!'Sm$8O!'Sm&@O2!'=m%@!sK+@!#|U$;!s7'!s:&!,:m,fA!sI$!sX+:!sd%!sP$AQ1{f?!#|s%!}T%!#f,'QfA!sZ$fA!|'%!sf'=f>O2f!t/$5fJQ19fB!'sP&!'6r$1Jf>f?O2!t6$9p!#Q,]!#QKw38!s+$9!s+$:!#Q]-f0Q1?Q3p!+?0+!'V<$!#Q`4!$T@2fNfQfTf\p+01Tp+01dp+01h!#Qw'Lp+02Pp+02\!#Qr&2o!#Qw$!#I%$!#Qw~!#QwqjeO4O4Q6qe!#x/+!#eF&YQ4>g03OO!#eN-[Q1qg03Pgg03R@f0!&s'$9qg03R]g03T9S9r!#ho&O2Q23g03UM!v{%O3Q!sC&f0O2!,K80i3;2c!#sb$;!t5%Q56!#58$!t+$VeQ!&t,%Q!,Ge%!sj5!sd%g03WD!u#&g03X]!s2,Z2!s2,[L!s2,\`!s2,^4!uc'3>g03_H!sA,`!sq-b!sq-cG!sY'9bQ9!#iv,OAS9sO1!#j=3Q!s<%!'K&6!#i|$!sG$S9t!#f?%!#iy+9t!'Ju8Q6_!s{&aO3Q!'AN-eQ6r!s&$!#}U%3<5Husp'pB213<i3=4H!s4'=i3>2W!z/$3>i3?5HDinv!s5$?i3@3RZ!y[$3@i3A4RZ16!s4$Ai3B2R5!wC$Bi3C2R4!s2$C!#myBi3D2R!#pi$D!sREE2R!#8,$E!$Z?>!sR%F2R!#8h$F!sR?2!sR$G2Q8!sR$Gi3H2Q7!s2$H!t^EI2Q6!sR$I!t^EJ2Q!v>%J!sREK2Q!v^%K!sREL2Q!v^%L!#|}'!sR<M2Q!v^%M!sREN2Q!v^%N!sR?!v^%O2DT!sR$Oi3P3DN!t3%P!v_EQ3OK!~O%Q!u`ER2DI!sR$R!sRES2OK!sR$S!xlET3G2!ua%Ti3U3G2!#3K$U!u5EV3G19!sS$V!sSEW3G1!y|%W!u6EX3G1!zE%X!sSEY3G1!zF%Y!sSEZ3G1!zG%Z!sSE[3G1!zH%[!sSE\3G1!zI%\!sSE]3G!#C1%]!sSE^3G!#Cm%^!sSE_3G!#DQ%_!sSE`2G!x/%`!sREa2G!x-%a!sREb2G!x,%b!sREc2G!x+%c!sR'!}L=d2G!x'%d!sREe2G!x&%e!tREf2G!x%%f!sREg2G!x$%g!tREh2G!x#%h!s~?!}>%i2K7pB213ii3j2FP!s2$j!sp$li3k2K!up%k!tpEl2K!up%l!tpEm2K!up%m!s~En2K!up%n!sREo2K!up%o!upEp3Hc!sS%pi3q2!s2&qo").
Qed.

End Post.

Lemma aclient_split : forall Σ m sp x, ART_A Σ m -> aclient (live Σ) (frames Σ) sp x -> sp <= x \/ x < l_ACEIL (lay Σ).
Proof.
  intros Σ m sp x HA Hx. pose proof (rta_sp0_win Σ m HA) as SW. unfold l_ACEIL, rtA_sp0, STACK_WIN in *.
  destruct Hx as [H|[H|[H|[H|H]]]].
  - left; lia.
  - right. destruct H as ((lo & hi & Hin & Hlh) & _). unfold CLIENT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]); destruct Hin.
  - right. destruct H as (p & n & Hin & Hpx). pose proof (rta_live_range Σ m p n HA Hin) as (_ & X & _). unfold rtA_sp0, STACK_WIN in X. lia.
  - right. destruct H as (f & k & Hin & Hfx). destruct (sep_frame Σ m HA f k Hin) as (Y1 & Y2 & Y3).
    pose proof (geo_grant Σ m HA (l_FSB (lay Σ)) 0xb09000 ltac:(unfold startup_grants; right; right; right; right; right; left; reflexivity)) as (_ & _ & G3 & _).
    unfold l_ACEIL, STACK_WIN in G3. lia.
  - right. destruct H as (f & k & Hin & Hfx). destruct (sep_fshad Σ m HA f k Hin) as (_ & Y). unfold K_HIGH_SHADOW_hi in Y. lia.
Qed.

Section CoreMiss.
Variables (Σ : rtsA) (PMc : Model -> Prop) (mX : mem) (B : Z)
          (gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word)
          (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (tr : list Z) (tb : list word) (j0 : list byte)
          (Σ0 : rtsA) (kc : Z).
Hypothesis RF : refill_stmt.
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis Hn : 1 <= n <= 64512.
Hypothesis Hlive : Z.of_nat (length (live Σ)) < LIVE_MAX.
Hypothesis HPR : pot_room Σ.
Hypothesis Hkc : MEMK * MCOST_PRIM <= kc <= credit Σ.
Hypothesis E_live0 : live Σ = live Σ0.
Hypothesis E_frames0 : frames Σ = frames Σ0.
Hypothesis E_lay0 : lay Σ = lay Σ0.
Hypothesis E_credit0 : credit Σ - kc = credit Σ0 - mcost n.
Hypothesis HA : ART_A Σ mX.
Hypothesis MI : mem_inv asegs mX.
Hypothesis ST : stk asegs mX lo (B + -144).
Hypothesis LOW : l_ACEIL (lay Σ) <= lo.
Hypothesis LOR : lo + 0x1000 <= B + -144.
Hypothesis SPT : B + 16 <= USTACK_TOP.
Hypothesis SPT2 : B + 2144 <= USTACK_TOP.
Hypothesis SPA : B mod 16 = 0.
Hypothesis Htr : In tr T_MAIN.
Hypothesis Htrl : (1 <= length tr <= 5)%nat.
Hypothesis TRC : trc_cells B tr mX tb.
Hypothesis AFC : af_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A mX j0.
Hypothesis Hca0 : ca Σ (ClassID (needed2 n)) = [].
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation c := (ClassID (needed2 n)).
#[local] Notation P := (pc_addr (l_T (lay Σ)) (ClassID (needed2 n))).
#[local] Notation Σr := (refillΣ Σ (ClassID (needed2 n))).

Lemma cm_cls : 1 <= c <= 30 /\ 1 <= needed2 n <= 65536.
Proof using Hn.
  clear - Hn. pose proof (tl_cls n Hn) as (K1 & _ & _ & _ & _ & K6 & _). pose proof (tl_fp n Hn) as FP.
  assert (E : needed2 n = needed n) by (unfold needed2; rewrite FP; lia). unfold from_primary in FP. apply Z.leb_le in FP.
  split; [exact K1 | lia].
Qed.

Lemma cm_ca : ca Σr c <> [] /\ Z.of_nat (length (ca Σr c)) = MaxCount c / 2 /\ ca_init Σr = true.
Proof using HA Hn.
  clear - HA Hn. pose proof cm_cls as (K1 & _). pose proof (refillΣ_facts Σ c) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CI & _ & CA & _).
  pose proof (ART_wf Σ mX HA) as (_ & HR & _). destruct HR as (HR & _).
  pose proof (refill_ca_len (pr Σ c) c K1 (HR c ltac:(lia))) as LEN. pose proof (MaxCount_range c ltac:(lia)) as (M1 & M2).
  assert (M3 : 1 <= MaxCount c / 2) by (apply Z.div_le_lower_bound; lia).
  rewrite CA. split; [intros E; rewrite E in LEN; cbn in LEN; lia|]. split; [exact LEN | exact CI].
Qed.

Lemma cm_evtA : exists mc cs, evt asegs (comballoc_miss_A_post (Z_to_bv 64 0x36d54) (Z_to_bv 64 (B + -144)) gp (Z_to_bv 64 tpA)
      (Z_to_bv 64 (Z.b2z (from_primary n))) (Z_to_bv 64 n) (Z_to_bv 64 8) (Z_to_bv 64 (needed2 n)) (Z_to_bv 64 (rz_size n))
      (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) F fc T c P lo mX
      (fun m' => pc_cells m' P 0 mc cs))
    (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX).
Proof.
  pose proof cm_cls as (K1 & K6).
  pose proof (ART_cache Σ mX HA c ltac:(lia)) as X. unfold pclass_rep in X. rewrite Hca0 in X. cbn [length Z.of_nat] in X.
  destruct X as (PC & _).
  exists (if ca_init Σ then MaxCount c else 0), (if ca_init Σ then ClassSize c else 0).
  assert (GT4 : T_ok (l_ACEIL L) T).
  { pose proof (geo_grant Σ mX HA T 4096 ltac:(unfold startup_grants; do 2 right; left; reflexivity)) as (T1 & T2 & T3 & _ & T5).
    unfold T_ok, img_hull_lo, img_hull_hi. unfold SEGTOP_A in T5. split; [lia|]. split; [exact T2|]. split; [exact T3|].
    split; [unfold USTACK_TOP in SPT; lia | exact T5]. }
  assert (RS : 0 <= B + -144 < 2 ^ 64) by (pose proof (rta_sp0_win Σ mX HA); unfold l_ACEIL, rtA_sp0, STACK_WIN, USTACK_TOP in *; lia).
  unfold core_entry.
  apply (comballoc_miss_A_spec (Z_to_bv 64 0x36d54) (Z_to_bv 64 (B + -144)) gp (Z_to_bv 64 tpA) t0 t1 t2
           (Z_to_bv 64 (Z.b2z (from_primary n))) (Z_to_bv 64 n) a4 a5 a6 a7 (Z_to_bv 64 8) (Z_to_bv 64 (needed2 n))
           (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7)
           (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6 F fc mX (l_ACEIL L) T (needed2 n) _ _ lo).
  all: rewrite ?unsigned_lit by exact RS.
  1: exact K6. 1: exact PC.
  1: destruct (ca_init Σ); [pose proof (MaxCount_range c ltac:(lia)); lia | lia].
  1: destruct (ca_init Σ); [pose proof (ClassSize_range c ltac:(lia)); lia | lia].
  1: exact GT4. 1: exact ST. 1: exact LOW.
  1: pose proof (rta_sp0_win Σ mX HA); unfold kHighShadowEnd, l_ACEIL, rtA_sp0, STACK_WIN in *; lia.
  1: lia. 1: unfold USTACK_TOP in SPT; lia. 1: exact MI.
Qed.

Lemma cm_evtB : forall (m2 : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
  ART_A Σr m2 -> mem_inv asegs m2 -> stk asegs m2 lo (B + -192) ->
  rw_cells asegs m2 (B + -192) [C8 (Z_to_bv 64 (rz_size n)); C8 (Z_to_bv 64 (needed2 n)); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 n);
                                C8 (Z_to_bv 64 (Z.b2z (from_primary n))); C8 (Z_to_bv 64 0x36d54)] ->
  af_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A m2 j0 -> trc_cells B tr m2 tb ->
  evt asegs (tail_post Σr m2 B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo tr)
    (MS (mkR (Z_to_bv 64 comballoc_retR) (Z_to_bv 64 (B + -192)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 c) (Z_to_bv 64 P)
             (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 8) (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 INST) (Z_to_bv 64 n)
             (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6')
        F' (ret_pc (Z_to_bv 64 comballoc_retR)) fc None m2 (seg_rom asegs)).
Proof.
  intros m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' HA2 MI2 ST2 FR2 AF2 TR2.
  pose proof cm_ca as (Hca & Hlen & Hinit).
  pose proof (tl_cls n Hn) as (K1 & K2 & K3 & K4 & K5 & _). pose proof (tl_fp n Hn) as FP.
  assert (K6 : 1 <= needed2 n <= 65536) by exact (proj2 cm_cls).
  pose proof (tl_entry Σr m2 n HA2 Hn Hca) as (E1 & E2 & _).
  assert (LOWr : l_ACEIL (lay Σr) <= lo) by exact LOW.
  pose proof (tl_geo Σr m2 B n lo HA2 Hn Hca LOWr LOR SPT SPA)
    as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19 & G20 & G21).
  pose proof (tl_apart Σr m2 HA2) as (A02 & A03 & A06 & A07 & A23 & A26 & A27 & A36 & A37 & A67 & TS & XS & TP & XP & DS & BS).
  pose proof (geo_prb Σr m2 HA2) as (P1 & P2 & P3).
  change (lay (refillΣ Σ (ClassID (needed2 n)))) with (lay Σ) in *.
  assert (E6 : 0 <= last (ca Σr c) 0 * ClassSize c < 2 ^ 32).
  { pose proof (ART_wf Σr m2 HA2) as (_ & HR & _). destruct HR as (HR & _).
    pose proof (HR c ltac:(lia)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & W11).
    split; [apply Z.mul_nonneg_nonneg; lia|].
    assert (last (ca Σr c) 0 * ClassSize c + ClassSize c <= ClassSize c * Z.of_nat (length (r_st (pr Σr c)))).
    { replace (ClassSize c * Z.of_nat (length (r_st (pr Σr c)))) with (Z.of_nat (length (r_st (pr Σr c))) * ClassSize c) by ring.
      replace (last (ca Σr c) 0 * ClassSize c + ClassSize c) with ((last (ca Σr c) 0 + 1) * ClassSize c) by ring.
      apply Z.mul_le_mono_nonneg_r; lia. }
    lia. }
  pose proof (ART_cache Σr m2 HA2 c ltac:(lia)) as X. unfold pclass_rep in X. rewrite Hinit in X.
  replace (if true then MaxCount c else 0) with (MaxCount c) in X by reflexivity.
  replace (if true then ClassSize c else 0) with (ClassSize c) in X by reflexivity.
  destruct X as (PC & chs & CH1 & CH2 & CH3).
  pose proof (ART_consts Σr m2 HA2) as ((SBC0 & _) & _ & _ & _ & _ & _ & _ & ICR).
  destruct ICR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & St & _).
  assert (SBC : rw_cells asegs m2 i_spacebeg [C8 (Z_to_bv 64 SB)]) by exact (rw_cells_app_l m2 _ [C8 (Z_to_bv 64 SB)] _ SBC0).
  assert (STJx : exists v, rw_cells asegs m2 (cstat_alloc T) [C8 v]).
  { unfold cstat_alloc. destruct (stk_split asegs m2 (T + 2768) (T + 2784) (T + 3168) St ltac:(lia)) as [_ Y].
    destruct (stk_split asegs m2 (T + 2784) (T + 2784 + 8) (T + 3168) Y ltac:(lia)) as [Y8 _].
    destruct (stk_CB m2 (T + 2784) 8 Y8 ltac:(lia)) as (bs & Hb). destruct (word_of_stk m2 (T + 2784) (T + 2784 + 8) (T + 2784) Y8 ltac:(lia) ltac:(lia)) as (v & Hv).
    exists v. split; [exact Hv | exact (proj2 Hb)]. }
  destruct STJx as (stj & STJ).
  assert (HT : T_ok (l_ACEIL L) T).
  { unfold T_ok, img_hull_lo, img_hull_hi. unfold SEGTOP_A in TP. split; [lia|]. split; [exact G9|]. split; [lia|]. split; [lia | exact TP]. }
  assert (HSB : SB_ok (l_ACEIL L) SB).
  { unfold SB_ok, kHighShadowEnd. unfold K_HIGH_SHADOW_hi in G7. split; [lia|]. split; [exact P3|]. split; [lia | lia]. }
  assert (RS : 0 <= B + -144 < 2 ^ 64) by (unfold USTACK_TOP in SPT; lia).
  rewrite (ret_pc_even comballoc_retR) by (unfold comballoc_retR; lia || reflexivity).
  replace (B + -192) with (bv_unsigned (Z_to_bv 64 (B + -144)) - 48) by (rewrite unsigned_lit by exact RS; lia).
  eapply evt_cut.
  { apply (comballoc_miss_B_spec (Z_to_bv 64 (B + -144)) gp (Z_to_bv 64 tpA) t0' t1' t2' (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7'
             (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1)
             t3' t4' t5' t6' F' fc m2 (Z_to_bv 64 (Z.b2z (from_primary n))) (Z_to_bv 64 n) (Z_to_bv 64 8) (Z_to_bv 64 (needed2 n))
             (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 0x36d54) (l_ACEIL L) T SB c (Z.of_nat (length (ca Σr c))) (MaxCount c) (ClassSize c) lo
             chs (cpw c (last (ca Σr c) 0)) stj).
    all: rewrite ?unsigned_lit by exact RS.
    1: exact K1. 1: rewrite unsigned_lit by lia; lia. 1: exact SBC. 1: exact PC.
    1: assert (1 <= MaxCount c / 2 <= 8) by (pose proof (MaxCount_range c ltac:(lia)); split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia); lia.
    1: pose proof (MaxCount_range c ltac:(lia)); lia.
    1: pose proof (ClassSize_range c ltac:(lia)); lia.
    1: exact CH1. 1: exact CH2.
    1: replace (Z.to_nat (Z.of_nat (length (ca Σr c)) - 1)) with (length (ca Σr c) - 1)%nat by lia; exact (hit_w (cpw c) (ca Σr c) chs Hca CH3).
    1: exact STJ. 1: exact HT. 1: exact HSB.
    1: replace (B + -144 - 48) with (B + -192) by lia; exact FR2.
    1: replace (B + -144 - 48) with (B + -192) by lia; exact ST2.
    1: exact LOW.
    1: unfold kHighShadowEnd, SHB in *; lia.
    1: lia. 1: unfold USTACK_TOP in SPT; lia. 1: exact MI2. }
  intros ms (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & stj' & -> & MU3 & WM3 & MI3 & PC3 & ARR3 & STA3 & SBC3 & ST3).
  rewrite unsigned_lit in MU3, ST3 by exact RS.
  rewrite (ret_pc_even 0x36d54) by (lia || reflexivity).
  rewrite (hit_addr SB c (last (ca Σr c) 0) ltac:(lia) E6 ltac:(clear - K5; apply Z.mod_divide in K5; [|lia]; apply Z.mod_divide; [lia|]; destruct K5 as [q Hq]; exists (2 * q); lia)).
  apply (tl_p2a Σr m2 B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A F' fc n lo tr HA2 Hn Hca LOWr LOR SPT SPA Htr Htrl
           m3 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' tb j0).
  - eapply (munch_weaken _ _ m2 m3); [|exact MU3]. intros x Hx. cbn [outside].
    split; [pieceWr (W_tail Σr B n) Hx 0%nat|]. split; [pieceWr (W_tail Σr B n) Hx 1%nat|]. split; [pieceWr (W_tail Σr B n) Hx 2%nat | exact I].
  - exact WM3.
  - exact MI3.
  - exact ST3.
  - apply (af_transport B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A tr Htrl _ m2 m3 j0 AF2 MU3 WM3).
    cbn [disjoint_from]. unfold cstat_alloc, pc_addr. split; [lia|]. split; [lia|]. split; [lia | exact I].
  - destruct TR2 as (T1 & T2 & T3). split; [|split; [|exact T3]].
    + apply (rw_cells_transport asegs _ m2 m3 _ _ T1 MU3 WM3). cbn [cells_size csize Nat.add disjoint_from]. unfold cstat_alloc, pc_addr.
      split; [lia|]. split; [lia|]. split; [lia | exact I].
    + apply (u64arr_transport asegs _ m2 m3 _ _ T2 MU3 WM3). cbn [disjoint_from]. unfold cstat_alloc, pc_addr.
      split; [lia|]. split; [lia|]. split; [lia | exact I].
  - pose proof (ART_chunk Σr m2 HA2) as (Pch & _). destruct (Pch c _ CkIdle ltac:(lia) E2) as (_ & SH). unfold pshadow_idle in SH.
    apply (bytes_at_transport asegs _ m2 m3 _ _ SH MU3). unfold farun. rewrite repeat_length, Z2Nat.id by (apply Z.div_pos; lia).
    pose proof (tl_shad Σr m2 B n lo HA2 Hn Hca LOWr LOR SPT SPA) as (S1 & S2 & S3).
    cbn [disjoint_from]. unfold cstat_alloc, pc_addr. change (lay (refillΣ Σ (ClassID (needed2 n)))) with (lay Σ) in *.
    unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SHB in *.
    split; [clear - S1 S2 S3 TS G8 G10 K1; destruct TS; lia|]. split; [clear - S1 S2 S3 TS G8 G10; destruct TS; lia|].
    split; [clear - S2 S3 G17 G18 G19; lia | exact I].
  - pose proof (tl_dep Σr m2 tr HA2 Htrl) as (OK & _).
    apply (depot_rep_frame _ _ _ _ _ _ m2 m3 (ART_dep Σr m2 HA2) OK MU3 WM3); cbn [disjoint_from]; unfold cstat_alloc, pc_addr;
      change (lay (refillΣ Σ (ClassID (needed2 n)))) with (lay Σ) in *; unfold apart, SEGTOP_A, SHB in *.
    + split; [clear - TP G8 K1; destruct TP; lia|]. split; [clear - TP G8; destruct TP; lia|]. split; [clear - G17 G18 G19; lia | exact I].
    + split; [clear - TP G8 K1; destruct TP; lia|]. split; [clear - TP G8; destruct TP; lia|]. split; [clear - G17 G18 G19; lia | exact I].
    + split; [clear - A26 K1; destruct A26; lia|]. split; [clear - A26; destruct A26; lia|]. split; [clear - G14 G18 G19; lia | exact I].
    + split; [clear - TP G8 K1; destruct TP; lia|]. split; [clear - TP G8; destruct TP; lia|]. split; [clear - G17 G18 G19; lia | exact I].
    + split; [clear - TP G8 K1; destruct TP; lia|]. split; [clear - TP G8; destruct TP; lia|]. split; [clear - G17 G18 G19; lia | exact I].
    + split; [clear - A27 K1; destruct A27; lia|]. split; [clear - A27; destruct A27; lia|]. split; [clear - G16 G18 G19; lia | exact I].
  - exact PC3.
Qed.

Theorem cm_core : cps asegs (ASTA RTA Σ PMc (eq (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX)))
                            (core_post Σ0 PMc B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo mX).
Proof using RF FDO MST Hn Hlive HPR Hkc E_live0 E_frames0 E_lay0 E_credit0 HA MI ST LOW LOR SPT SPT2 SPA Htr Htrl TRC AFC Hca0.
  intros TT cf Hc Hk.
  pose proof cm_cls as (K1 & K6).
  destruct cm_evtA as (mc & cs & W1).
  assert (W1' : forall ms, eq (core_entry Σ B gp t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n mX) ms -> evt asegs _ ms) by (intros ms <-; exact W1).
  apply (cps_realizes asegs _ _ _ cf (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) _ _ _ (fl_ASTA_mat_stable Σ PMc MST) W1') Hc).
  intros c1 Hc1. unfold comballoc_miss_A_post in Hc1.
  apply AST_exI in Hc1 as (t0' & Hc1). apply AST_exI in Hc1 as (t1' & Hc1). apply AST_exI in Hc1 as (t2' & Hc1).
  apply AST_exI in Hc1 as (a4' & Hc1). apply AST_exI in Hc1 as (a5' & Hc1). apply AST_exI in Hc1 as (a6' & Hc1).
  apply AST_exI in Hc1 as (a7' & Hc1). apply AST_exI in Hc1 as (t3' & Hc1). apply AST_exI in Hc1 as (t4' & Hc1).
  apply AST_exI in Hc1 as (t5' & Hc1). apply AST_exI in Hc1 as (t6' & Hc1). apply AST_exI in Hc1 as (m1 & Hc1).
  destruct Hc1 as (HM & HPm & HPM & HZ). destruct HPm as (Hms & MU1 & WM1 & MI1 & FR1 & ST1 & _).
  assert (RS : 0 <= B + -144 < 2 ^ 64) by (pose proof (rta_sp0_win Σ mX HA); unfold l_ACEIL, rtA_sp0, STACK_WIN, USTACK_TOP in *; lia).
  assert (RS2 : 0 <= B + -192 < 2 ^ 64) by (pose proof (rta_sp0_win Σ mX HA); unfold l_ACEIL, rtA_sp0, STACK_WIN, USTACK_TOP in *; lia).
  rewrite unsigned_lit in MU1, FR1, ST1, Hms by exact RS.
  replace (B + -144 - 48) with (B + -192) in MU1, FR1, ST1, Hms by lia.

  assert (Hsp1 : rtA_sp0 Σ - STACK_WIN <= B + -192) by (unfold l_ACEIL in LOW; unfold rtA_sp0; lia).
  assert (MUC : munch (W_client Σ (B + -192)) mX m1).
  { eapply (munch_weaken _ _ mX m1); [|exact MU1]. intros x Hx. unfold W_client in Hx. cbn [app outside] in Hx |- *.
    destruct Hx as (X1 & _). split; [lia | exact I]. }
  pose proof (ART_transport _ Σ mX m1 HA MUC WM1 (art_avoid_client Σ mX (B + -192) HA Hsp1)) as ART1.

  assert (Hc2 : ASTA RTA Σ PMc (eq (refill_entry_st (Z_to_bv 64 comballoc_retR) (Z_to_bv 64 (B + -192)) gp t0' t1' t2' (Z_to_bv 64 c)
                                     (Z_to_bv 64 P) a4' a5' a6' a7' (Z_to_bv 64 8) (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 INST) (Z_to_bv 64 n)
                                     (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1)
                                     t3' t4' t5' t6' F fc T c m1)) c1).
  { split; [exact HM|]. split; [|split; [exact HPM | exact HZ]]. rewrite Hms. reflexivity. }
  apply (RF Σ PMc (Z_to_bv 64 comballoc_retR) (Z_to_bv 64 (B + -192)) gp t0' t1' t2' (Z_to_bv 64 c) (Z_to_bv 64 P) a4' a5' a6' a7'
           (Z_to_bv 64 8) (Z_to_bv 64 (cacheT T)) (Z_to_bv 64 INST) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8)))
           (Z_to_bv 64 7) (Z_to_bv 64 T) (Z_to_bv 64 1) t3' t4' t5' t6' F fc m1 c lo FDO MST K1 Hca0 HPR ART1 MI1
           ltac:(rewrite unsigned_lit by exact RS2; exact ST1) LOW ltac:(rewrite unsigned_lit by exact RS2; lia)
           ltac:(rewrite unsigned_lit by exact RS2; unfold USTACK_TOP in SPT; lia)
           TT c1 Hc2).
  intros c2 Hc3.
  apply AST_exI in Hc3 as (m2 & Hc3).
  destruct Hc3 as (HM2 & HPm2 & HPM2 & HZ2). destruct HPm2 as (Hms2 & ART2 & MI2 & WM2 & ST2 & PR2).
  rewrite unsigned_lit in ST2, PR2 by exact RS2.
  destruct Hms2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & F'' & Hms2).
  pose proof (refillΣ_facts Σ c) as (E_lay & E_live & E_frames & E_credit & _).

  assert (AG : forall a k, B + -192 <= a -> a + k <= USTACK_TOP -> agree_on (fun x => a <= x < a + k) m1 m2)
    by (intros a k H1 H2 x Hx; apply PR2; left; lia).
  assert (FR2 : rw_cells asegs m2 (B + -192) [C8 (Z_to_bv 64 (rz_size n)); C8 (Z_to_bv 64 (needed2 n)); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 n);
                                                C8 (Z_to_bv 64 (Z.b2z (from_primary n))); C8 (Z_to_bv 64 0x36d54)]).
  { apply (rw_cells_agree asegs m1 m2 _ _ FR1); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM2]. }
  assert (AF1 : af_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A m1 j0).
  { apply (af_transport B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A tr Htrl _ mX m1 j0 AFC MU1 WM1).
    cbn [disjoint_from]. split; [lia | exact I]. }
  assert (AF2 : af_cells B s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A m2 j0).
  { destruct AF1 as (A1 & A2). unfold alloc_frame in *. split.
    - apply (rw_cells_agree asegs m1 m2 _ _ A1); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM2].
    - apply (rw_cells_agree asegs m1 m2 _ _ A2); [apply AG; cbn [cells_size csize Nat.add]; lia | exact WM2]. }
  assert (TR2 : trc_cells B tr m2 tb).
  { destruct TRC as (T1 & T2 & T3). split; [|split; [|exact T3]].
    - apply (rw_cells_agree asegs mX m2 _ _ T1); [|exact (wmono_trans asegs _ _ _ WM1 WM2)].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. rewrite (PR2 x ltac:(left; lia)). apply MU1. cbn [outside]. split; [lia | exact I].
    - apply (u64arr_agree asegs mX m2 _ _ T2); [|exact (wmono_trans asegs _ _ _ WM1 WM2)].
      intros x Hx. rewrite wr_trace_length in Hx by lia. rewrite (PR2 x ltac:(left; lia)). apply MU1. cbn [outside]. split; [lia | exact I]. }
  assert (Hc4 : ASTA RTA Σr PMc (eq (MS (mkR (Z_to_bv 64 comballoc_retR) (Z_to_bv 64 (B + -192)) gp (Z_to_bv 64 tpA) t0'' t1'' t2''
                 (Z_to_bv 64 c) (Z_to_bv 64 P) (Z_to_bv 64 1) a1'' a2'' a3'' a4'' a5'' a6'' a7'' (Z_to_bv 64 8) (Z_to_bv 64 (cacheT T))
                 (Z_to_bv 64 INST) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T)
                 (Z_to_bv 64 1) t3'' t4'' t5'' t6'') F'' (ret_pc (Z_to_bv 64 comballoc_retR)) fc None m2 (seg_rom asegs))) c2).
  { split; [exact HM2|]. split; [|split; [exact HPM2 | exact HZ2]]. rewrite Hms2. reflexivity. }
  assert (W2 : forall ms, eq (MS (mkR (Z_to_bv 64 comballoc_retR) (Z_to_bv 64 (B + -192)) gp (Z_to_bv 64 tpA) t0'' t1'' t2''
                 (Z_to_bv 64 c) (Z_to_bv 64 P) (Z_to_bv 64 1) a1'' a2'' a3'' a4'' a5'' a6'' a7'' (Z_to_bv 64 8) (Z_to_bv 64 (cacheT T))
                 (Z_to_bv 64 INST) (Z_to_bv 64 n) (Z_to_bv 64 INST) (Z_to_bv 64 B) (Z_to_bv 64 (0 + - (8))) (Z_to_bv 64 7) (Z_to_bv 64 T)
                 (Z_to_bv 64 1) t3'' t4'' t5'' t6'') F'' (ret_pc (Z_to_bv 64 comballoc_retR)) fc None m2 (seg_rom asegs)) ms ->
               evt asegs (tail_post Σr m2 B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo tr) ms)
    by (intros ms <-; exact (cm_evtB m2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' F'' ART2 MI2 ST2 FR2 AF2 TR2)).
  apply (cps_realizes asegs _ _ _ c2 (ast_evt asegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σr) _ _ _ (fl_ASTA_mat_stable Σr PMc MST) W2) Hc4).
  intros c3 Hc5. apply Hk.
  pose proof cm_ca as (Hca & _ & _).
  assert (PRES0 : rt_pres (live Σ) (frames Σ) (B + -16) mX m2).
  { intros a Ha. rewrite (PR2 a ltac:(destruct Ha as [Ha|Ha]; [left; lia | right; exact Ha])).
    apply MU1. cbn [outside]. split; [|exact I]. intros Hr.
    destruct (aclient_split Σ mX (B + -16) (bv_unsigned a) HA Ha) as [X|X]; lia. }
  exact (post_of_tail Σ0 Σr PMc mX m2 B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A fc n lo tr kc MST Hn
           ltac:(rewrite E_live; exact Hlive) ltac:(rewrite E_credit; exact Hkc) ART2 ltac:(rewrite E_lay; exact LOW) LOR SPT SPA Htr Htrl Hca
           ltac:(rewrite E_live; exact E_live0) ltac:(rewrite E_frames; exact E_frames0) ltac:(rewrite E_lay; exact E_lay0)
           ltac:(rewrite E_credit; exact E_credit0) ltac:(rewrite <- E_live0, <- E_frames0; exact PRES0)
           (wmono_trans asegs _ _ _ WM1 WM2) c3 Hc5).
Qed.

End CoreMiss.

Theorem core_prim : refill_stmt -> core_stmt_prim.
Proof.
  intros RF. unfold core_stmt_prim, core_case.
  intros Σ PMc mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n lo tr tb j0
    FDO MST HP Hn Hlen Hcr HA MI ST LOW LOR SPT SPA Htr Htrl TRC AFC.
  cbv beta in HP. assert (Hn' : 1 <= n <= 64512) by lia.
  destruct (ca Σ (ClassID (needed2 n))) eqn:E.
  - (* the miss case: cm_core at the state charged by one primary cost; its post is at Σ itself *)
    pose proof (mcost_small n HP) as Hmc.
    assert (PO : pot_ok Σ) by (destruct HA as ((_ & _ & _ & _ & _ & _ & (_ & _ & PO & _) & _) & _); exact PO).
    assert (HKa : 0 <= MEMK * MCOST_PRIM <= credit Σ) by (unfold MEMK, MCOST_PRIM in *; lia).
    assert (HKc : MEMK * MCOST_PRIM <= MEMK * MCOST_PRIM <= credit (chargeΣ Σ (MEMK * MCOST_PRIM))).
    { change (credit (chargeΣ Σ (MEMK * MCOST_PRIM))) with (credit Σ - MEMK * MCOST_PRIM).
      unfold MEMK, MCOST_PRIM in *; lia. }
    assert (HEc : credit (chargeΣ Σ (MEMK * MCOST_PRIM)) - MEMK * MCOST_PRIM = credit Σ - mcost n).
    { change (credit (chargeΣ Σ (MEMK * MCOST_PRIM))) with (credit Σ - MEMK * MCOST_PRIM).
      rewrite Hmc. unfold MEMK, MCOST_PRIM in *; lia. }
    exact (cm_core (chargeΣ Σ (MEMK * MCOST_PRIM)) PMc mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A
             t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n lo tr tb j0 Σ (MEMK * MCOST_PRIM)
             RF FDO MST Hn' Hlen (pot_room_charge Σ (MEMK * MCOST_PRIM) PO (Z.le_refl _)) HKc eq_refl eq_refl eq_refl HEc
             (ART_charge Σ mX (MEMK * MCOST_PRIM) HA HKa) MI ST LOW LOR ltac:(lia) SPT SPA Htr Htrl TRC AFC E).
  - exact (ch_core Σ PMc mX B gp s0A s1A s2A s3A s4A s5A s6A s7A s8A s9A s10A s11A t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 F fc n lo tr tb j0
             FDO MST Hn' Hlen Hcr HA MI ST LOW LOR ltac:(lia) SPA Htr Htrl TRC AFC ltac:(rewrite E; discriminate)).
Qed.
