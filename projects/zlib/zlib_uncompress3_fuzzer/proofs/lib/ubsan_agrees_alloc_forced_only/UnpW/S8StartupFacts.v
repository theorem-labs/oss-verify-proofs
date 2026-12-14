(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Startup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8StartupFacts () := KReplay.lz_vm "##\II47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!se$!t,'7Numbers7BinNums1Z!sD/!tK23nat!sE45Logic2eq!s_>4bool00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW>S8StartupFacts<D_main_missbK!tbA1C8!tbt8PropExec9u64_range!vR83and00C56Stdlib6ZArith6BinInt1Z2leK!wn?1C45stdpp9bitvector;definitions;bv_unsigned!sn>N02!sD=8positive!sKI3!uB>t!sB<3pow!u_@2C!{TJ5State8in_hwcapC!xi<andbC4!t^&4Bool!s'$=andb_true_iff!zl~!zl/@!y7$_disjoint_!zp>prod01!wPG1K!}z@2!sEA1!wr=leb!sC=add!sC<6of_nat!#3%;6option00I!{<@2bv00!}j~c3rdn!xh{=!xh+Defs6!#4U$!}|A7Z_to_bvK!vVC2!zm~!zm/B!zm2djw!tH~!tH/3djw!#9r8or00!~K<3fst!sC=sn!zq>leb_leC!tB78eq_ind_r!zJv7CatExec6wbytes!#5TJ>Riscv!sE+@word_to_le_!sn%!{<~!{<-envp_w!t;~!t;/auxv!t;~!t;04pn!t9~!t90:progname_w!#8\<lis!#7p>!sF%!#@nwDraw!wE$lw_val!t1~s4rnd4!t/~s8canary!w/4!#FU+1!~A~>rdn_!~E%_out!t8wStepTac6u_Z2bvI!#A+&9micromega:ZM!s1';!#5X$!tH$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#K?<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fi!#;}=>pow_pos_nonneg!#=I74True!#Lj=:pow!sf&!vlI5!w^E7!t<34Znat5Nat2Z9is!t==!{=,2!{=F8!tXE!sm7!}<;2!uvD5Psatz06!sOK!tLO1!v,@3!uaE3!#BY;6length!#6[}D!t0%_N!#A</!u%5;ZifyClasses;rew_iff_rev!sQB5mkrel!#DL8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Abbreviation RPH := SrcO_zlib_zlib_uncompress3_fuzzer_repro.M.phdrs.

(* [comment removed for export] *)
Definition D_main_cells : list (Z * nat) :=
  [(0x72f60%Z, 8%nat); (0x932c0%Z, 8%nat); (0x93320%Z, 8%nat); (0x932e8%Z, 8%nat); (0x932b0%Z, 8%nat); (0x932a8%Z, 8%nat); (0x93058%Z, 8%nat); (0x93068%Z, 8%nat); (0x93060%Z, 8%nat); (0x932d0%Z, 8%nat); (0x932d8%Z, 8%nat); (0x73040%Z, 8%nat); (0x73028%Z, 8%nat); (0x72f68%Z, 8%nat); (0x932b8%Z, 1%nat); (0x72f90%Z, 4%nat); (0x72f88%Z, 4%nat); (0x73000%Z, 8%nat); (0x72fe0%Z, 8%nat); (0x72f70%Z, 8%nat); (0x72f78%Z, 8%nat); (0x72f80%Z, 8%nat); (0x93298%Z, 4%nat); (0x9329c%Z, 4%nat); (0x93299%Z, 1%nat); (0x73020%Z, 8%nat); (0x22ee0%Z, 1%nat)].

Definition range_disjoint_b (a : Z) (n : nat) (c : Z * nat) : bool :=
  ((a + Z.of_nat n <=? fst c) || (fst c + Z.of_nat (snd c) <=? a))%Z.

Definition D_main_missb (a : Z) (n : nat) : bool :=
  forallb (range_disjoint_b a n) D_main_cells && (0 <=? a)%Z && (a + Z.of_nat n <=? 0x94000)%Z.

(* [comment removed for export] *)
Definition djw (P : Prop) : Prop := P.

Lemma range_disjoint_djw : forall a n c,
  range_disjoint_b a n c = true ->
  djw (a + Z.of_nat n <= fst c \/ fst c + Z.of_nat (snd c) <= a)%Z.
Proof.
  intros a n [c l] H. unfold range_disjoint_b in H. cbn [fst snd] in *.
  apply orb_true_iff in H. unfold djw. destruct H as [H|H]; apply Z.leb_le in H; lia.
Qed.

Section Facts.
  Variable sp0 : word.
  (* a worker port727 (): the launch input; av / hw are notations of it. *)
  Variable inp : ProcInput.
  Variable mbase : word.
  Local Notation av := (in_argv inp) (only parsing).
  Local Notation hw := (in_hwcap inp) (only parsing).
  Variable rdraw : EntryDraw.   (* [comment removed for export] *)
  Variable tid : word.
  Hypothesis Hva : valid_argv av.
  Hypothesis Hlo : (0x7fff80000000 <= bv_unsigned sp0)%Z.
  Hypothesis Hhi : (bv_unsigned sp0 <= 0x800000000000)%Z.

  Let D := D_main sp0 inp rdraw tid.

  Lemma len_av : (1 <= Z.of_nat (length av) <= 1024)%Z.
  Proof. destruct Hva as [[H1 H2] _]. lia. Qed.

  (* [comment removed for export] *)
  Lemma D_main_miss : forall segs (a : Z) (n : nat),
    D_main_missb a n = true ->
    rdn segs (D_main sp0 inp rdraw tid) (Z_to_bv 64 a) n = rdn segs (fun _ => None) (Z_to_bv 64 a) n.
  Proof.
    ltac2:(KReplay.run1z (kr_t_S8StartupFacts ()) [] "#/[Cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000PO1g001OS1!s-$mS12g002LS13g002fS14g003Ff1f0O2g005:S15O3g005ZS16p,3tid!sk$7@S17g007[S18g0087S19g008US1:g009?S1;g009]S1<Q!s%1g00:BS1=O1O1S1>O1S1?O1!s4%@O1S1A!t7&2S1B!tV$:gS1CQ1Bg00;Cg00;`S1D!ss$!sk&EQ1DQ!sc%FO2S1GO2O2Q16g00<>S1Hp,3inpO1O1Q17Q18Q19Q1:Q1AQ!sB-2S1IO2Q1CQ1IQ!si'4!s%$7Q13Q!v<$=5S1J!v?%Q15O3!sB+f!s6%S1K!s6&1!s6&LO2pB1!wL$M!sT$L!sG&0!sG$O2!s5%Q1Jf2f1!s}&S1N!s[%Q1N!t1,3!tA&K!sy'g00=S!t\%f1n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1S1O!uR'MpB1120!s+$1S1Pf0Q1JQ1Jg00>4S1Qf5f4g00?lS1RQ11Q12Q!wC&!xA0@LS1SQ1S!s7$S!s%-<!s+'!s>+!w{$!x#%TO1S1U!s6'O1S1V!s/'WO1S1X!sA/Yg00A1S1ZQ!s%7g00APS1[!sR%\!s,%]!sd,^O4S1_O3!uT$!uL$Q!uG=!t|-!u65!s2+>!t$%`!ts/aO1S1b!s2%cO1S1dO1S1e!sI,O1S1fQ!t]%g!t]L!tE/b!ss/!s{,h!s{&i!s{F!uN+!tl$j!so1k!so&l!tlI!v3+!ue$mO1S1nO1S1o!sz/p!sz&q!tkLn!tc1r!sg&s!sgI!x#2<Q1a!sr,t!t%/O1S1u!t'&v!vYO!sl$S1w!so/x!so&y!vYI!sb0z!sb&{!w=LeO1S1|!sj/}!sj&~!u?I!sb/20!sb%21!|2R!s85!~/-O1S22!s5/!s9%3!t:&4!w7O<Q22O1S25!sj%6!sw/7!sw&8!swI!#3^-29!sb&:!sbI!{>/2;Q1ZQ1[O1O4S2<!x$L!s/+VO1S2!#:d$2>O!vB0?Q1]O4S2@!vBK2>O1S2A!sj/B!sj&C!xBN!v~%!sl/D!v?&E!#4]NSQ2=!so1O1S2F!sq&G!vILWO1S2H!sj/I!sj&J!v7H!sb1K!sb&L!tNH!vk1M!sb&N!#41Nm!sd'O!s,%P!s,%Q!w_&R!srCSQ!s`%!s]%S!s]&T!s]=SQ!t2'U!zZ/V!ugI!|c0W!ug&X!xfQ!}h,!s2/?!t$,!s$7S2Y!t}/ZO3Q15O2!s$Wg00AoS2[Q19f!si$S2\Q2[g00BLS2]f5g00BiS2^f4O1O!#50:!s%;SQ!#>/-!uC;_O2S2`f3O!#DP+Q2\!#CF%!s4%`!#D-'!sG'1J!w,&6f5Q!#@:,!s5$g!s51i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!#8l,!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!zG_Q!zB%6!s2$!xi/[Q2]f6Q2^f5!z@$2_!sG,g00CIQ10g00CkS2aQ1;!|K$S2bO1S2c!yv%dg00DNS2ef8g00Enp,3sp0!#L:$p,5rdraw!#M]%4S2fg00G[S2gQ1Af7O2S2hf6O4Q2ef8Q2aQ1AO1g00HAS2iQ2cO1pB0000S2jQ!sP%O3f0!zc38f7!zc/!s5$g!s51i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!zc-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!zcf8O!zc89Q2^f8!zc3OQ!#P6'Qf;f:!xv/!s5$g!s51i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!xv-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xv_S2k!xy&;O2S2lf2O!#:Z-k!y20l!#:Z7Qf<f;!xz/!s5$g!s51i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!xz-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!~r`!~f119f<!s;-2dQ2ef>Q2fQ!#9H$=O2S2mf<!#9H$>Q2jQ!s5%!#9,1Qf>f=!y6/!s5$g!s51i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!y6-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!y6q?!#8j3QfAf@!x[$S2n!tG&!s8$!x^,!s5$i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!x^-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x^]S2o!#8[1n!xo0o!#8[4QfBfA!~H&!sP,!t\%!s@$!xs,!s5$i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!xs-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xs]!#8L1D!#8L+CO2S2pfB!#8L$DQ2jQ!s5%!#8L-QfDfC!y#:EfD!y#/!s5$i!s51l!s51q!s51s!s51v!s51y!s51{!s51~!s50!y#-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!y#d!#8=+GfF!x5$S2q!t0&!s8$!x8,!s5$l!s51q!s51s!s51v!s51y!s51{!s51~!s50!x8-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x8[S2rf!vJ$!#8+'q!#8+/r!#8+6HfG!}i&!~'3!s@$!xb,!s5$l!s51q!s51s!s51v!s51y!s51{!s51~!s50!xb-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xb[!#7s1J!#7s+IO2S2sfH!#7s$JQ2jQ!s5%!#7s0JfI!xn:KfJ!xn/!s5$l!s51q!s51s!s51v!s51y!s51{!s51~!s50!xn-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xnb!#7b+MfL!w|$S2t!t-&!s8$!x#,!s5$q!s51s!s51v!s51y!s51{!s51~!s50!x#-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x#YS2u!#7Q1t!#7Q/u!#7Q6NfM!}G&!}a3!s@$!xQ,!s5$q!s51s!s51v!s51y!s51{!s51~!s50!xQ-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xQY!#7@1P!#7@+OO2S2vfN!#7@$PQ2jQ!s5%!#7@0PfO!x]:QfP!x]/!s5$q!s51s!s51v!s51y!s51{!s51~!s50!x]-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x]`!#7/+SfR!wk$S2w!t+&!s8$!wn,!s5$s!s51v!s51y!s51{!s51~!s50!wn-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wnWS2x!#6v1w!#6v/x!#6v6TfS!|}&!}?3!s@$!x@,!s5$s!s51v!s51y!s51{!s51~!s50!x@-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x@W!#6e1V!#6e+UO2S2yfT!#6e$VQ2jQ!s5%!#6e0VfU!xL:WfV!xL/!s5$s!s51v!s51y!s51{!s51~!s50!xL-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!xL^!#6T+YfX!wZ$S2z!t&&!s8$!w],!s5$v!s51y!s51{!s51~!s50!w]-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w]US2{!#6C1z!#6C/{!#6C6ZfY!|[&!|u3!s@$!x/,!s5$v!s51y!s51{!s51~!s50!x/-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x/U!#621\!#62+[O2S2|fZ!#62$\Q2jQ!s5%!#620\f[!x;:]f\!x;/!s5$v!s51y!s51{!s51~!s50!x;-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x;\!#5y+_f^!wI$S2}!t$&!s8$!wL,!s5$y!s51{!s51~!s50!wL-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wLSS2~!#5h1}!#5h/~!#5h6`f_!|9&!|S3!s@$!wv,!s5$y!s51{!s51~!s50!wv-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wvS!#5W1b!#5W+aO2S30f`!#5W$bQ2jQ!s5%!#5W0bfa!x&:cfb!x&/!s5$y!s51{!s51~!s50!x&-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!x&Z!#5F+efd!w8$S31!s~&!s8$!w;,!s5${!s51~!s50!w;-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w;QS32!#55031!{_/32!#556ffe!{o&!|13!s@$!we,!s5${!s51~!s50!we-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!weQ!#4|1h!#4|+gO2S33ff!#4|$hQ2jQ!s5%!#4|0hfg!wq:ifh!wq/!s5${!s51~!s50!wq-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wqX!#4k+kfj!w#$S3!w9'!s8$!w&,!s5$~!s50!w&-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w&OS35!#4Z14!#4Z/5!#4Z6lfk!{M&!{g3!s@$!wT,!s5$~!s50!wT-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wTO!#4I1n!#4I+mO2S36fl!#4I$nQ2jQ!s5%!#4I0nfm!w`:ofn!w`/!s5$~!s50!w`-!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w`V!#48+qfp!vn$S37!sz&!s8$!vq,qfp!vq/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!vqMS38!#4#17!#4#/8!#4#6rfq!{'&!{E3!s@$!wC,rfq!wC/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wCM!#3n1t!#3n+sO2S39fr!#3n$tQ2jQ!s5%!#3n0tfs!wO:uft!wO/uft!wO/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!wOT!#3]+wfv!v]$S3:!sx&wfv!v`/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!v`KS3;!#3L1:!#3L/;!#3L6xfw!za&!z{3xfw!w2/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w2K!#3;1z!#3;+yO2S3<fx!#3;$zQ2jQ!s5%!#3;0zfy!w>:{fz!w>/!s5$4!s518!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!w>R!#3&+}f|!vL$S3=!sv&!s8$!vO,!s5$8!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!vOIS3>!~q2=!~q0>!~q7~f}!z?&!zY3!s@$!vy,!s5$8!s51:!s51<!s51@!s51C!s51E!s51G!s51J!s51L!s51N!s51R!s51T!s51V!s51X!s51!vyI!~`1p+01A!~c+p+01@O2S3?f~!~f$!sE&jQ!s8%!~i0!sB$!sX$!w<9p+01B!sg&!wB+!s;/8!s;7:!s;7<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!xDP!#3f'p+01Dp+01C!wC$S3@!t$,!s>'!wF0!s;':!s;7<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wFGS3A!#4]1@!#4]/A!#4]5p+01E!t7$!|,&!|M6!sF'!wp0!s;':!s;7<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wpG!#5T4G!#5T/FO2S3!}1$E!#5W'GQ2jQ!s;+!#5Z3G!s^$!x3=H!sj&!x30!s;':!s;7<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!x3N!#5C/Jp+01I!w+$S3C!s~,!s>'!w/0!s;'<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!w/ES3D!#5+1C!#5+/D!#5+9K!t5$!{W&!{w6!sF'!wY0!s;'<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wYE!#4m4M!#4m/LO2S3E!sz$!#4m'MQ2jQ!s;+!#4m3M!s^$!wt=N!sj&!wt0!s;'<!s;7@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wtL!#4V/Pp+01O!vm$S3F!s|,!s>'!vp0!s;'@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vpCS3G!#4?1F!#4?/G!#4?9!t3%!{%&!{I6!sF'!wB0!s;'@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wBC!#4$4S!#4$/RO2S3H!sx$!#4$'SQ2jQ!s;+!#4$3S!s^$!w]=T!sj&!w]0!s;'@!s;7C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!w]J!#3i/Vp+01U!vV$S3I!sz,!s>'!vY0!s;'C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vYAS3J!#3R1I!#3R/J!#3R9W!t1$!zS&!zs6!sF'!w'0!s;'C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!w'A!#3;4Y!#3;/XO2S3K!sv$!#3;'YQ2jQ!s;+!#3;3Y!s^$!wF=Z!sj&!wF0!s;'C!s;7E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!wFH!~|0\p+01[!v?$S3L!sx,!s>'!vB0!s;'E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vB?S3M!~e2L!~e0M!~e:]!t/$!y}&!zE6!sF'!vl0!s;'E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vl?!~N5_!~N0^O2S3N!st$!~N+_!~N$!s;'!~N4_!s^$!w/=`!sj&!w/0!s;'E!s;7G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!w/F!~70bp+01a!v$$S3O!sv,!s>'!v'0!s;'G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!v'=S3P!}x2O!}x0P!}x:c!t,$!yO&!yo6!sF'!vU0!s;'G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vU=!}a5e!}a0dO2S3!sr%!}a+e!}a$!s;'!}a4!sJ$d!vp=f!sj&!vp0!s;'G!s;7J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vpD!}J0hp+01g!ui$S3R!st,!s>'!ul0!s;'J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!ul;S3S!}32R!}30S!}3:i!t'$!xy&!yA6!sF'!v>0!s;'J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!v>;!|t5k!|t0jO2S3T!sp$!|t+k!|t$!s;'!|t4k!s^$!vY=l!sj&!vY0!s;'J!s;7L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vYB!|]0np+01m!uR$S3U!sr,!s>'!uU0!s;'L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!uU9S3V!|F2U!|F0V!|F:o!t%$!xK&!xk6!sF'!v#0!s;'L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!v#9!|/421!|//20O2S3W!sn$!|/'21!|/$!s;'!|/321!s^$!vB<22!sj&!vB/!s;+L!s;7N!s;7R!s;7T!s;7V!s;7X!s;7!vB@!{p/24p+023!u;$S3X!sp,!s>'!u>0!s;'N!s;7R!s;7T!s;7V!s;7X!s;7!u>7S3Y!{Y2X!{Y0Y!{Y925!t#$!wu&!x=6!sF'!uh0!s;'N!s;7R!s;7T!s;7V!s;7X!s;7!uh7!{B57!{B06O2S3Z!sl$!{B+7!{B$!s;'!{B47!s^$!v'=8!sj&!v'0!s;'N!s;7R!s;7T!s;7V!s;7X!s;7!v'>!{'0:p+029!t|$S3[!sn,!s>'!u#0!s;'R!s;7T!s;7V!s;7X!s;7!u#5S3\!zl2[!zl0\!zl:;!s}$!wG&!wg6!sF'!uQ0!s;'R!s;7T!s;7V!s;7X!s;7!uQ5!zU5=!zU0<O2S3]!sj$!zU+=!zU$!s;'!zU4=!s^$!ul=>!sj&!ul0!s;'R!s;7T!s;7V!s;7X!s;7!ul<!z>0@p+02?!te$S3^!sl,!s>'!th0!s;'T!s;7V!s;7X!s;7!th3S3_!z#2^!z#0_!z#:!wq$!&$r&!w96!sF'!u:0!s;'T!s;7V!s;7X!s;7!u:3!yh5C!yh0BO2S3`!sh$!yh+C!yh$!s;'!yh4C!s^$!uU=D!sj&!uU0!s;'T!s;7V!s;7X!s;7!uU:!yQ0Fp+02E!tN$S3a!sj,!s>'!tQ0!s;'V!s;7X!s;7!tQ1S3b!y:2a!y:0b!y::G!sy$!vC&!vc6!sF'!t{0!s;'V!s;7X!s;7!t{1!x{5I!x{0HO2S3c!sf$!x{+I!x{$!s;'!x{4I!s^$!u>=J!sj&!u>0!s;'V!s;7X!s;7!u>8!xd0Lp+02K!t7$S3d!sh,!s>'!t:0!s;'X!s;7!t:/S3e!xM2d!xM0e!xM:M!sw$!um&!v56!sF'!td0!s;'X!s;7!td/!x65O!x60NO2S3f!sd$!x6+O!x6$!s;'!x64O!s^$!u#=P!sj&!u#0!s;'X!s;7!u#6!ww0Rp+02Q!sx$S3g!sf,!s>'!s{0!s;'!s{,S3h!w`2g!w`0h!w`:S!su$!u?&!u_6!sF'!tM0!s;'!tM,!wI5U!wI0TO2S3i!sb$!wI+U!wI$!s;'!wI4U!s^$!th=V!sj&!th0!s;'!th4!w20Xp+02W!sa$S3j!sd,!s>'!sd'S3k!vs2j!vs0k!vs:Y!ss$!ti&!u16!sF'!t6'!v\5[!v\0ZO2S3l!s`$!v\+[!v\$!s;'!v\4[!s^$!tQ=\!sj&!tQ2!vE0^p+02]!sJ$S3mQ1!%&Y2m!t$0!%&Y$S3n!v-5_!st$!t;+3Q3n!ud0a!ud0`O2S3o!s^$!ud+a!ud$!s;'!ud4a!s^$!t/0g00HcS3pp+02cp+02bQ2Zf1O4g00J]S3qg00LHS3rQ18Q2]!sM$Q!ui%bO1O2g00LbS3s!&i:%!u{%tO2!sU%Q3tQ2^g00M?S3u!sJ-O1O2!sr$!~H$1Q!tO%d!t,&Xf8O4Q3qQ!tE/d!tE&cO1O2Q!t@,!z\$v!t@,vQ2^Q!t;,X!t;,d!t;0e!s{&Vf?!t;5e!t;&d!t;2VO3S3w!t;,w!t;1V!t;,e!t;0f!s{&TfF!t;5f!t;&e!t;2TO3S3x!t;,x!t;1T!t;,f!t;0g!s{&RfM!t;5g!t;&f!t;2RO3S3y!t;,y!t;1R!t;,g!t;0h!s{&NfT!t;5h!t;&g!t;2NO3S3z!t;,z!t;1N!t;,h!t;0i!s{&Lf[!t;5i!t;&h!t;2LO3S3{!t;,{!t;1L!t;,i!t;0j!s{&Jfb!t;5j!t;&i!t;2JO3S3|!t;,|!t;1J!t;,j!t;0k!s{&Gfi!t;5k!t;&j!t;2GO3S3}!t;,}!t;1G!t;,k!t;0l!s{&Efp!t;5l!t;&k!t;2EO3S3~!t;,~!t;1E!t;,l!t;0m!s{&Cfw!t;5m!t;&l!t;2CO3S40!t;+40!t;1C!t;,m!t;0n!s{&@f~!t;5n!t;&m!t;2@O3S41!t;,1!t;1@!t;,n!t;0o!s{&<p+01!~66o!t>&n!t>2<O3S42!t>,2!t>1<!t>,o!t>/30!s{&:p+01!~9530!t>&o!t>2:O3S43!t>,3!t>1:!t>+30!t>01!s{&8p+01!~<531!t>%30!t>28O3S44!t>,4!t>18!t>,1!t>0!s9%Q24p+01!~?532!t>&1!t>24O3S45!t>,5!t>14!t>,2!t>03!s{&1p+01!~B533!t>&2!t>21O3S46!t>,6!t>11!t>,3!t>04!s{%1~p!#r}%!t>24!t>&3!t>11~O3S47!t>,7!t>01~!t>,4!t>05!s{%1{p+020!t>55!t>&4!t>2{O3S48!t>,8!t>1{!t>,5!t>06!s{%1yp+027!t>56!t>&5!t>2yO3S49!t>,9!t>1y!t>,6!t>07!s{%1vp+02>!t>57!t>&6!t>2vO3S4:!t>,:!t>1v!t>,7!t>08!s{%1sp+02E!t>58!t>&7!t>2sO3S4;!t>,;!t>1s!t>,8!t>09!s{%1qp+02L!t>59!t>&8!t>2qO3S4<!t>,<!t>1q!t>,9!t>0:!s{%1lp!#KG%!t>2:!t>&9!t>2lO3S4=!t>,=!t>1l!t>,:!t>0;!s{%1ip+02Z!t>5;!t>&:!t>2iO3S4>!t>,>!t>1i!t>,;!t>0<!s{%1gp+02a!t>5<!t>&;!t>2gO3S4?!t>,?!t>1g!t>,<!t>0=!s{%1_p+02h!t>5=!t>&<!t>2_O3S4@!t>,@!t>1_!t>,=!t>&1!s%%!#Jm&2[!'M%/8!'L8$!'Le%4AQ18!sF%S4B!sX,!'L\,4C!'L\%4CQ18f3f2!'LP,M\!'LP@21mpB0122i231n!s1$3S4D!tr&4ApB1122!s+$3S4Ef0!v+&?!v+&>O1O2S4FQ2_p+03!u8%Q!s6$O2Q4DQ!sZ$1!|'$Ap+031!sH%!s8&O2g00N<S4G!#MO'3Cg00NZS4HQ!s%n2j!#NJ$Q1YO2S4Ig00P<S4JQ1^g00QD!'+q-O2S4KO2S4LO3S4M!s_'fO2S4NQ!sZ'S1!sZ3OO2S4PO3S4Q!sZ'hO2S4R!sZ%!'S504SO3S4T!sO'kO2S4U!sO&!s:&!'6X7@!'6,12S4VO2S4WO3S4X!sa'!t^$Y!tz+T^!'/C0O2S4ZO2S4[O3S4\!s\'rO2S4]!s\+VI!s\5^O2S4!{Y$`!s\'uO2S4a!u119O2S4bO2S4cO3S4d!s>'xO2S4eQ!s<%!#R}%Q1zO2S4g!us4?O1S4!v`$iO2S4jO3S4k!sF'}O2S4l!vO=T!v@/mO2S4nO3S4o!sR&2!|_$pQ!s|%q!s<'3O2S4r!tn&s!s<'7O2S4t!t:&4!vD$uO3S4v!sG'!ue$w!sG'!vG$xO3S4y!sG';O2S4zg00X:S4{Q2cQ2gQ2b!u%$=O!#TH$XZS4|Q2cO1S4}O3S4~O3S50!si'?O2S51!t2$]!ug'EO2S52O2S53O3S54!sR'BO2S55!sR%!'[V'56O3S57!sJ'DO2S58!z0@SQ!'R<0O2S59O2S5:O3S5;!sp'FO2S5<!sp&5<O2S5=O3S5>!sG'IO2S5?Q!v2$5@!s<'KO2S5A!s<&B!s<'MO2S5C!wH%5D!s<'QO2S5E!uG%g00Y:S5Fg00Z]S5G!z]'Q1[O2O1S5HO2S5IO3S5J!sf'SO2S5K!v[&5FQ!s\/]!s\%LO2S5MO3S5N!s\'UO2S5OQ!ww09O2Q!we$5PO3S5!~H'2WO2S5R!|J+\>S5S!|G+!vX$TO3S5U!sV%p+03!wk$V!#5]$4S5WQ2d!#\/$f0!#5`%D!#4e'p+03CO2S5X!s`%4O3i241opB0124S5YQ!#6@/Q5QQ!t%-ZQ!sG5N!sG/[!sG6J!sG/\!sG6D!sG/]!sG6B!sG/^!sG6@!sG/_!sG6>!sG/`!sG6;!sG/a!sG67!sG/b!sG64!sG/c!sG60!sG/d!sG54y!sG/e!sG6v!sG/f!sG6s!sG/g!sG6q!sG/h!sG6o!sG/i!sG6k!sG/j!sG6f!sG/k!sG6d!sG/l!sG6`!sG/m!sG6\!sG/n!sG6X!sG/o!sG6T!sG/p!sG6!{]0q!sG6M!sG/r!sG52j!sG/sQ5Yg00]cS5tQ2dQ5sO2Q5rg00^=S5u!sz&LQ2jQ4I!s_'Q4GQ12Q1^Q12!#Dp'!'jP%5XO2S5v!#As%B!~w%w!sC&4IO2S5!#ay+5xQ2^f0!sK%yQ5vO2O!'h]$3!t2$1!sj$Q11!t4+f0!t$1zQ!su3Q1^O1S5{O2S5|f0O2O2i251z!s}$5!s}%Q1Y!s{/!v7&!s~,f0O2S5}!tA+!st%~!sN$!tq+5S60f4Q5xg00_gS6!s|$4|g00aIS62O1Q10Q62O1g00b5S63Q11!s3%SS64!s3'c1S65g00cUS66!s;'d@S67g00d_S68Q68g00e?S69g00e_S6:Q11g00fJS6;!uD$9O2S6<g00fmS6=Q!s<&YO2S6>O4g00gTS6?O7g00h4Q!t6&Q6!s]$@g00hVf0f2Q5t!#m%$O!'n3%g00iHf0f!#qF&dg00j4!t@%f1O3O4S6Ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!#GA$!tk$f0i297__arith!sD$9g00jSQ1EQ1FO2S6BQ1C!sT$E!xR%19!s?$!s<'G!#I}&!#Ji%6C!sK'EO2S6Dg00k;S6Eg00kW!s|%f1O3!'L+$i2:2Ha!x8$:S6FQ6DQ6E!sf'!t$/!sF$GQ4|Q!xC/Q!x>&Q!x9&Q65!vw,7Q!w}$Q69Q!ws$Q6>g00l;S6Hg00lb!s9$!wk%!uP$AO3S6IO4Q6?O7Q6@Q6A!vm%!va%!vX'C!zv$GO2f0!vM%i2;6__sat!s6%;i2<!s6%1!s6$<O3S6JO6!}Q'VO2S6KQ6!|e%g00mES6L!~j%1!uq&!{l%A!|l$6MQ6BQ6CQ6FQ6!|F$!u{2g00mjS6NQ11f1O2Q!{=,nHS6O!v/9!vF@<Q6=g00nlS6P!v>$=O2S6Q!v9&S6RQ2iQ68O1Q6RO8!vI;i2=4__x!'t|$=!sn$8Q19!#Q:$!s0$!uU$S!xR-=f0p+03Ff4O2!v{'>7!vk$3!v|%>i2?!s7&!v}%?i2@4cstr!s4$@Q!vi,!vW511Q4{Q62g00oOg010;S6T!}}$10dS6U!sJ$\O2Q!s<$Q!s7&!'^/%2!s6'[O2O3O3g011MO2!wT'O3!wV,129S6V!si$!z^%f1Q!wf%2O2S6WO4!zo,!wf[Q!wa&!'wR%2S6X!zy'!wc+!t&Ug012WS6Y!t5$QQ6XO3Q!#4z'2_O2S6Z!t54!tz@QQ6HQ!|e+O8!yF=!y>%i2A4__x!#8+$A!w|&6S!#8T%!v`&[!'RG%Cf2!#4/3!y_%!s+$A!#:G'EO!|}$Ff3f6O4!yq%!yf%!y[%!yS%O3S6\O6!#<<+6K!}A1]!#;/'5|Q6KO2O2eg013:S6^Q2cQ4LO2S6_g013ZS6`Q1^Q4KO2S6aO6!#<:118Q5z!u3&0125!zwD!#5P2!yv%Wf!y{+!ylc!xc+!yo%!+'@%2O3S6b!xs$!xhR!s[%!xh,!xfA!x^0!#>1%f1!'Wy'8Q6[!#8`2!xS<6O3!xQ;Q6KQ!xR$18Q6]!sx$eS6c!#B'/18Q5y!wa,3!#@=/18Q5~!w~-S6dg015JS6e!yK&1Y!#@9$6f!sM$!s<,4hO2S6g!s<$S6hg0165S6i!uj,11f0i2B1x!t%$B!s9%!}L%6ZQ4BO1i2C1y!sD$C!sJ%S6jQ6fQ6gg0178S6k!st'!s%-2]!t$$!s{'!s18!sJ$Q11Q5t!t?%7^!tJ+8A!}1%0O2O4!un&!v9&S6l!v6$Y!s^%Q1YO2Q5{Q4hg018eS6m!vo$!tX+^Q2^!t[;!#A1$1!#Ec'!uW'n!|U$h!sD&4hO2O<S6oOBQ1GQ1G!tH'!vs$pO<!|J0!#>n`!{x%>!#5U%!x,%q!#5h%!#>gC6h!#>_&!s+$;!s+$<O4Q5xQ!#>N$8Q5|!z@%Q6_Q6aO6O9O6Q5qQ!#Ij'PQ4MQ4N!#Ij=!#IM+NO2S6r!z/+6r!#IM+6s!#IMD5zQ!sd1!{'%t!#I4$!{S%!{p'fQ60f5Q6rQ6!s4$!w,a<!#9Y+1fO2S6u!#BcC!#DO$f!#Bc+!xdnu!#:P/!#D7?f!#D7/!xV03S6vO6!#3u'!w&%6]!w&+6t!#97&Q!#92%PO2S6wQ!#9,%OO2S6xO6Q!#4K46s!#4K5fQ6dQ!#42+f!x,&y!#42/f!{'&!#9o$S6{Q!#4,2!#4$+6jQ6yQ6zQ!#3Z^6l!vC$f!}['f!~}'Q!}w-!}lxuQ!}aN{!}a:6rQ!x4$!wv%!}a&wQ6x!}a'p!}a,SQ4QQ4R!}aHRO2S6!$2/+6|!}a-}!}aI!sd0!xZ%~!}a7hQ60f6Q6|!}a$h!}anhO2S70!}aJh!}aw70!}aMh!}a?71!}a8!w&&6~!}a3SO2S72!}a&!#p~/73!}i9}!}i6h!}i1h!x5%74!}i0h!}i%75!}i%76!}iA74Q75!}idh!t\$t!xU'!}i~!}i-70!}iN76!}i;|Q!x<$!w~%!}i%72Q73!}i'o!}i,WQ4TQ4U!}iHUO2S7!$0>+77!}i,78!}iH!sd1!xZ%9!}i7kQ60f7Q77!}i$k!}inkO2S7:!}iJk!}ix:!}iMk!}i@;!}i7!w&'79!}i3WO2S7<!#<L&VO2S7=!}a878!}a6k!}a1k!x,&>!}a0k!}a&?!}a&@!}aB>Q7?!}adk!t\$t!xM'!}a~!}a/:!}aO@!}a:77Q!x4$!wv%!}a&<Q7=!}a'n!}a,[Q4XQ4Y!}aHYO2S7A!|{,A!}a-B!}aI!sd0!xZ%C!}a7pQ60f8Q7A!}a$p!}anpO2S7D!}aJp!}axD!}aMp!}a@E!}a8!w&&7C!}a3[O2S7F!}a'ZO2S7G!}a9B!}a6p!}a1p!x,&H!}a0p!}a&!+[K$S7J!}aBHQ7I!}adp!t\$t!xM'!}a~!}a/D!}aOJ!}a;AQ!x4$!wv%!}a&FQ7G!}a'm!}a,_Q4\Q4]!}aH]O2S7K!|{,K!}a-L!}aI!sd0!xZ%M!}a7rQ60f9Q7K!}a$r!}anrO2S7N!}aJr!}axN!}aMr!}a@O!}a8!w&&7M!}a3_O2S7P!}a'^O2S7Q!}a9L!}a6r!}a1!#Vq%7R!}a0r!}a&S!}a&T!}aBRQ7S!}adr!t\$t!xM'!}a~!}a/N!}aOT!}a;KQ!x4$!wv%!}a&PQ7Q!}a'l!}a,cQ4`Q4a!}aHaO2S7U!|{,U!}a-V!}aI!sd0!xZ%W!}a7uQ60f:Q7U!}a$u!}anuO2S7X!}aJu!}axX!}aMu!}a@Y!}a8!w&&7W!}a3cO2S7Z!}a'bO2S7[!}a9V!}a6u!}a1u!x,&\!}a0u!}a&!#jv$S7^!}aB\Q7]!}adu!t\$t!xM'!}a~!}a/X!}aO^!}a;UQ!x4$!wv%!}a&ZQ7[!}a'k!}a0dQ4e!}aHeO2S7_!|{,_!}a-`!}aI!sd0!xZ%a!}a7xQ60f;Q7_!}a$x!}anxO2S7b!}aJx!}axb!}aMx!}a@c!}a8!w&&7a!}a+!xk&!}K7`!}K6x!}K1x!wo&d!}K0x!}K&e!}K&f!}KBdQ7e!}Kdx!t\$t!x7'!}K~!}K/b!}KOf!}K;_Q!wv$!w`%!}K6j!}K,jQ4fQ4g!}KHgO2S7g!|e,g!}K-h!}KI!sd0!xZ%i!}K7zQ60f<Q7g!}K$z!}KnzO2S7j!}KJz!}Kxj!}KMz!}K@k!}K8!w&&7i!#<-2jO2S7l!#<-&iO2S7m!}a9h!}a6z!}a1z!x,&n!}a0z!}a&o!}a&p!}aBnQ7o!}adz!t\$t!xM'!}a~!}a/j!}aOp!}a;gQ!x4$!wv%!}a&lQ7m!}a'i!}a,nQ4kQ4l!}aHlO2S7q!|{,q!}a-r!}aI!sd0!xZ%s!}a7}Q60f=Q7q!}a$}!}an}O2S7t!}aJ}!}axt!}aM}!}a@u!}a8!w&&7s!}a3nO2S7v!}a'mO2S7w!}a9r!}a6}!}a1}!x,&x!}a0}!}a&!#|N$S7z!}aBxQ7y!}ad}!t\$t!xM'!}a~!}a/t!}aOz!}a;qQ!x4$!wv%!}a&vQ7w!}a'h!#<D/oQ4p!}aHpO2S7!%0V+7{!}a-|!}aI!sd0!xZ%}!}a620Q60f>Q7{Q6!s4$!}al20O2S7~!}aI20!}ax~!}aL20!}a?80!}a8!w&&7}!#Fi+!#7N$!}K7|!}K520!}K02!$T|%81!}K/20!}K%8!$C[$S83!}KA81Q82!}Kc20!t\$t!x7'!}K~!}K/~!}KN83!}K;{Q!wv$!w`%!#<-5g!#Q6/qQ4r!}KHrO2S8!%0z+84!}K,85!}KH!sd1!xZ%6!}K73Q60f?Q84!}K$3!}Kn3O2S87!}KJ3!}Kw87!}KM3!}K@8!}K7!w&'86!#Q6E85!}K63!}K13!wo&9!}K03!}K&:!}K&;!}KB9Q8:!}Kd3!t\$t!x7'!}K~!}K-87!}KO;!}K:84Q!wv$!w`%1!#Q64f!}K,uQ4sQ4t!}KHtO2S8!%17+8<!}K-=!}KI!sd0!xZ%>!}K77Q60f@Q8<!}K$7!}Kn7O2S8?!}KJ7!}Kx?!}KM7!}K@@!}K8!w&&8>!#FS2uO2S8A!#FS&rO2S8B!}a9=!}a67!}a1!$3F%8C!}a07!}a&D!}a&E!}aBCQ8D!}ad7!t\$t!xM'!}a~!}a/?!}aOE!}a;<Q!x4$!wv%!}a%8AQ8B!}a'e!}a,xQ4vQ4w!}aHwO2S8F!|{,F!}a-G!}aI!sd0!xZ%H!}a79Q60fAQ8F!}a$9!}an9O2S8I!}aJ9!}axI!}aM9!}a@J!}a8!w&&8H!}a3xO2S8K!}a'!x<$L!}a9G!}a69!}a19!x,&M!}a09!}a&N!}a&O!}aBMQ8N!}ad9!t\$t!xM'!}a~!}a/I!}aOO!}a;FQ8!$Y'%8H!}a'KQ8L!}a'd!}a,~Q4yQ4z!}a0!|r6!}c&zO2S8P!|},PQ2^!$lc'1S8QO2!}/7;!sr&!$z?,8QO2S8Rp!$z?18SfBQ8P!}W$;!}Wn;O2S8T!}WJ;!}WxT!}WM;!}W@U!}W8!w\3!}U&~O2O1S8VO2S8!#{m,c!wa018Q8R!}T,5S8X!}K-;!ws&Y!}K0;!%;/+S8Z!}P&[!}PBYQ8Z!}Pd;Q2;!}P';O2Q8Q!tY'Q!$dqM6n!zw'!sd+!#\\%!uM'O<S8\!~M~!y&%;!tB0S8]!~]L[!~];PQ!y:$18Q8!#|X%!~U%c!~U+53Q50Q51!#=82]!#=855!te$^!yu,^!#=8,_!#=8H!sd2Q1]O1S8`O2S8!#|X62?Q!#374!sT$b!#373cfCQ8^Q6!s\$!#37l?O2S8d!#37I?!#37wd!#37L?!#37?e!#377!wZ&8a!#=h153O2S8fQ6`Q1]Q52O2S8g!#=h/]!#=h&_!#=h5!x%$18Q8b!#3W/h!#3W,?!x;&i!#3W/?!{l$>O1S8jO2S8!$R0$S8l!#3ZAiQ8k!#3Zc?Q2?!#3Z&?O2Q8`Q8j!#3UR]Q8j!sk&8j!#3F$m!#3F~!y9$;!t='S8n!#3AKl!#3A:^Q!yD$!y-%!#>x%fQ8g!#>x&b!#3I+6Q54Q55!#3IG5O2S8o!~c,o!#3I,p!#3IH!sd0!yV%q!#3A6BQ8cfDQ8o!~q$B!~qnBO2S8r!~qJB!~qxr!~qMB!~q@s!~q8!w&&8q!~q36O2S8t!~q%!%Q3'8u!~t9p!~t6BQ!~`0B!x0&v!~`0B!{-&w!~X&x!~XBvQ8w!~XdBQ2B!~X'B!~X+!}o~!}o$rQ!}dNx!}d;oQ!x7$!wy%!}d&tQ8u!}d'a!}d,:Q57Q58!#TAF58O2S8!&#p+8y!}d-z!}dI!sd0!#O:${!}d7DQ60fEQ8y!}d$D!}dnDO2S8|!}dJD!}dx|!}dMD!}d@}!}d8!w&&8{!}d3:O2S8~!#TA%59O2S90!#TA8z!}a6D!#TA0D!x,%9!#t+0D!#TA$9!#t+%9!#t+A91Q9!#t+dD!t\$t!xM'!#TA~!#TA,|!#TAM9!#t+:8yQ!x4$!wv%!}a&~Q90!}a'`!}a,=Q5;Q5<!}aH<O2S9!#sF+9!#t+,9!#t+H!sd1!xZ%!#t+7FQ60fFQ9!#t+$F!}anFO2S9!#t+JF!}aw9!#t+MF!}a?9!#t+7!w&'96!}a3=O2S99!}a'!x<$:!}a89!#tB6F!}a1!#d'%9;!}a0F!}a&<!}a&=!}aB;Q9<!}adF!t\$t!xM'!}a~!}a-9!#tBN9=!}a:94Q9!#tB%9!#tB&99Q9:!}a'_!#i_-5>Q5?!}aH?O2S9!%{{+9>!}a-?!}aI!sd0!xZ%@!}a7IQ60fGQ9>!}a$I!}anIO2S9A!}aJI!}axA!}aMI!}a@B!}a8!w&&9@!}a+!#di%!}K7?!}K6I!}K1I!wo&!#t+0I!}K&!#t+%9!#t+A9CQ9!#t+dI!t\$t!x7'!}K~!}K/A!}KO!#t+:9>Q!wv$!w`%1!#iI4^!}K0@Q5A!}KHAO2S9!#sF+9!#t+,9!#t+H!sd1!xZ%!#t+7KQ60fHQ9!#t+$K!}KnKO2S9!#t+JK!}Kx!#t+MK!}K@!#t+7!w&'9H!}KG!#sn6K!}K1!$uS%9K!}K0K!}K&!$q5$S9M!}KBKQ9L!}KdK!t\$t!x7'!}K~!}K/!#snN9M!}K;FQ9!#sn%9!#sn7]!$;Y-5BQ5C!}KHCO2S9N!|e,N!}K-O!}KI!sd0!xZ%P!}K7MQ60fIQ9N!}K$M!}KnMO2S9Q!}KJM!}KxQ!}KMM!}K@R!}K8!w&&9P!$;YE9O!}K6M!}K1M!wo&S!}K0M!}K&T!}K&U!}KBSQ9T!}KdM!t\$t!x7'!}K~!}K/Q!}KOU!}K;NQ!wv$!w`%1!$;Y4\!#Px+IQ5DQ5E!#fAGEO2S9V!|e,V!}K-W!}KI!sd08`O2S9X!}K7QQ8cfJQ9V!}K$Q!}KnQO2S9Y!}KJQ!}KxY!}KMQ!}K@Z!}K8!w&&9X!#Px2IO2S9[!#r4&HO2S9\!#f>79W!}a6Q!#f>0Q!x,&]!}a0Q!#f>$9^!}a&_!}aB]Q9^!}adQQ2Q!}a'Q!#f>~!#f>-9Y!#f>M9_!}a;VQ!x4$!wv%!}a%9[Q9\!}a'[!}a,MQ5JQ5K!}aHKO2S9`!|{,`!}a-a!}aI!sd0!xZ%b!}a7SQ8cfKQ9`!}a$S!}anSO2S9c!}aJS!}axc!}aMS!}a@d!}a8!w&&9b!}a3MO2S9e!}a'LO2S9f!}a9a!}a6S!}a1S!x,&g!}a0S!}a&!$q5$S9i!}aBgQ9h!}adSQ2S!}a'S!}a~!}a1c!}aOi!}a;`Q!x4$!wv%!}a&eQ9f!}a'Z!}a,PQ5NQ5O!$;YH5OO2S9j!|},jQ!$;L:UQ8SfLQ9j!|z$U!|znUO2S9k!|zJU!|zxk!|zMU!|z@l!|z8!w#0!$:|'5PO2!#5m$m!$:y5UQ!$:e/U!$:e$9!$y}/2U!$6z,9!$z&%9!$z&A9nQ9!$z&c2UQ2U!|\'U!$:e0!$9m~!ws%!$9]L9!$z/:9jQ!ws$18Q9m!|a%!|Y%W!|Y,TQ5QQ5!%lVG5RO2S9!$yA+9!$z#,9!$z#H!sd1!#KS$!$z#62WQ60fMQ9q!}@$W!}@nWO2S9!$z#I2W!}@x!$z#L2W!}@@!$z#7!w&'9!$z#25TO2S9!$z#&!&S/19!$z189!$z152W!#Pd0W!x7&!$z1/2W!#Pd%!$z1%9!$z1A9xQ9!$z1c2W!t\$t!xW'!#Pd~!#Pd,!$z1N9!$z1:9qQ9!$z1%9!$z1&9vQ9!$z1&!&Mc'HQ!&Wv&Q2YO2S9{Q4~O3!}x'O4!$PI-5UQ9{!#;nH9!x3$!%w/+9|!#;n;YQ8SfNQ9|!}T$Y!}Tn!uG$}!}TJY!}Tx}!}TMY!}T@~!}T8!w#1VO2S:0!#;a5Y!#;a0Y!#;a$:!$+R0Y!#;a,:!$+W%:!$+WA:1Q:!$+WdYQ2!&5;&2Y!#;a~!#;a4}!#;aM:!$+\:9|Q!wf$18Q:0!#;a,!'>J,3CQ2!&Z>,Q5sO3S:4eQ:4ei2D2H!&<D$Di2E3H!&HM%Ei2F2H!&H{$F!s8'G2H!sD%Gi2H2H!&BN$Hi2I2H5!s2$Ii2J2H!u0%Ji2K2H!u6%Ki2L2H8!s2$Li2M2H!u=%Mi2N3H1!uP%Ni2O3H1!t0%Oi2P3H1!tO%Pi2Q3H1!tu%Qi2R3H1!tK%Ri2S3H1!tL%Si2T3H1!tM%Ti2U3H1!tN%Ui2V3H1!tO%Vi2W3H1!tP%Wi2X3H2!tP%Xi2Y3H2!tP%Yi2Z3H2!tP%Zi2[3H2!tP%[i2\3H2!tP%\i2]3H2!tP%]i2^3H!x%&^i2_3H!x0&_i2`3H2!tP%`i2a3H!x9&ai2b3H3!zU%b!s+$a!&='$!&vq'1012!&vz%!sY%!s+$!sR&!s+$`!sX'1!sX9`!s^'0!s2$012_!t2+1!sX8_!s^'0!s2$012^!sXB^!s^'0!s2$01!&?C&!sX<]!s^'0!s2$012\!u>+!sX9\!s^'0!s2$01!&{D&!sX<[!s^'0!s2$012Z!sXBZ!s^'0!s2$012Y!sXBY!s^'0!s2$012X!sXBX!s^'0!s2$012W!vJBW!s^'0!s2$012V!sXBV!s^'0!s2$012U!sXBU!s^'0!s2$012T!u>BT!s^'0!s2$012S!sXBS!s^'0!s2$012R!sXBR!s^'0!s2$012Q!sXBQ!s^'0!s2$012P!sXBP!s^'0!s2$012O!sXBO!s^'0!s2$012N!sXBN!s^'0!s2$012M!sXBM!s^'0!s2$012L!sXBL!s^'0!s2$012K!sXBK!s^'0!s2$012J!sXBJ!s^'0!s2$012I!sXBI!s^'0!s2$012H!sXBH!s^'0!s2$012G!sXBG!s^'012D!sX20!sX>!sR%F!sXCi2c2Hb!sX$c!sd%i2d2H!sp%di2e1!u%%e!so$c!s+$3i2f1!#6r$fi2g4segs!s4$go").
Qed.

  Ltac hitD :=
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc;
    pose proof len_av;
    peel; first [ apply rdn_wbytes_hit8; unorm; lia
                | match goal with |- rdn _ (wbytes _ ?a ?bs) ?a _ = _ =>
                    rewrite <- (length_N_to_le_bytes 4) at 1; apply rdn_wbytes_hit; rewrite length_N_to_le_bytes; unorm; lia end ].

  (* [comment removed for export] *)
  Lemma D_main_tid : forall segs,
    rdn segs D (Z_to_bv 64 0x72f88) 4 = Some (word_to_le_bytes 4 tid).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    pose proof (rdn_wbytes_hit segs (word_to_le_bytes 4 tid)) as Hh.
    rewrite length_N_to_le_bytes in Hh. apply Hh. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_guard : forall segs,
    rdn segs D (Z_to_bv 64 0x93298) 8 = Some (canary_bytes rdraw).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_guard; [reflexivity | reflexivity | lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_guard_w : forall segs,
    rdn segs D (Z_to_bv 64 0x93298) 8 = Some (word_to_le_bytes 8 (canary_w rdraw)).
  Proof. intros segs. rewrite w8_canary. apply D_main_guard. Qed.

  (* [comment removed for export] *)
  Lemma D_main_pagesize : forall segs,
    rdn segs D (Z_to_bv 64 0x932e8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 4096)).
  Proof.
    intros segs. pose proof (u64_range tid). pose proof len_av. subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma D_main_self : forall segs,
    rdn segs D (Z_to_bv 64 0x72f68) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x72f68)).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_canary : forall segs,
    rdn segs D (Z_to_bv 64 0x73020) 8 = Some (word_to_le_bytes 8 (canary_w rdraw)).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Variable regs : bvmap 5 word.
  Variable mem : word -> option byte.
  Hypothesis ME : main_entry sp0 inp mbase rdraw tid regs mem.

  (* [comment removed for export] *)

  Lemma main_entry_tid : forall segs,
    rdn segs mem (Z_to_bv 64 0x72f88) 4 = Some (word_to_le_bytes 4 tid).
  Proof.
    intros segs. rewrite (main_entry_rdn_data sp0 inp mbase rdraw tid regs mem ME)
      by (rewrite stack_max_size_val; unorm; lia). apply D_main_tid.
  Qed.

  (* [comment removed for export] *)
End Facts.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
