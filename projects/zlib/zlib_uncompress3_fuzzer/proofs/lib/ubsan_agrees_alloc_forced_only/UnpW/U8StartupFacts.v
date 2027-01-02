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
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_zlib_uncompress3_fuzzer_ubsan.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StartupTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.ArgvEnv OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefLayout OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.DrawDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8StartupDefs OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U8Startup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U8StartupFacts () := KReplay.lz_vm "##\II47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!se$!t,'7Numbers7BinNums1Z!sD/!tK23nat!sE45Logic2eq!s_>4bool00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW>U8StartupFacts<D_main_missbK!tbA1C8!tbt8PropExec9u64_range!vR83and00C56Stdlib6ZArith6BinInt1Z2leK!wn?1C45stdpp9bitvector;definitions;bv_unsigned!sn>N02!sD=8positive!sKI3!uB>t!sB<3pow!u_@2C!{TJ5State8in_hwcapC!xi<andbC4!t^&4Bool!s'$=andb_true_iff!zl~!zl/@!y7$_disjoint_!zp>prod01!wPG1K!}z@2!sEA1!wr=leb!sC=add!sC<6of_nat!#3%;6option00I!{<@2bv00!}j~c3rdn!xh{=!xh+Defs6!#4U$!}|A7Z_to_bvK!vVC2!zm~!zm/B!zm2djw!tH~!tH/3djw!#9r8or00!~K<3fst!sC=sn!zq>leb_leC!tB78eq_ind_r!zJv7CatExec6wbytes!#5TJ>Riscv!sE+@word_to_le_!sn%!{<~!{<-envp_w!t;~!t;/auxv!t;~!t;04pn!t9~!t90:progname_w!#8\<lis!#7p>!sF%!#@nwDraw!wE$lw_val!t1~s4rnd4!t/~s8canary!w/4!#FU+1!~A~>rdn_!~E%_out!t8wStepTac6u_Z2bvI!#A+&9micromega:ZM!s1';!#5X$!tH$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#K?<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4fi!#;}=>pow_pos_nonneg!#=I74True!#Lj=:pow!sf&!vlI5!w^E7!t<34Znat5Nat2Z9is!t==!{=,2!{=F8!tXE!sm7!}<;2!uvD5Psatz06!sOK!tLO1!v,@3!uaE3!#BY;6length!#6[}D!t0%_N!#A</!u%5;ZifyClasses;rew_iff_rev!sQB5mkrel!#DL8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Abbreviation RPH := TgtO_zlib_uncompress3_fuzzer_ubsan.M.phdrs.

(* [comment removed for export] *)
Definition D_main_cells : list (Z * nat) :=
  [(0x74230%Z, 8%nat); (0x94590%Z, 8%nat); (0x945f0%Z, 8%nat); (0x945b8%Z, 8%nat); (0x94580%Z, 8%nat); (0x94578%Z, 8%nat); (0x94328%Z, 8%nat); (0x94338%Z, 8%nat); (0x94330%Z, 8%nat); (0x945a0%Z, 8%nat); (0x945a8%Z, 8%nat); (0x74310%Z, 8%nat); (0x742f8%Z, 8%nat); (0x74238%Z, 8%nat); (0x94588%Z, 1%nat); (0x74260%Z, 4%nat); (0x74258%Z, 4%nat); (0x742d0%Z, 8%nat); (0x742b0%Z, 8%nat); (0x74240%Z, 8%nat); (0x74248%Z, 8%nat); (0x74250%Z, 8%nat); (0x94568%Z, 4%nat); (0x9456c%Z, 4%nat); (0x94569%Z, 1%nat); (0x742f0%Z, 8%nat); (0x241b0%Z, 1%nat)].

Definition range_disjoint_b (a : Z) (n : nat) (c : Z * nat) : bool :=
  ((a + Z.of_nat n <=? fst c) || (fst c + Z.of_nat (snd c) <=? a))%Z.

Definition D_main_missb (a : Z) (n : nat) : bool :=
  forallb (range_disjoint_b a n) D_main_cells && (0 <=? a)%Z && (a + Z.of_nat n <=? 0x95000)%Z.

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
    ltac2:(KReplay.run1z (kr_t_U8StartupFacts ()) [] "#/[$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g000PO1g001OS1!s-$mS12g002LS13g002fS14g003Ff1f0O2g005:S15O3g005ZS16p,3tid!sk$7@S17g007[S18g0087S19g008US1:g009?S1;g009]S1<Q!s%1g00:BS1=O1O1S1>O1S1?O1!s4%@O1S1A!t7&2S1B!tV$:gS1CQ1Bg00;Cg00;`S1D!ss$!sk&EQ1DQ!sc%FO2S1GO2O2Q16g00<>S1Hp,3inpO1O1Q17Q18Q19Q1:Q1AQ!sB-2S1IO2Q1CQ1IQ!si'4!s%$7Q13Q!v<$=5S1J!v?%Q15O3!sB+f!s6%S1K!s6&1!s6&LO2pB1!wL$M!sT$L!sG&0!sG$O2!s5%Q1Jf2f1!s}&S1N!s[%Q1N!t1,3!tA&K!sy'g00=S!t\%f1n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1S1O!uR'MpB1120!s+$1S1Pf0Q1JQ1Jg00>4S1Qf5f4g00?lS1RQ11Q12Q!wC&!x>,@LS1SQ1S!s=-S!xd1S!s+'S!w{&O1S1T!s/%!s5'UO1S1VO1S1W!s9'X!sF/Yg00A1S1ZQ!s%7g00APS1[!sR%\!s,%]!sd,^O4S1_O3!uT$!uL$Q!uG:!u3-S!u0-!uB5>!t$%`!s,%a!s,%b!t?'cO1S1dO1S1eO1S1fO!uc0gQ!t`%h!t`L!s%%!sw$i!sr/O1S1j!st&k!stF!sq+!te$l!so1m!so&n!teI<Q1fO1S1o!sj/p!sj&q!t[O!vs%c!sj'r!te1s!sy&t!syI!x18b!sy1u!s51v!t0&w!u'LuO1S1x!sj/y!sj&z!v[I!sb0{!sb&|!w?LlO1S1}!sj/~!sj%20!u:I!sb/21!sb&2!|0R!s2%U!sq,!s{/3!s{&4!xxRSQ!~f$25O1S26!sr%7!t#/8!t#&9!t#I!#3M-2:!sb&;!sbI!{A/2<Q1ZQ1[O1O4S2=!wqL!uI%WO1S2>O!vB2?Q1]O4S2@!vBL<Q2>O1S2AO1S2B!sr/C!sr&D!x3N!v~%!sl/E!v?&F!#4IN<Q25!so1O1S2G!sq&H!vIK!uK%I!sj/J!sj&K!v?H!sb1L!sb&M!tNH!vk1N!sb&O!#3zKr!s_%P!s,%Q!s,%R!wZ&S!smCSQ!s`%!s]%T!s]&U!s]=SQ!t2'V!zU/W!ubI!|^0X!ub&Y!xaQ!s/,!s%+`!s},!s$5S2Z!tx/[O3Q15O2!s$Wg00AoS2\Q19f!si$S2]Q2\g00BLS2^f5g00BiS2_f4O1O!}L8!s%8SQ!#=_$!u9=`O2S2af3O!#D'+Q2]!#By%!s4%a!#Ca'!sG'1J!vv&6f5Q!#?m,!s5$h!s51k!s51n!s51q!s51t!s51w!s51z!s51|!s50!#8v,!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!z=_Q!z8%6!s2$!xi/\Q2^f6Q2_f5!z6$2`!sG,g00CIQ10g00CkS2bQ1;Q1?O1S2cO1S2d!yv%eg00DNS2ff8g00Enp,3sp0!#Km$p,5rdraw!#M8%4S2gg00G[S2hQ1Af7O2S2if6O4Q2ff8Q2bQ1AO1g00HAS2jQ2dO1pB0000S2kQ!sP%O3f0!zc38f7!zc/!s5$h!s51k!s51n!s51q!s51t!s51w!s51z!s51|!s50!zc-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!zcf8O!zc89Q2_f8!zc3OQ!#Oi'Qf;f:!xv/!s5$h!s51k!s51n!s51q!s51t!s51w!s51z!s51|!s50!xv-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xv_S2l!xy&;O2S2mf!v[$!#:Z'l!y20m!#:Z7Qf<f;!xz/!s5$h!s51k!s51n!s51q!s51t!s51w!s51z!s51|!s50!xz-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!~r`!~f119f<!s;-2eQ2ff>Q2gQ!#9H$=O2S2nf<!#9H$>Q2kQ!s5%!#9,1Qf>f=!y6/!s5$h!s51k!s51n!s51q!s51t!s51w!s51z!s51|!s50!y6-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!y6q?!#8j3QfAf@!x[$S2o!tG&!s8$!x^,!s5$k!s51n!s51q!s51t!s51w!s51z!s51|!s50!x^-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x^]S2p!#8[1o!xo0p!#8[4QfBfA!~H&!sP,!t\%!s@$!xs,!s5$k!s51n!s51q!s51t!s51w!s51z!s51|!s50!xs-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xs]!#8L1D!#8L+CO2S2qfB!#8L$DQ2kQ!s5%!#8L-QfDfC!y#:EfD!y#/!s5$k!s51n!s51q!s51t!s51w!s51z!s51|!s50!y#-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!y#d!#8=+GfF!x5$S2r!t0&!s8$!x8,!s5$n!s51q!s51t!s51w!s51z!s51|!s50!x8-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x8[S2sf1O!#8+-r!#8+/s!#8+6HfG!}i&!~'3!s@$!xb,!s5$n!s51q!s51t!s51w!s51z!s51|!s50!xb-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xb[!#7s1J!#7s+IO2S2tfH!#7s$JQ2kQ!s5%!#7s0JfI!xn:KfJ!xn/!s5$n!s51q!s51t!s51w!s51z!s51|!s50!xn-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xnb!#7b+MfL!w|$S2u!t-&!s8$!x#,!s5$q!s51t!s51w!s51z!s51|!s50!x#-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x#YS2v!#7Q1u!#7Q/v!#7Q6NfM!}G&!}a3!s@$!xQ,!s5$q!s51t!s51w!s51z!s51|!s50!xQ-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xQY!#7@1P!#7@+OO2S2wfN!#7@$PQ2kQ!s5%!#7@0PfO!x]:QfP!x]/!s5$q!s51t!s51w!s51z!s51|!s50!x]-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x]`!#7/+SfR!wk$S2x!t+&!s8$!wn,!s5$t!s51w!s51z!s51|!s50!wn-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wnWS2y!#6v1x!#6v/y!#6v6TfS!|}&!}?3!s@$!x@,!s5$t!s51w!s51z!s51|!s50!x@-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x@W!#6e1V!#6e+UO2S2zfT!#6e$VQ2kQ!s5%!#6e0VfU!xL:WfV!xL/!s5$t!s51w!s51z!s51|!s50!xL-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!xL^!#6T+YfX!wZ$S2{!t&&!s8$!w],!s5$w!s51z!s51|!s50!w]-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w]US2|!#6C1{!#6C/|!#6C6ZfY!|[&!|u3!s@$!x/,!s5$w!s51z!s51|!s50!x/-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x/U!#621\!#62+[O2S2}fZ!#62$\Q2kQ!s5%!#620\f[!x;:]f\!x;/!s5$w!s51z!s51|!s50!x;-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x;\!#5y+_f^!wI$S2~!t$&!s8$!wL,!s5$z!s51|!s50!wL-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wLSS30!#5h1~!|%/30!#5h6`f_!|9&!|S3!s@$!wv,!s5$z!s51|!s50!wv-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wvS!#5W1b!#5W+aO2S31f`!#5W$bQ2kQ!s5%!#5W0bfa!x&:cfb!x&/!s5$z!s51|!s50!x&-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!x&Z!#5F+efd!w8$S32!s~&!s8$!w;,!s5$|!s50!w;-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w;QS33!#5503!$2V/33!#556ffe!{o&!|13!s@$!we,!s5$|!s50!we-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!weQ!#4|1h!#4|+gO2S34ff!#4|$hQ2kQ!s5%!#4|0hfg!wq:ifh!wq/!s5$|!s50!wq-!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wqX!#4k+kfj!w#$S35!s|&!s8$!w&,kfj!w&/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w&OS36!#4Z15!#4Z/6!#4Z6lfk!{M&!{g3!s@$!wT,lfk!wT/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wTO!#4I1n!#4I+mO2S37fl!#4I$nQ2kQ!s5%!#4I0nfm!w`:ofn!w`/ofn!w`/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w`V!#48+qfp!vn$S38!sz&qfp!vq/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!vqMS39!#4#18!#4#/9!#4#6rfq!{'&!{E3rfq!wC/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wCM!#3n1t!#3n+sO2S3:fr!#3n$tQ2kQ!s5%!#3n0tfs!wO:uft!wO/!s5$2!s514!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!wOT!#3]+wfv!v]$S3;!sx&!s8$!v`,!s5$4!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!v`KS3<!#3L1;!#3L/<!#3L6xfw!za&!z{3!s@$!w2,!s5$4!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w2K!#3;1z!#3;+yO2S3=fx!#3;$zQ2kQ!s5%!#3;0zfy!w>:{fz!w>/!s5$4!s519!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!w>R!#3&+}f|!vL$S3>!sv&!s8$!vO,!s5$9!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!vOIS3?!~q2>!~q0?!~q7~f}!z?&!zY3!s@$!vy,!s5$9!s51;!s51=!s51@!s51D!s51F!s51H!s51K!s51M!s51O!s51S!s51U!s51W!s51Y!s51!vyI!~`1p+01A!~c+p+01@O2S3@f~!~f$!sE&kQ!s8%!~i0!sB$!sX$!w<9p+01B!sg&!wB+!s;/9!s;7;!s;7=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!xDP!#3f'p+01Dp+01C!wC$S3A!t$,!s>'!wF0!s;';!s;7=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wFGS3B!#4]1A!#4]/B!#4]5p+01E!t7$!|,&!|M6!sF'!wp0!s;';!s;7=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wpG!#5T4G!#5T/FO2S3C!s|$!#5W'GQ2kQ!s;+!#5Z3G!s^$!x3=H!sj&!x30!s;';!s;7=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!x3N!#5C/Jp+01I!w+$S3D!s~,!s>'!w/0!s;'=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!w/ES3E!#5+1D!#5+/E!#5+9K!t5$!{W&!{w6!sF'!wY0!s;'=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wYE!#4m4M!#4m/LO2S3F!sz$!#4m'MQ2kQ!s;+!#4m3M!s^$!wt=N!sj&!wt0!s;'=!s;7@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wtL!#4V/Pp+01O!vm$S3G!s|,!s>'!vp0!s;'@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vpCS3H!#4?1G!#4?/H!#4?9!t3%!{%&!{I6!sF'!wB0!s;'@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wBC!#4$4S!#4$/RO2S3I!sx$!#4$'SQ2kQ!s;+!#4$3S!s^$!w]=T!sj&!w]0!s;'@!s;7D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!w]J!#3i/Vp+01U!vV$S3J!sz,!s>'!vY0!s;'D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vYAS3K!#3R1J!#3R/K!#3R9W!t1$!zS&!zs6!sF'!w'0!s;'D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!w'A!#3;4Y!#3;/XO2S3L!sv$!#3;'YQ2kQ!s;+!#3;3Y!s^$!wF=Z!sj&!wF0!s;'D!s;7F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!wFH!~|0\p+01[!v?$S3M!sx,!s>'!vB0!s;'F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vB?S3N!~e2M!~e0N!~e:]!t/$!y}&!zE6!sF'!vl0!s;'F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vl?!~N5_!~N0^O2S3O!st$!~N+_!~N$!s;'!~N4_!s^$!w/=`!sj&!w/0!s;'F!s;7H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!w/F!~70bp+01a!v$$S3P!sv,!s>'!v'0!s;'H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!v'=S3Q!}x2P!}x0Q!}x:c!t,$!yO&!yo6!sF'!vU0!s;'H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vU=!}a5e!}a0dO2S3R!sr$!}a+e!}a$!s;'!}a4e!s^$!vp=!sj'!vp0!s;'H!s;7K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vpD!}J0hp+01g!ui$S3S!st,!s>'!ul0!s;'K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!ul;S3T!}32S!}30T!}3:i!t'$!xy&!yA6!sF'!v>0!s;'K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!v>;!|t5k!|t0jO2S3U!sp$!|t+k!|t$!s;'!|t4k!s^$!vY=l!sj&!vY0!s;'K!s;7M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vYB!|]0np+01m!uR$S3V!sr,!s>'!uU0!s;'M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!uU9S3W!|F2V!|F0W!|F:o!t%$!xK&!xk6!sF'!v#0!s;'M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!v#9!|/421!|//20O2S3X!sn$!|/'21!|/$!s;'!|/321!s^$!vB<22!sj&!vB/!s;+M!s;7O!s;7S!s;7U!s;7W!s;7Y!s;7!vB@!{p/24p+023!u;$S3Y!sp,!s>'!u>0!s;'O!s;7S!s;7U!s;7W!s;7Y!s;7!u>7S3Z!{Y2Y!{Y0Z!{Y925!t#$!wu&!x=6!sF'!uh0!s;'O!s;7S!s;7U!s;7W!s;7Y!s;7!uh7!{B57!{B06O2S3[!sl$!{B+7!{B$!s;'!{B47!s^$!v'=8!sj&!v'0!s;'O!s;7S!s;7U!s;7W!s;7Y!s;7!v'>!{'0:p+029!t|$S3\!sn,!s>'!u#0!s;'S!s;7U!s;7W!s;7Y!s;7!u#5S3]!zl2\!zl0]!zl:;!s}$!wG&!wg6!sF'!uQ0!s;'S!s;7U!s;7W!s;7Y!s;7!uQ5!zU5=!zU0<O2S3^!sj$!zU+=!zU$!s;'!zU4=!s^$!ul=>!sj&!ul0!s;'S!s;7U!s;7W!s;7Y!s;7!ul<!z>0@p+02?!te$S3_!sl,!s>'!th0!s;'U!s;7W!s;7Y!s;7!th3S3`!z#2_!z#0`!z#:!wq$!&$r&!w96!sF'!u:0!s;'U!s;7W!s;7Y!s;7!u:3!yh5C!yh0BO2S3a!sh$!yh+C!yh$!s;'!yh4C!s^$!uU=D!sj&!uU0!s;'U!s;7W!s;7Y!s;7!uU:!yQ0Fp+02E!tN$S3b!sj,!s>'!tQ0!s;'W!s;7Y!s;7!tQ1S3c!y:2b!y:0c!y::G!sy$!vC&!vc6!sF'!t{0!s;'W!s;7Y!s;7!t{1!x{5I!x{0HO2S3d!sf$!x{+I!x{$!s;'!x{4I!s^$!u>=J!sj&!u>0!s;'W!s;7Y!s;7!u>8!xd0Lp+02K!t7$S3e!sh,!s>'!t:0!s;'Y!s;7!t:/S3f!xM2e!xM0f!xM:M!sw$!um&!v56!sF'!td0!s;'Y!s;7!td/!x65O!x60NO2S3g!sd$!x6+O!x6$!s;'!x64O!s^$!u#=P!sj&!u#0!s;'Y!s;7!u#6!ww0Rp+02Q!sx$S3h!sf,!s>'!s{0!s;'!s{,S3i!w`2h!w`0i!w`:S!su$!u?&!u_6!sF'!tM0!s;'!tM,!wI5U!wI0TO2S3j!sb$!wI+U!wI$!s;'!wI4U!s^$!th=V!sj&!th0!s;'!th4!w20Xp+02W!sa$S3k!sd,!s>'!sd'S3l!vs2k!vs0l!vs:Y!ss$!ti&!u16!sF'!t6'!v\5[!v\0ZO2S3m!s`$!v\+[!v\$!s;'!v\4[!s^$!tQ=\!sj&!tQ2!vE0^p+02]!sJ$S3nQ15!v'2n!t$0!%&g$S3o!v-5_!st$!t;+3Q3o!ud0a!ud0`O2S3p!s^$!ud+a!ud$!s;'!ud4a!s^$!t/0g00HcS3qp+02cp+02bQ2[f1O4g00J]S3rg00LHS3sQ18Q!ua%cQ!tx%bO1O2g00LbS3t!&i'%!u{%uO2!sU%Q3uQ2_g00M?S3v!sJ-O1O2!sr$!~H$1Q!tO%d!t,&Yf8O4Q3rQ!tE/d!tE&cO1O2Q!t@,!z\$w!t@,wQ2_Q!t;,Y!t;,d!t;0e!s{&Wf?!t;5e!t;&d!t;2WO3S3x!t;,x!t;1W!t;,e!t;0f!s{&UfF!t;5f!t;&e!t;2UO3S3y!t;,y!t;1U!t;,f!t;0g!s{&SfM!t;5g!t;&f!t;2SO3S3z!t;,z!t;1S!t;,g!t;0h!s{&OfT!t;5h!t;&g!t;2OO3S3{!t;,{!t;1O!t;,h!t;0i!s{&Mf[!t;5i!t;&h!t;2MO3S3|!t;,|!t;1M!t;,i!t;0j!s{&Kfb!t;5j!t;&i!t;2KO3S3}!t;,}!t;1K!t;,j!t;0k!s{&Hfi!t;5k!t;&j!t;2HO3S3~!t;,~!t;1H!t;,k!t;0l!s{&Ffp!t;5l!t;&k!t;2FO3S40!t;+40!t;1F!t;,l!t;0m!s{&Dfw!t;5m!t;&l!t;2DO3S41!t;,1!t;1D!t;,m!t;0n!s{&!$h}$!t;2n!t;&m!t;2@O3S42!t;,2!t;1@!t;,n!t;0o!s{&=p+01!~66o!t>&n!t>2=O3S43!t>,3!t>1=!t>,o!t>/30!s{&;p+01!~9530!t>&o!t>2;O3S44!t>,4!t>1;!t>+30!t>01!s{&9p+01!~<531!t>%30!t>29O3S45!t>,5!t>19!t>,1!t>0!s9%Q24p+01!~?532!t>&1!t>24O3S46!t>,6!t>14!t>,2!t>03!s{&2p+01!~B533!t>&2!t>22O3S47!t>,7!t>12!t>,3!t>04!s{&0p!#r}%!t>24!t>&3!t>20O3S48!t>,8!t>10!t>,4!t>05!s{%1|p+020!t>55!t>&4!t>11|O3S49!t>,9!t>01|!t>,5!t>06!s{%1zp+027!t>56!t>&5!t>2zO3S4:!t>,:!t>1z!t>,6!t>07!s{%1wp+02>!t>57!t>&6!t>2wO3S4;!t>,;!t>1w!t>,7!t>08!s{%1tp+02E!t>58!t>&7!t>2tO3S4<!t>,<!t>1t!t>,8!t>09!s{%1qp+02L!t>59!t>&8!t>2qO3S4=!t>,=!t>1q!t>,9!t>0:!s{%1np!#KG%!t>2:!t>&9!t>2nO3S4>!t>,>!t>1n!t>,:!t>0;!s{%1kp+02Z!t>5;!t>&:!t>2kO3S4?!t>,?!t>1k!t>,;!t>0<!s{%1hp+02a!t>5<!t>&;!t>2hO3S4@!t>,@!t>1h!t>,<!t>0=!s{%1_p+02h!t>5=!t>&<!t>2_O3S4A!t>,A!t>1_!t>,=!t>&1!s%%!#Jm&2\!'L\/8!'Kk$!'L@%4BQ18!sF%S4C!sX,!'L7,4D!'L7%4DQ18f3f2!'L',M\!'L'@21mpB0122i231n!s1$3S4E!tr&4BpB1122!s+$3S4Ff0!v+&?!v+&>O1O2S4GQ2`p+03!u8%Q!s6$O2Q4EQ!sZ$1!|'$Ap+031!sH%!s8&O2g00N<S4H!#MO'3Cg00NZS4IQ!s%n2k!#NJ$Q1YO2S4Jg00P<S4KQ1^g00QD!'+q-O2S4LO2S4MO3S4N!s_'gO2S4OQ!sZ'S1!sZ3PO2S4QO3S4R!sZ'jO2S4S!sZ%!'Rh04TO3S4U!sO'mO2S4V!sO&!s:&!'6N7@!'6,12S4WO2S4XO3S4Y!sa'!t^$Z!tz+T^!'/C0O2S4[O2S4\O3S4]!s\'sO2S4^!s\+VI!s\5_O2S4`O3S4a!s\'vO2S4b!u119O2S4cO2S4dO3S4e!s>'yO2S4fQ!s<%!#R}%Q1{O2S4h!us4?O1S4iO2S4!ve$kO3S4l!sF'~O2S4m!vO@T!vE1nO2S4oO3S4p!sW&2!s>$qQ!t%%r!s<'3O2S4s!ts&t!s<'8O2S4u!t?&4!vI$vO3S4w!sG':O2S4x!sG'xO2S4yO3S4z!sG'<O2S4{g00X:S4|Q2dQ2hQ2c!u-$=O!#TM$XZS4}Q2dO1S4~O3S50O3S51!si'?O2S52!t2$!w|+EO2S53O2S54O3S55!sR'CO2S56!sR%!'[6'57O3S58!sJ'!sb$9!z5Fi!z545:O2S5;O3S5<!su'GO2S5=!su&5=O2S5>O3S5?!sG'JO2S5@Q!v7$5A!s<'LO2S5B!s<&C!s<'NO2S5D!wM%5E!s<'RO2S5F!uL%g00Y:S5Gg00Z]S5H!zg'Q1[O2O1S5IO2S5JO3S5K!sf'TO2S5L!v`&5GQ!s\/]!s\%MO2S5NO3S5O!s\'VO2S5PQ!w|09O2Q!wj%QO3S5!~R'2XO2S5S!|T+\>S5T!|Q+!vX$UO3S5V!sV%p+03BO2S5W!#5g$4S5XQ2e!#\9$f0!#5j%D!#4o'p+03!xH$Y!s`%4O3i241opB0124S5ZQ!#6J/Q5RQ!t%-[Q!sG5O!sG/\!sG6K!sG/]!sG6E!sG/^!sG6C!sG/_!sG6A!sG/`!sG6?!sG/a!sG6<!sG/b!sG68!sG/c!sG65!sG/d!sG61!sG/e!sG54z!sG/f!sG6w!sG/g!sG6t!sG/h!sG6r!sG/i!sG6p!sG/j!sG6l!sG/k!sG6g!sG/l!sG6e!sG/m!sG6a!sG/n!sG6]!sG/o!sG6Y!sG/p!sG6U!sG/q!sG6!{]0r!sG6N!sG/s!sG52k!sG/tQ5Zg00]cS5uQ2eQ5tO2Q5sg00^=S5v!sz&MQ2kQ4J!s_'Q4HQ12Q1^Q12!#Dz'!'j5%5YO2S5w!#A}%B!~w%x!sC&4JO2S5!#b'+5yQ2_f0!sK%zQ5wO2O!'hB$3!t2$1!sj$Q11!t4+f0!t$1{Q!su3Q1^O1S5|O2S5}f0O2O2i251z!s}$5!s}%Q1Y!s{/!v7&!s~,f0O2S5~!tA+!st$60!sN$!tq+5S61f4Q5yg00_gS62Q1YQ4}g00aIS63O1Q10Q63O1g00b5S64Q11!s3%SS65!s3'c1S66g00cUS67!s;'d@S68g00d_S69Q69g00e?S6:g00e_S6;Q11g00fJS6<!uD$9O2S6=g00fmS6>Q!s<&YO2S6?O4g00gTS6@O7g00h4Q!t6&Q6:O2S6Ag00hVf0f2Q5u!#m3$O!'mp%g00iHf0f!#qP&dg00j4!t@%f1O3O4S6Bi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!#GK$!tk$f0i297__arith!sD$9g00jSQ1EQ1FO2S6CQ1C!sT$E!xR%19!s?$!s<'G!#J/&!#Js%6D!sK'EO2S6Eg00k;S6Fg00kW!s|%f1O3!'L6$i2:2Ha!x8$:S6GQ6EQ6F!sf'!t$/!sF$HQ4}Q!xC/Q!x>&Q!x9&Q66!vw,8Q!w}$Q6:Q!ws$Q6?g00l;S6Ig00lb!s9$!wk%!uP$AO3S6JO4Q6@O7Q6AQ6B!vm%!va%!vX'C!zv$GO2f0!vM%i2;6__sat!s6%;i2<!s6%1!s6$<O3S6KO6!}Q'WO2S6LQ62!{O$g00mES6M!~j%1!uq&!{l%A!|l$6NQ6CQ6DQ6GQ6!|F$!u{2g00mjS6OQ11f1O2Q!{=,nHS6P!v/9!vF@=Q6>g00nlS6Q!v>$=O2S6R!v9&S6SQ2jQ69O1Q6SO8!vI;i2=4__x!'ta$=!sn$8Q19!#QD$!s0$!uU$T!xR-=f!~=$Ff4O2!v{'>7!vk$3!v|%>i2?!s7&!v}%?i2@4cstr!s4$@Q!vi,!vW511Q4|Q63g00oOg010;S6U!}}$10dS6V!sJ$\O2Q!s<$Q!s7&!'^/%2!s6'[O2O3O3g011MO2!wT'O3!wV,129S6W!si$!z^%f1Q!wf%2O2S6XO4!zo,!wf[Q!wa&!'w7%2S6Y!zy'!wc+!t&Ug012WS6Z!t5$RQ6YO3Q!#4z'2`O2S6[!t54!tz@RQ6IQ!|e+O8!yF=!y>%i2A4__x!#8+$A!w|&6T!#8T%!v`&\!'RQ%Cf2!#4/3!y_%!s+$A!#:G'EO1!yo%3f6O4!yq%!yf%!y[%!yS%O3S6]O6!#<<+6L!}A1^!#;/'5}Q6LO2O2eg013:S6_Q2dQ4MO2S6`g013ZS6aQ1^Q4LO2S6bO6!#<:118Q5{!u3&0125!zwD!#5P2!yv%Xf!y{+!ylc!xc+!yo%!+&}%2O3S6c!xs$!xhR!s[%!xh,!xfA!x^0!#>1%f1!'X''8Q6\!#8`2!xS<6O3!xQ;Q6LQ!xR$18Q6^!sx$eS6d!#B'/18Q5z!wa,3!#@=/18Q60!w~-S6eg015JS6f!yK&1Y!#@9%g!sM$!s<,4iO2S6h!s<$S6ig0165S6j!uj,11f0i2B1x!t%$B!s9%!}L%6ZQ4CO1i2C1y!sD$C!sJ%S6kQ6gQ6hg0178S6l!st'!s%-2^!t$$!s{'!s18!sJ$Q11Q5u!t?%7^!tJ+8A!}1%0O2O4!un&!v9&S6m!v6$Y!s^%Q1YO2Q5|Q4ig018eS6n!vo$!tX+_Q2_!t[;!#A1$1!#Ec'!uW'o!|U$i!sD&4iO2O<S6pOBQ1GQ1G!tH'!vs$qO<!|J0!#>n`!{x%?!#5U%!x,%r!#5h%!#>gC6i!#>_&!s+$;!s+$<O4Q5yQ!#>N$8Q5}!z@%Q6`Q6bO6O9O6Q5rQ!#Ij'QQ4NQ4O!#Ij=!#IM+OO2S6s!z/+6s!#IM+6t!#IMD5{Q!sd1!{'%u!#I4$!{S%!{p'gQ61f5Q6sQ62Q1g!w,b=!#9Y+1gO2S6v!#BcC!#DO$g!#Bc+!xdnv!#:P/!#D7?g!#D7/!xV03S6wO6!#3u'!w&%6^!w&+6u!#97&Q!#92%QO2S6xQ!#9,%PO2S6yO6Q!#4K46t!#4K5gQ6eQ!#42+g!x,&z!#42/g!{'&!#9o$S6|Q!#4,2!#4$+6kQ6zQ6{Q!#3Z^6m!vC$g!}['g!~}'Q!}w-!}lxvQ!}aN|!}a:6sQ!x4$!wv%!}a&xQ6y!}a'q!}a,TQ4RQ4S!}aHSO2S6!$29+6}!}a-~!}aI!sd0!xZ$70!}a7jQ61f6Q6}!}a$j!}anjO2S71!}aJj!}aw71!}aMj!}a?72!}a8!w&&70!}a3TO2S73!}a&!#q0/74!}i9~!}i6j!}i1j!x5&5!}i0j!}i%76!}i%77!}iA75Q76!}idj!t\$u!xU'!}i~!}i-71!}iN77!}i;}Q!x<$!w~%!}i%73Q74!}i'p!}i,XQ4UQ4V!}iHVO2S7!$0H+78!}i,79!}iH!sd1!xZ%:!}i7mQ61f7Q78!}i$m!}inmO2S7;!}iJm!}ix;!}iMm!}i@<!}i7!w&'7:!}i3XO2S7=!#<L&WO2S7>!}a879!}a6m!}a1m!x,&?!}a0m!}a&@!}a&A!}aB?Q7@!}ad!s%$!}a&m!}a~!}a1;!}aOA!}a:78Q!x4$!wv%!}a&=Q7>!}a'o!}a,\Q4YQ4Z!}aHZO2S7B!|{,B!}a-C!}aI!sd0!xZ%D!}a7pQ61f8Q7B!}a$p!}anpO2S7E!}aJp!}axE!}aMp!}a@F!}a8!w&&7D!}a3\O2S7G!}a'[O2S7H!}a9C!}a6p!}a1p!x,&I!}a0p!}a&J!}a&K!}aBIQ7J!}adp!t\$u!xM'!}a~!}a/E!}aOK!}a;BQ!x4$!wv%!}a&GQ7H!}a'n!}a,`Q4]Q4^!}aH^O2S7L!|{,L!}a-M!}aI!sd0!xZ%N!}a7sQ61f9Q7L!}a$s!}ansO2S7O!}aJs!}axO!}aMs!}a@P!}a8!w&&7N!}a3`O2S7Q!}a'_O2S7R!}a9M!}a6s!}a1!#Vq%7S!}a0s!}a&T!}a&U!}aBSQ7T!}ads!t\$u!xM'!}a~!}a/O!}aOU!}a;LQ!x4$!wv%!}a&QQ7R!}a'm!}a,dQ4aQ4b!}aHbO2S7V!|{,V!}a-W!}aI!sd0!xZ%X!}a7vQ61f:Q7V!}a$v!}anvO2S7Y!}aJv!}axY!}aMv!}a@Z!}a8!w&&7X!}a3dO2S7[!}a'cO2S7\!}a9W!}a6v!}a1v!x,&]!}a0v!}a&!#jv$S7_!}aB]Q7^!}adv!t\$u!xM'!}a~!}a/Y!}aO_!}a;VQ!x4$!wv%!}a&[Q7\!}a'l!}a0eQ4f!}aHfO2S7`!|{,`!}a-a!}aI!sd0!xZ%b!}a7yQ61f;Q7`!}a$y!}anyO2S7c!}aJy!}axc!}aMy!}a@d!}a8!w&&7b!}a+!xk&!}K7a!}K6y!}K1y!wo&e!}K0y!}K&f!}K&g!}KBeQ7f!}Kdy!t\$u!x7'!}K~!}K/c!}KOg!}K;`Q!wv$!w`%!}K6k!}K,kQ4gQ4h!}KHhO2S7h!|e,h!}K-i!}KI!sd0!xZ%j!}K7{Q61f<Q7h!}K${!}Kn{O2S7k!}KJ{!}Kxk!}KM{!}K@l!}K8!w&&7j!#<-2kO2S7m!#<-&jO2S7n!}a9i!}a6{!}a1{!x,&o!}a0{!}a&!#ST$S7q!}aBoQ7p!}ad{!t\$u!xM'!}a~!}a/k!}aOq!}a;hQ!x4$!wv%!}a&mQ7n!}a'j!}a,oQ4lQ4m!}aHmO2S7r!|{,r!}a-s!}aI!sd0!xZ%t!}a7~Q61f=Q7r!}a$~!}an~O2S7u!}aJ~!}axu!}aM~!}a@v!}a8!w&&7t!}a3oO2S7w!}a'nO2S7x!}a9s!}a6~!}a1~!x,&y!}a0~!}a&!#|N$S7{!}aByQ7z!}ad~!t\$u!xM'!}a~!}a/u!}aO{!}a;rQ!x4$!wv%!}a&wQ7x!}a'i!#<D/pQ4q!}aHqO2S7!%0`+7|!}a-}!}aI!sd0!xZ%~!}a621Q61f>Q7|Q62Q21!}am21O2S80!}aI21!}aw80!}aL21!}a?81!}a8!w&&7~!#Fi+!#7N$!}K7}!}K521!}K021!wo%82!}K/2!$6b%83!}K%84!}KA82Q83!}Kc2!tk$!$9p%1!}K~!}K080!}KN84!}K;|Q!wv$!w`%!#<-5h!#Q6/rQ4s!}KHsO2S8!%1++85!}K,86!}KH!sd1!xZ%7!}K73Q61f?Q85!}K$3!}Kn3O2S88!}KJ3!}Kx8!}KM3!}K@9!}K7!w&'87!#Q6E86!}K63!}K13!wo&:!}K03!}K&;!}K&<!}KB:Q8;!}Kd3!t\$u!x7'!}K~!}K/8!}KO<!}K:85Q!wv$!w`%1!#Q64g!}K,vQ4tQ4u!}KHuO2S8!%1A+8=!}K->!}KI!sd0!xZ%?!}K78Q61f@Q8=!}K$8!}Kn8O2S8@!}KJ8!}Kx@!}KM8!}K@A!}K8!w&&8?!#FS2vO2S8B!#FS&sO2S8C!}a9>!}a68!}a1!$3F%8D!}a08!}a&E!}a&F!}aBDQ8E!}ad8!t\$u!xM'!}a~!}a/@!}aOF!}a;=Q!x4$!wv%!}a%8BQ8C!}a'f!}a,yQ4wQ4x!}aHxO2S8!w^,8G!}a-H!}aI!sd0!xZ%I!}a7:Q61fAQ8G!}a$:!}an:O2S8J!}aJ:!}axJ!}aM:!}a@K!}a8!w&&8I!}a3yO2S8L!}a'!x<$M!}a9H!}a6:!}a1:!x,&N!}a0:!}a&O!}a&P!}aBNQ8O!}ad:!t\$u!xM'!}a~!}a/J!}aOP!}a;GQ8!$Y'%8I!}a'LQ8M!}a'e!}a+50Q4zQ4{!}a0!|r6!}c&{O2S8Q!|},QQ2_!$lc'1S8RO2!}/7<!sr&!$z?,8RO2S8Sp!$z?18TfBQ8Q!}W$<!}Wn<O2S8U!}WJ<!}WxU!}WM<!}W@V!}W8!w\3!}U%50O2O1S8WO2S8!#{m,d!wa018Q8S!}T,5S8Y!}K-<!ws&Z!}K0<!%;4+S8[!}P&\!}PBZQ8[!}Pd<Q2<!}P'<O2Q8R!tY'Q!$dqM6o!zw'!sd+!#\\%!uM'O<S8]!~M~!y&%<!tB0S8^!~]L\!~];QQ!y:$18Q8!#|X%!~U%d!~U,4Q51Q52!#=82]!#=8552O2S8_!yu,_!#=8,`!#=8H!sd2Q1]O1S8aO2S8!#|X62?Q!#374!sT$c!#373dfCQ8_Q62Q2?!#37m?O2S8e!#37I?!#37we!#37L?!#37?f!#377!wZ&8b!#=h154O2S8gQ6aQ1]Q53O2S8h!#=h/]!#=h&`!#=h5!x%$18Q8c!#3W/i!#3W,?!x;&j!#3W/?!{l$>O1S8kO2S8l!#3Z%m!#3ZAjQ8l!#3Zc?Q2?!#3Z&?O2Q8aQ8k!#3UR]Q8k!sk&8k!#3F$n!#3F~!y9$<!t='S8o!#3AKm!#3A:_Q!yD$!y-%!#>x%gQ8h!#>x&c!#3I+7Q55Q56!#3IG6O2S8p!~c,p!#3I,q!#3IH!sd0!yV%r!#3A6CQ8dfDQ8p!~q$C!~qnCO2S8s!~qJC!~qxs!~qMC!~q@t!~q8!w&&8r!~q37O2S8u!~q%!%Q8'8v!~t9q!~t6CQ!~`0C!x0&w!~`0C!{-&x!~X&y!~XBwQ8x!~Xd!vI$!~X&C!~X+!}o~!}o$sQ!}dNy!}d;pQ!x7$!wy%!}d&uQ8v!}d'b!}d,;Q58Q59!#TAF59O2S8!&#z+8z!}d-{!}dI!sd0!#O:$|!}d7EQ61fEQ8z!}d$E!}dnEO2S8}!}dJE!}dx}!}dME!}d@~!}d8!w&&8|!}d3;O2S90!#TA%5:O2S91!#TA8{!}a6E!#TA0E!x,%9!#t+0E!#TA$9!#t+%9!#t+A92Q9!#t+dE!t\$u!xM'!#TA~!#TA,}!#TAM9!#t+:8zQ!x4$!wv%!}a%90Q91!}a'a!}a,>Q5<Q5=!}aH=O2S9!#sF+9!#t+,9!#t+H!sd1!xZ%!#t+7GQ61fFQ9!#t+$G!}an!yX$!#t+JG!}aw9!#t+MG!}a?9!#t+7!w&'97!}a3>O2S9:!}a'!x<$;!}a89!#tB6G!}a1!#d'%9<!}a0G!}a&=!}a&>!}aB<Q9=!}adG!t\$u!xM'!}a~!}a-9!#tBN9>!}a:95Q9!#tB%9!#tB&9:Q9;!}a'`!#i_-5?Q5@!}aH@O2S9!%|,+9?!}a-@!}aI!sd0!xZ%A!}a7JQ61fGQ9?!}a$J!}anJO2S9B!}aJJ!}axB!}aMJ!}a@C!}a8!w&&9A!}a+!#di%!}K7@!}K6J!}K1J!wo&!#t+0J!}K&!#t+%9!#t+A9DQ9!#t+dJ!t\$u!x7'!}K~!}K/B!}KO!#t+:9?Q!wv$!w`%1!#iI4_!}K0AQ5B!}KHBO2S9!w^,9!#t+,9!#t+H!sd1!xZ%!#t+7LQ61fHQ9!#t+$L!}KnLO2S9!#t+JL!}Kx!#t+ML!}K@!#t+7!w&'9I!}KG!#sn6L!}K1!$uS%9L!}K0L!}K&!$q5$S9N!}KBLQ9M!}KdL!t\$u!x7'!}K~!}K/!#snN9N!}K;GQ9!#sn%9!#sn7^!$;Y-5CQ5D!}KHDO2S9O!|e,O!}K-P!}KI!sd0!xZ%Q!}K7NQ61fIQ9O!}K$N!}KnNO2S9R!}KJN!}KxR!}KMN!}K@S!}K8!w&&9Q!$;YE9P!}K6N!}K1N!wo&T!}K0N!}K&U!}K&V!}KBTQ9U!}KdN!t\$u!x7'!}K~!}K/R!}KOV!}K;OQ!wv$!w`%1!$;Y4]!#Px+JQ5EQ5F!#fAGFO2S9W!|e,W!}K-X!}KI!sd08aO2S9Y!}K7RQ8dfJQ9W!}K$R!}KnRO2S9Z!}KJR!}KxZ!}KMR!}K@[!}K8!w&&9Y!#Px2JO2S9\!#r4&IO2S9]!#f>79X!}a6R!#f>0R!x,&^!}a0R!#f>$9_!}a&`!}aB^Q9_!}adRQ2R!}a'R!#f>~!#f>-9Z!#f>M9`!}a;WQ!x4$!wv%!}a%9\Q9]!}a'\!}a,NQ5KQ5L!}aHLO2S9a!|{,a!}a-b!}aI!sd0!xZ%c!}a7TQ8dfKQ9a!}a$T!}anTO2S9d!}aJT!}axd!}aMT!}a@e!}a8!w&&9c!}a3NO2S9f!}a'MO2S9g!}a9b!}a6T!}a1T!x,&h!}a0T!}a&!$q5$S9j!}aBhQ9i!}adTQ2T!}a'T!}a~!}a1d!}aOj!}a;aQ!x4$!wv%!}a&fQ9g!}a'[!}a,QQ5OQ5P!$;YH5PO2S9k!|},kQ!$;L:VQ8TfLQ9k!|z$V!|znVO2S9l!|zJV!|zxl!|zMV!|z@m!|z8!w#0!$:|+QO2!#5m$n!$:y5VQ!$:e/V!$:e$9!$y}/2V!$6z,9!$z&%9!$z&A9oQ9!$z&c2VQ2V!|\'V!$:e0!$9m~!ws%!$9]L9!$z/:9kQ!ws$18Q9n!|a%!|Y%X!|Y,UQ5RQ5!%lVG5SO2S9!$yA+9!$z#,9!$z#H!sd1!#KS$!$z#62XQ61fMQ9r!}@$X!}@nXO2S9!$z#I2X!}@x!$z#L2X!}@@!$z#7!w&'9!$z#25UO2S9!$z#&!&S/19!$z189!$z152X!#Pd0X!x7&!$z1/2X!#Pd%!$z1%9!$z1A9yQ9!$z1c2X!t\$u!xW'!#Pd~!#Pd,!$z1N9!$z1:9rQ9!$z1%9!$z1&9wQ9!$z1&!&Mc'IQ!&Wv&Q2ZO2S9|Q50O3!}x'O4!$PI-5VQ9|!#;nH9!x3$!%w/+9}!#;n;ZQ8TfNQ9}!}T$Z!}Tn!uG$~!}TJZ!}Tx~!}TMZ!}T?:0!}T8!w#1WO2S:1!#;a5Z!#;a0Z!#;a$:!$+R0Z!#;a,:!$+W%:!$+WA:2Q:!$+WdZQ2Z!|w'Z!#;a~!#;a4~!#;aM:!$+\:9}Q!wf$18Q:1!#;a,!'>T,3CQ2!&Z>,Q5tO3S:5eQ:5ei2D2H!&<D$Di2E3H!&HM%Ei2F2H!&H{$F!s8'G2H!sD%Gi2H2H!&BN$Hi2I2H5!s2$Ii2J2H!u0%Ji2K2H!u6%Ki2L2H8!s2$Li2M2H!u=%Mi2N3H1!uP%Ni2O3H1!t0%Oi2P3H1!tO%Pi2Q3H1!tu%Qi2R3H1!tK%Ri2S3H1!tL%Si2T3H1!tM%Ti2U3H1!tN%Ui2V3H1!tO%Vi2W3H1!tP%Wi2X3H2!tP%Xi2Y3H2!tP%Yi2Z3H2!tP%Zi2[3H2!tP%[i2\3H2!tP%\i2]3H2!tP%]i2^3H!x%&^i2_3H!x0&_i2`3H2!tP%`i2a3H!x9&ai2b3H3!zU%b!s+$a!&='$!&v{'1012!&w+%!sY%!s+$!sR&!s+$`!sX'1!sX9`!s^'0!s2$012_!t2+1!sX8_!s^'0!s2$01!&>i&!sX<^!s^'0!s2$012]!sXB]!s^'0!s2$01!&zt&n21!sX9\!s^'0!s2$012[!sXB[!s^'0!s2$012Z!sXBZ!s^'0!s2$012Y!sXBY!s^'0!s2$012X!sXBX!s^'0!s2$012W!vJBW!s^'0!s2$012V!sXBV!s^'0!s2$012U!sXBU!s^'0!s2$012T!u>BT!s^'0!s2$012S!sXBS!s^'0!s2$012R!sXBR!s^'0!s2$012Q!sXBQ!s^'0!s2$012P!sXBP!s^'0!s2$012O!sXBO!s^'0!s2$012N!sXBN!s^'0!s2$012M!sXBM!s^'0!s2$012L!sXBL!s^'0!s2$012K!sXBK!s^'0!s2$012J!sXBJ!s^'0!s2$012I!sXBI!s^'0!s2$012H!sXBH!s^'0!s2$012G!sXBG!s^'012D!sX20!sX>!sR%F!sXCi2c2Hb!sX$c!sd%i2d2H!sp%di2e1!u%%e!so$c!s+$3i2f1!#6r$fi2g4segs!s4$go").
Qed.

  Ltac hitD :=
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc;
    pose proof len_av;
    peel; first [ apply rdn_wbytes_hit8; unorm; lia
                | match goal with |- rdn _ (wbytes _ ?a ?bs) ?a _ = _ =>
                    rewrite <- (length_N_to_le_bytes 4) at 1; apply rdn_wbytes_hit; rewrite length_N_to_le_bytes; unorm; lia end ].

  (* [comment removed for export] *)
  Lemma D_main_tid : forall segs,
    rdn segs D (Z_to_bv 64 0x74258) 4 = Some (word_to_le_bytes 4 tid).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    pose proof (rdn_wbytes_hit segs (word_to_le_bytes 4 tid)) as Hh.
    rewrite length_N_to_le_bytes in Hh. apply Hh. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_guard : forall segs,
    rdn segs D (Z_to_bv 64 0x94568) 8 = Some (canary_bytes rdraw).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_guard; [reflexivity | reflexivity | lia | lia].
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_guard_w : forall segs,
    rdn segs D (Z_to_bv 64 0x94568) 8 = Some (word_to_le_bytes 8 (canary_w rdraw)).
  Proof. intros segs. rewrite w8_canary. apply D_main_guard. Qed.

  (* [comment removed for export] *)
  Lemma D_main_pagesize : forall segs,
    rdn segs D (Z_to_bv 64 0x945b8) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 4096)).
  Proof.
    intros segs. pose proof (u64_range tid). pose proof len_av. subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma D_main_self : forall segs,
    rdn segs D (Z_to_bv 64 0x74238) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 0x74238)).
  Proof.
    intros segs. pose proof (u64_range tid). subst D.
    unfold D_main, D_fd, D_ssp, D_tls, D_tlsB, D_tlsA, D_libc. peel.
    apply rdn_wbytes_hit8. unorm; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma D_main_canary : forall segs,
    rdn segs D (Z_to_bv 64 0x742f0) 8 = Some (word_to_le_bytes 8 (canary_w rdraw)).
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
    rdn segs mem (Z_to_bv 64 0x74258) 4 = Some (word_to_le_bytes 4 tid).
  Proof.
    intros segs. rewrite (main_entry_rdn_data sp0 inp mbase rdraw tid regs mem ME)
      by (rewrite stack_max_size_val; unorm; lia). apply D_main_tid.
  Qed.

  (* [comment removed for export] *)
End Facts.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
