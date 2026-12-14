(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.Spec Require Import AsanHandoffBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsBoth. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.AS Require Import MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.BothW Require Import PrimaryShadow0.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABase ABytes ALayout ARep AHeapP AQConst ARepQ ARepInit_kit. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.BothW Require Import ARepInit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ARepInit_C () := KReplay.lz_vm "##g+C:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW<ARepInit_kit;pfact_find'!tI~W2AS=MainFactsBoth?both_pure_factsK!tK~2AS:MainExport5!ui$01K47Corelib4Init9Datatypes3nat02!sEA!sd-7Numbers7BinNums1Z!sDB2!sD=8positive03!tN25Logic2eq01I!th;4bool00K!sFA!sf3!t$,0C46Stdlib5Lists4List7existsbI!wg~!wg80!{q~!{q7:!{q%eqb!{p~!{p$!ub-8!tC%ok!y&G1!sKG2!|X~!|X9!t@~!t@34zexp03!t?~!t?84!t?~!t?81!t?~!t?82!#4`?3C5!~w&6ZArith6BinInt1Z;lt_ge_cases!sK<3add!sC=mul!#4@8or00!s]<2lt!sB>e!sx83and00C!sA79False_ind!sE88eq_ind_rI!vE?!t|=6modulo!u{=pow!sC<7mod_addC9!y&x6Common7RunDraw:atop_range!t?z3Lib8RunConst4ATOP!#9n'9micromega;ZifyClasses7rew_iff!xC3Peano2le!xB4!#;9+6length!#;y<list!x#?to_nat!#:%~!#:%$5ABase5AUMAX!t\=of!t\$!|Z=ax!vjB5mkrel!v-<3na!v,64Znat5Nat2Z6inj_le!t4Eapp!sK68ZifyInst@!uA%_!v~%_eq!tB>9is_nonneg!up<8max_spec!tB69SatDivModCZ_mod!sr&!syC>pow_po!tI'!#3X74True!yU>:pow!sf9!w9,:comparison!sp>7!sL%eK!{0A1I!uv5:ZM!wj,!s|$!{$$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula07!sh6=Ring!t]+7!sQ'0C!su;5eKind!}v=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr07!sIE!#JC>N02!t]D3Op2!#L4=!v8%1!vw<8B!uE&C!yH@CZ!sT$Checker_sound!sXA=!sX0C!y\<4f!xG5!|d%5False!#=@96!#<y$!|7<9mod_small!|9B!w$7!|9;!wTE5Psatz06!sOK5!sOK7!sOK!uFO1!~Y@3!sD@2!|[F8!{eE3!sIE5!sIE!|5J5!xz<6option!uLH5!t;I3!sqF3!wsN3C4ELinuxProcessSemantics?!s<25State?page_round_up_Z!#>l<sub!#9f<div_mo!#G583no!#?k=div!sC<=mod_pos_bou!}{>!sM$neg!sM25!v;$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!|\K4!z:>3Pol!#8SF4!#De~!#De-6al_sp0K!t=~!t=/7alayout01!#ZA~!#ZA52LV!t@~!t@76LV_sp0!x7~!x74top".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Section C.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.   (* [comment removed for export] *)
  Let L := mkALayout (LV V) w U.

  (* [comment removed for export] *)
  Lemma top_eq : al_top L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ARepInit_C ()) [] "#$Jhp%1p%2p%3p'2g0000S10p,1Vg001kS11g003hS12g005ZS13Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%>g0069S14O1O1S15O1S16O1S17O1S18O1S19O1!s$%S1:!s1'!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$:S1;g006XS1<g0076S1=g007TS1>O1O3S1?p,2HPg0089S1@g008SS1Ag0093S1BO2S1Cg009SS1DQ!s>%mS1Eg00:IS1Fg00<;S1GQ1?O1Q11O3Q1BO3dO5g00>5S1Hp,1VQ1?O2Q!#<f$Q11Q12Q19Q1<Q!t[$?hS1IQ!s%6>!u7%JO1S1K!uG,LO1S1MO3S1N!u2$Q1CQ!tk$Q1EQ1FQ1GQ1N!t\2Q!tW'N!tW4:!tW%Q1J!v/%O!s{<O!s{;O!s{44!uQ%@MS1PQ!s%QI!s%:L!ux,Q!s/'RO1S1SO1!s$C!uV$I!s%R!s~4S1T!t'63S1U!vQ<U!vQ;U!vQ/g00A2g00BdS1VQ1Vg00DUS1Wg00FFS1X!u5$!vB/!y0&YO1S1ZO1S1[O1S1\O1g00H7S1]Q19O1O2Q1WQ1Xg00IhS1^!w:=[!sv%_!s,%`!ug,aO1S1bO1Q1]Q1;O1O2O2Q!t_&!vM2P!s+'K!vC5S1c!t]%!z$%QO1S1dO3S1e!vX<e!vX;eO2g00JFg00JkS1fQ1fg00KHS1gQ1\!sJ%9O1S1hO2S1iQ1gQ1b!s=%;O1S1j!u:%cO2S1kQ1<!su$KeS1lg00L?S1mQ!s>&S1ng00L[S1o!u0$kO2S1pO2Q1lQ1nQ1pg00M7S1qQ1pQ1o!s]$dO2O2S1rf0Q!sd$MRQ1rg00N1S1sg00NOS1tg00NmS1uQ1kg00OM!xN'!xE&v!s6$_O1S1wO2S1xO2S1yQ1tQ1q!t6$<f0O2S1zQ1of0!tB&i201zpB0120S1{f3Q1uQ1f!tb$g!sv$>O1Q!sq%|O2S1}!s3&~g00Oj!sN$!sK+g00PKS20p,2rcO1!tE'=!yW=!s%P!}#;PQ1R!yR5!s$Sg00R<S21!u3&O2Q1oQ!s5+!u<mT!tYE!s$22O2S22g00Seg00TLS23g00Tfg00UFS24Q1tO1p,1UO2S25g00UfS26g00VFS27!uA&g00X4S28Q25O1S29g00XTS2:Q1<Q27O2S2;O2S2<g00Y1g00YVS2=Q1tQ23Q28!sg%Z5Q25Q29Q1@!s@$9O2Q26Q27O1!s6$:!yy&i211x!yj$1S2>!sF$g00ZW!sK$!s{$1tQ26Q1tf0!sM%Q28Q2>g00[<Q27Q27!t1'7O2O<O<p,2HUO4S2?Q!tq$[i!u>&@!{?%!tZ$S2Ag00\N!uI,B!}%$qQ1m!s:'Q1D!s~$;Q27O3O2!zb&27!}p$!sD,1<O3!w?%C!s5$tg00]0S2D!{X$xO2!}r'<!{v%2E!s4'yO2S2FpB1000S2G!s/%g00]aQ1vQ!}P$2H!t`&1vO2S2I!sa'wO2!s?'!sz$J!sl'K!s/'L!sQ'!s_$Mg00^IS2Ng00^e!t,%f1O3pB0000i222Ha!v~$2S2OQ2MQ2NQ2E!sr%pB1!s>$Pf1Q1@g00_IS2Qg00_oS2R!t2'O2Q2IeO1S2SQ2Kg00`PS2Tg00a0S2UO1Q24Q2U!xM$a\S2V!zI$g00b:S2W!s3+XS2Xg00c<S2Y!s;'cgS2Zg00dFS2[Q2[g00dfS2\g00eFS2]Q!sQ&Q2ZQ!sG$Q!sB%jS2^!wU%fU!s-%g8S2_!yk$vO2g00g[Q1_O1O3S2`g00h9S2aQ!sH&<O2S2bO4g00h`S2cO7O6g00i@!t=,\O2S2dg00ibf0f2!#9Z'g00jTf0f2O2!#9R$g00k!zc$1<f1O3O4S2ei234__ffpB2123i248__varmap!s8$4i255__wit!s5$5!z-&1x!z-$S2fg00k_S2g!wj%f0i267__arith!sX$6i278__sat347!s8$7i28!s8'6!s8$8!s>'9!s>'!s8%9i2:4z345!s4$:i2;4H!s4';i2<4cstr!s4$<i2=3HU0!s3$=i2>1H!s1$>O4O6!#9C'Q1~O2S2h!s4$~!#9E%g00l<S2i!uM$~Q1{f0Q1}g00lXS2jQ1}Q1xQ!#8p+22Q!~1$Q2@Q2AQ2BQ!|~'Q2D!sT%!#7/$1<Q1}O2S2kQ2EQ2h!{'+000Q2HQ2LQ2OQ2PQ!zg$p-0p-0!#3o$g00m;S2lQ2Ug00m[S2mg00nGS2n!sD%o0S2o!s1&YS2p!s]$!xt$qg010BS2r!s9$5O2S2sO3Q!s_$Q!sZ$Q!sU&=Q1aO1S2tO2S2uQ!sX&3Q14O1O2S2vO3!s;'4O2S2wO3O3g010kS2xO2Q2T!|U$O3!|_,11WS2y!tf$125S2zQ1tf2O2f1Q!|v&O4S2{Q!|v+12SS2|!|F7Q!|]9Q!|X&137S2}!uD$}!s7&ZS2~!s7$_!v++30g014=S31!s9$>O2S32O3Q!sO0bO2S33Q!sJ&!#@%%2S34O3O3!sK'cO2S35O3S36g014`S37Q2bO4Q2cO7g015GS38Q2[O1Q!uF9g015iS39!ubTQ2bg016MS3:Q32!t@,74S3;!s]7f4O6S3<O7Q!t`AQ!t[:!s|:5O6S3=!tyA34Q3:!vQ'=!vh+>!u+&!ta-!v#Y!t+$!xd$36!x3&3>Q2`O3S3?O3S3@!t8&!tuB@Q37Q2`!te+O8O8O8Q2dQ2e!#5]$!#5Q$!#5H$i2?4__x1pB012?i2@4__x2!s4$@i2A4__p!sB%Ai2B4__p!sB%B!~0/Q1mQ1f!s%$gQ1\f0O2!#H|$f1!#Hr+3A!#=h%!#Fy&!v\$Bf!#>2$f5Q1of3!vw/C!sS-!t,'!t0'3!t0+4!t0-DQ1|O2S3E!#=M$3EQ1xO2O2!#4J-!#<[,?!s+$@!s+$A!s+$Bf0!t>'jO2S3F!s4$hQ1MO2S3GQ1jQ1hf;fAfBO!#8<$!#80$7!#86-!#8&$!#7z$!#7r$!#7j$!#7c$!#7^%3!#7^$2k!t0$}!#7S%!#7/I!#6\8!wX02lQ2UQ2m!#5r&s!#5{0qQ2vO3S3H!s7'uQ2wO3S3I!~v%!#5Y7Q2y!sR$!#5C$f2Q2{O4!#5E&!}>S<!{uB}!s+4!{x%0!#4z&I!y?+J!#5K'!#5@+I!#5C'1S3KO2S3L!uP$35O3Q3?O3!~&-dO2S3M!}}5!uHQ!~<F3J!}x'3=!#4pr6O6!~vBL!tQ$!#4]6!sx97O6!#3A@!#39$!#31$!#3%$!~y%i2C4__p3!s4$Ci2D4__p4!s4$D!zi61qf!#?8$fQ3A!}x$!{t'1qQ3Bf4!#3#$6Q3CO2f8!~'M!s+$C!s+$Df0Q2gQ3FQ3G!}'$!~#$9!~#$9!~#@!}y<i2E1R!s1$E!s+%O2i2F3NEG!u`$Ff0O1Q1pQ!#BY%yQ!#T{$kQ2!#TS$!#BTMkQ1xf5O3Q2G!#B9@!~U%g017XS3NQ2w!~`-w!s/'!#A+$6O2S3O!#Ak3`O1O2Q2sO3!~g+!~i9{!~WC!{vG6!zK&S3P!{t[!#3NA32!~G-MO2!~D~!~D+4!~D8!u7;P!u7B6!#=eO!}J;!}$1oQ1<Q3A!|g%3Q1of1!v<%!#=5,3O2f5!#<q-3D!#<E%D!#<EZj!#=u+!#<U&hO2!}C&:f@fA!#<Dfrf!#M>$Ei2G2NN!uv$Gf0O1n21110000102!s/$!s'$i2H1o!sW$HQ1rQ1s!v@$!#?R'!#\T-a!#[H&S3Q!#bg$4!uB%gQ2t!s7%:O1S3RO2O2S3SQ1iO2S3T!sx$D!#I@$8DS3Ug019BS3Vf0!#]]53!#eN/S3WO2O1Q1fQ3S!t8%Q!#d%$S3XO!#6b$0g019_S3YQ3V!sO$VQ3TQ3WO2S3ZQ2tO2!#B6-[!s8$g01:@S3\!#YX&t!#RP$3]O1!s9&3[!uz&2tg01:YS3^Q!sc&S3_O2Q1u!s6,`O2O3!#YQ&1;6S3a!sC'!#[3&!sN$b!yf-`!yf&`!sB$!yf'g01;]S3c!se/!tl%!zJ%!s4$!sb%oQ3`!s?$!sb-<DS3d!sb+3]!uC'_!uV$!sM,jS3e!sM6`Q3[!sM'!s[$!s:$1tQ3Y!#\W'3\Q2f!vE+1k!yA'xQ3^!sK'S3fO2Q1y!v5,Q3a!sh+2JQ1qQ2F!v9$y!|]0Q3c!#]h+m!#W0%!up'1x!sy$!v_$y!up0Q3d!t+,f!uD'f!uk-Q3e!sH51yQ1k!sH,f!s:'tf5Q1@Q2QQ!#\i%!#8V%Je!#gl%zQ1mf0!s>&f=!sS0!x<%Q3be!#hA+<f8!uG$f8!sE'!#FiS!#4j%!s%-!#Fc$3N!#:x08O2S3gg01=P!}%%>9!s>$^!#4%&3O!#D9$NQ2v!#;g+3H!s/'I!sH'!#;D$O2!t7-s!t=-!#Gq'w!#W&'3g!tT'7O2!t4+s!#<u,v!sU&!t%&!#<K-!#H84!s+/zQ1tf6O2f4!#Vm+f2!s2-1!sP05O2f3!sD,!#Hw[!#;7F!#HA$ZO2S3h!#QZHhQ37!#=+%!~v%i!#=/K!s=;X!u5U3iQ2a!#X8+O6!tJ,!#Z>@>ZS3j!u3$!#T^$!s2-!#Ks-!uW%3QO2Q34!#Kk+iQ3JO3O3S3k!#LD,LO3S3l!#Z3'3WO2O3Q3iO3Q3>O3!tx$!#Lw-iQ3!sG$hO3!u6'8!#@c|!uS/3l!#N,3YO2S3m!#Mx'S3n!xvIn!yV$!#N:6!ta@!tL%2!v<%!v7+!vm,iQ!t[%!v7+!#AiJi2I4__x!#<E$Ii2J4__x!#L%$Ji2K4__x!sV%Ki2L4__x6!s4$LQ!#4K4!#5O'5!#5O$5!#5n']Q!#gv&!#7N&!#=L&!#?]'3Q!#X1&2t!#X1&gQ1\f6O2S3oO2!y6$!#=q1!#=E'f2O2f7!#9q,!#Y=13o!#Y3%5O!#Y3+p!#<@%p!#N<'!#8p$gf3!t6&!tk-4!tk+!si&!s2$6O2!tC,!#DF?I!s+$J!s+$K!s+$Lf0fAQ1hQ1jQ3R!#B<'fBf8fGfH!#Nd/!#N^Ai2M2H!sV%Mi2N2H!#D>$Ni2O2H!#j}$Oi2P2r!s>%Pi2Q2q!s2%Qi2R2H!t-%Ri2S2H!t4%Si2T2H!tL%T!sh'U2H!yY%Ui2V1!#kp$Vi2W1q!s1$Wi2X2H!z%%Xi2Y2H2!s2$Yi2Z2H1!s2$Z!th%!s+$>!x|'UQ3ZO1Q3XO3eg01?=g01@lg01B^p,1VO1p,1wp,1UO3O1g01DPp,1V!s;-6!#ED'FFp,1L!ss'i2[2R'!t;$[!s+$Ei2\2P!uq%\i2]3P1!s3%]i2^2P!uf%^i2_4P34!ub%_o").
Qed.

  Lemma t_eq : al_t L = 4096 * V 227%nat. Proof. reflexivity. Qed.
  Lemma ctx_eq : al_ctx L = 4096 * V 228%nat. Proof. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma t_zero : forall i, 80 <= i < 3168 -> m (wa (al_t L + i)) = Some (Z_to_bv 8 0).
  Proof.
    intros i Hi. mf V m HM (MZero (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 80)) 3088) ZR.
    rewrite t_eq. replace (4096 * V 227%nat + i) with (4096 * V 227%nat + 80 + (i - 80)) by lia. apply ZR. lia.
  Qed.
  Lemma t_wr : wr_at bsegs m (al_t L) 4096.
  Proof. mwr V m HM (ZMul (ZLit 4096) (ZV 227)) 4096 W. rewrite t_eq. exact W. Qed.
  Lemma t_pos : 4096 <= al_t L /\ al_t L + 4096 <= ATOP.     (* [comment removed for export] *)
  Proof. pose proof (ao_t _ (alayout_ok_init V w U HP HU HAT)) as (_ & A & B & _). exact (conj A B). Qed.

  Theorem athread_init : athread L (ST0 V) X0 m.
  Proof.
    pose proof t_pos as [T1 T2]. atop_facts.
    unfold athread. split.
    { mf V m HM (MCell (ZMul (ZLit 4096) (ZV 227)) 8 (ZMul (ZLit 4096) (ZV 228))) F0.
      mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 8)) 8 (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344))))) F8.
      mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 16)) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344)))) (ZLit (-8388608)))) F16.
      unfold al_bot. rewrite top_eq, t_eq.
      replace (32768 * V 0%nat + (4096 * V 10%nat + 4096 * V 344%nat)) with (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat) in F8 by lia.
      replace (32768 * V 0%nat + (4096 * V 10%nat + 4096 * V 344%nat) + -8388608) with (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat - 8388608) in F16 by lia.
      apply rw_cells_cons; [exact F0|]. apply rw_cells_cons; [exact F8|].
      replace (4096 * V 227%nat + Z.of_nat (csize (C8 (Z_to_bv 64 (al_ctx L)))) + Z.of_nat (csize (C8 (Z_to_bv 64 (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat)))))
        with (4096 * V 227%nat + 16) by (cbn; lia).
      exact F16. }
    split.
    { mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 40)) 1 (ZLit 0)) F40. rewrite t_eq. exact F40. }
    split.
    { intros c Hc. unfold acache_cells, acache_addr. rewrite get_cls_ST0, max_count_ST0. cbn [c_count aclass0 a_cinit ST0 ainit x_cls X0 xc_cache app length map].
      exists (repeat (Z_to_bv 64 0) 16). unfold K_NUM_CLASSES in Hc.
      split; [| split; [| rewrite repeat_length; reflexivity]].
      - apply zcells; [reflexivity| |].
        + cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 208 + c * 80 + i) with (al_t L + (208 + c * 80 + i)) by lia. apply t_zero. lia.
        + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia].
      - apply u32arr_zero.
        + intros i Hi. cbn in Hi. replace (al_t L + 208 + c * 80 + 16 + i) with (al_t L + (224 + c * 80 + i)) by lia. apply t_zero. lia.
        + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    split.
    { exists (repeat (Z_to_bv 8 0) 32). apply zcells; [reflexivity| |].
      + cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 2768 + i) with (al_t L + (2768 + i)) by lia. apply t_zero. lia.
      + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    split.
    { exists (repeat (Z_to_bv 64 0) 46). split; [| rewrite repeat_length; reflexivity]. apply u64arr_zero.
      + intros i Hi. cbn in Hi. replace (al_t L + 2800 + i) with (al_t L + (2800 + i)) by lia. apply t_zero. lia.
      + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 3168)) 1 (ZLit 0)) F3168. rewrite t_eq. exact F3168.
  Qed.

  (* [comment removed for export] *)
  Theorem aqcache_loc_init : aqcache L m (aq_tcache L) [] [] 0.
  Proof.
    pose proof t_pos as [T1 T2]. atop_facts.
    unfold aqcache, aq_tcache. split; [| exact I].
    apply zcells; [reflexivity| |].
    - cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 80 + i) with (al_t L + (80 + i)) by lia. apply t_zero. lia.
    - eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia].
  Qed.
End C.
End CANSEC1.
