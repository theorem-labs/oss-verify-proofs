(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_strlen.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 113 of its 272 lines of code are new or changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzH/MuslStr.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MuslStr () := KReplay.lz_vm "#$J-I47Corelib4Init9Datatypes3nat00C46Stdlib5Arith6Wf_nat9lt_wf_ind!se,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u^25Logic2eq00C5!uY&6Z!uZ%BinInt1Z6to_nat!sF<3sub!sc=o!vH$C!v};6length!te83and!tf>2le!vT>Z01!tc=modulo!uH=addC!wz@;bv_unsigned!tS@2C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evt!sym5Image5psegsC:!s|g7PlainE03GzH7MuslStr;strlen_pos!u2n6MState2MS!v-nFrame3mkR!xmA7Z_to_bv!}%G1K!{b<option!y:k6Common8PropExec7seg_rom!}225Peano2ltC;!x_{!st&7A_bound!|v=powC!~X78eq_ind_r!sD23Nat3addK!#7T?2I!uh9e!#6e-!s_7!#38<7div_mod!t|83no!#5t=mul!sC=div!sC<=mod_pos!vcB2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!uI4oppK!#9[:1!#<U;:comparison!#8A=7!sL%e!#<}'9micr!tv$;ZifyClasses;rew_iff_re!v}=3max!snB5mkre!x+44Znat5Nat2Z6inj_l!t]C6mkapp2!vw,!sm$8!zT$Na!{;+!t6>7inj_add!t~Eapp!sK68ZifyInst@!#<}$_!#=i$_eq!tC>8inj_succ!tDB7!w4&!|&87iff_sym!uSCiff!sI>9is_nonneg!x=<8max_spec!#@p8or!ym>>pow!|x$!t2%!sh84True!sj>:pow!sf&!#3k;4list02I!vn5:ZM!vy,!t#$Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!sOK4!sO67EnvRing3Pol!#;K-!#A[53!u\N!tbL5!sOK7!tLN1!xJB!#57<!sF%!x>76VarMap1t!u~8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eK!#L}/!u|3uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L1!{p>5PExpr!{$F3Op2!z%?!vc$!t8F1!t8I!uyG7!t<E6!sIE3!sIE5!yq<8B!t[&!sH6!}f-CZ!sT$Checker_sou!zN?bool!#DE=!sF%1!t@A=!t@0!sR6!}>&4f!|%5!#9S$5False00!#S,;3app!#H~~!st$;full_!#T?$!#Mjl3Mem=bytes_at_rea!#@T69SatDivModCZ_mod!#<8%!#=#8!#MX40C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov!t`$_!tn$!ujq2wa!#O`C1!x_,5Lists7ListDef6firstn!sE;5skipn!#M36mi!s=8!#ZA>!sZ$!#Er>!sF/!#CE9!siC!tN6!si-;!#E@$b_max!#Cg=in_spec!#3JD4!#`=+!vU$4List<!{?%_!vY&!sG5=!sG&!wA&!#VSlBytes<le_val_range!xF;3map!tGt!}2%ok_!t'v6!uL%!#Iq76!#Ts$!w17:!w1&!t`l!#XJ26v_addi!#Zd@9bv_!#`Q&!#ewB1!sqAD!#[W%_obligation_!sYB:bv_extract!#f{?1!#52J6BvBase@le!#4}$_to_wordC3!tU%7tactics<f_equal_hel!y#n4StepD!#dC&_!v/'!#dyC6!sK'!u\95Riscv7Prelude4sext!yIy9b_add!t-m3Lib8StepFast<sf_load_goal!t-v;sf_evt_stepK!vh@5Instr5instr06!sRHmsize04K!whItree02!sSO1!#=TY:fetch!{J$!#CGA2!t0Z8is_ecall!#Do<prod00I!w:M!#EC=!sr$1!{pBDecodeC:d!s-$_any!yfv?sf_install!zv$K!v^Y>machine_result01!vFA3Sem4core00K!sOJ1!#3>H9bvmap_setI!#DXY!u@'state00!w:v7sf_reflC!uqD5alu64!}rHaluop01!#61x8alu_addi!#3yM8!vXv8sf_congT!u]y5v_sub!w5N!#r/zalu!tXL!w4%:!tXy4v_or!#Jo<lor!xTm!#x6%A!#?@'lit_wrap!wWN9!#E<yalu_!ubk!z46a!#rU=4land!w+m7ZBridgeBinr64_!w3/!t3u6zr_!y:p!t#':zr_mod_any!#^9H5!#P[D7!tuu7zr!#@D%!{$L:!#3Y}and!#3YM5!sRG;branch_cond!#=:J6bv_eqb!#8n}1!t&v<sf_!uc&pc!#5i<!uOp!y^';zr_lan!}\%!tI;6eqb_eq!#T562I!#X5s?haszero64_clang!$%g8!#x|/7!#y>%9MorphismsBsubrel!#SM$proper!sU?:respectful!sM5>!sM+_Prop@not_iff_m!s=&!sX-Program6Basics4impl!tE?F!tt/!tQ?!sY,@!sY1f!sS@Diff_impl_!s\-!wvs@In0_map!#8@'!y^<;lt_ge_cases!xD89False!#[9:<nth_error_I!#ab@ltb!sg79!sg+!#\\;!$#N-!t$66ltb_!$/T4!$'V3!$50~!$50$<full_nth_le!#bj7?!vL,!#c6;@!sJ,!#c9$!#Pg;!$0'-2!$0k7!$$l$!#5vm9LiaTuning9zify_done!yq<7eqb_neq!#oH~!#oH$!$?0%tail!|Xs<load8_!#d?$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition strlen_entry := 0x2c018%Z.

Definition strlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (str slack : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length str))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack).

Section Proofs.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (str slack : list byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis STR : bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack).
  Hypothesis NONUL : ~ In (Z_to_bv 8 0) str.
  Hypothesis PAD : ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation A := (bv_unsigned a0).
  Notation len := (Z.of_nat (length str)).
  Notation full := (str ++ Z_to_bv 8 0 :: slack).
  Notation POST := (strlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 str slack m).

  Notation ST pc x11 x12 x13 x14 x15 x16 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 x12 x13 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).
  Notation CMAGIC := 72340172838076672%Z.
  Notation HIGHS := 9259542123273814144%Z.

  Lemma full_length : length full = (length str + S (length slack))%nat.
  Proof. rewrite length_app. cbn. lia. Qed.

  Lemma A_bound : (0 <= A /\ A + len + 1 + Z.of_nat (length slack) <= 2^64)%Z.
  Proof. pose proof (bytes_at_bound _ _ _ _ STR) as B. rewrite full_length in B. lia. Qed.

  Lemma full_nth_lt : forall i, (0 <= i < len)%Z ->
    exists b, nth_error full (Z.to_nat i) = Some b /\ bv_unsigned b <> 0%Z.
  Proof.
    intros i Hi. destruct (nth_error str (Z.to_nat i)) as [b|] eqn:E.
    - exists b. split. { rewrite nth_error_app1 by lia. exact E. }
      intros Hb. apply NONUL. replace (Z_to_bv 8 0) with b. { eapply nth_error_In; eauto. }
      apply bv_eq. rewrite Hb. reflexivity.
    - apply nth_error_None in E. lia.
  Qed.

  Lemma full_nth_len : nth_error full (Z.to_nat len) = Some (Z_to_bv 8 0).
  Proof. rewrite nth_error_app2, Nat2Z.id, Nat.sub_diag by lia. reflexivity. Qed.

  Lemma strlen_tail : forall (k : nat) (i : Z) (a3 a4 a5 a6 : word),
    (Z.to_nat (len - i) = k) -> (0 <= i <= len)%Z ->
    evt psegs POST (ST 0x2c088 (Z_to_bv 64 (A + i - 1)) (Z_to_bv 64 (A + i)) a3 a4 a5 a6).
  Proof.
    induction k as [|k IH]; intros i a3 a4 a5 a6 Hk Hi; pose proof A_bound as AB.
    - assert (Ei : i = len) by lia. subst i.
      pose proof (u8ro_read psegs m A full len _ _ STR full_nth_len ltac:(lia) eq_refl) as RD.
      do 4 zstep. if_false. zstep. zstep.
      replace (A + len - 1 + 1 - A)%Z with len by lia. finish.
    - destruct (full_nth_lt i ltac:(lia)) as (b & Hn & Hb).
      pose proof (u8ro_read psegs m A full i b _ STR Hn ltac:(lia) eq_refl) as RD.
      do 4 zstep. if_cases K; zify_cond K. 2:{ exfalso. exact (Hb K). }
      replace (A + i - 1 + 1)%Z with (A + (i + 1) - 1)%Z by lia.
      replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
      apply (IH (i + 1)%Z); lia.
  Qed.

  Lemma strlen_words : forall (k : nat) (j : Z) (a5 a6 : word),
    (Z.to_nat (len - j) = k) -> (0 <= j <= len)%Z -> ((A + j) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x2c06c (Z_to_bv 64 (A + j - 9)) (Z_to_bv 64 (A + j - 8)) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS) a5 a6).
  Proof.
    ltac2:(KReplay.run1z (kr_t_MuslStr ()) [] "#,__p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000Of0Q!s0%oS11g001MS12g0020S13g002NS14Q!s%1g0033S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q1<g003XS1=!t8%42S1>g004RS1?g004oS1@g005OS1AQ12Q13Q!sv%BO1S1Cp,3strO2S1DO1S1Ef2O2O1S1Ff3O3g005oS1Gg006JS1Hg006fS1If3O2Q1Hf3Q1EO2O2S1JQ1=Q!uY$7DS1Kg007dS1Lg008AS1MQ1;p,2a0O2S1Nf4O2g008kS1O!tZ&PO2Q1IO3S1Qg009IS1Rg00:\S1Sg00<2p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1Fp,2fc!tf$!u|%p,5slackp,1mOFS1Tg00=XS1Ug00>lS1V!tU:t0p,2t1p,2t2!td0a0g00@@S1WQ1;Q1?Q1LQ1Nf5O2S1XQ1Og00@fS1YQ!xU%ZO1S1[O2O2Q!sX,XQ1P!s9/OQ!yH4!s%'Y!s>~!s>E!zT$\O1!s$~!{x$]!s,%^O2S1_!v4CYQ!sV%!sk3`O2S1af4f3p,2a7!yXY2t3p,2t4p,2t5p,2t6OOp,1F!tc4Y!vB'Y!vc@!sA%!~W&bO1S1c!u+1d!s/'e!s>1fO2S1g!{5$g00AKS1hQ1<O1S1ip,1mg00AmS1jQ1SO1O7O3pB1000!s+%S1k!s/%i202a6pB1120i212a5!s2$1i221j!s1$2S1li231kpB0123Q1!#54%CKS1mf0f1O2Q11Q1<!s%$=!sF$Ff4O3S1nQ!t5'!t/%!t%%!s|%!tM'41m!s7$4!sk-nQ1JQ!~s$CcQ1GQ1HQ1IQ1NO2!s1$L!s%'NQ1EO2!w9$5O1O2S1oQ1@Q1AQ1C!~5'O2S1pO1S1qO2g00ELS1r!wk'!w;&s!s6$!{0$tO2S1uO2S1v!sU%iS1w!uf%FGS1xQ1Dg00F^S1yQ!s}%zO2S1{!sI%G=S1|Q1xQ1>f7O1Q1y!s%8g00GWS1}!tL%~O1S20O1S21O1S22O1S23O1S24O1S25O2S26f0O2i251n!wJ$5g00H6S27!#3`%6O2Q1P!t~$HWS28!#7<$Q1P!#6\$29O1S2:!s<'!sY$7O2S2;Q1Lg00I0S2<Q1Pg00IMS2=Q2;!#4+'K!s3,!yW'g00IjS2>!s@'g00JQS2?!wi$PO2S2@!wz-K!t?&8O2S2A!sG&BO2Q2?Q2B!t%&!t#+JmS2CQ!sN&Q2?!u:&2S2DQ1G!s7'!sz'9O2S2E!sz&F!y3%2F!sW$!sz-KTS2GQ!sN&Q29!u~&2=!sl&:O2S2HQ!#:+'!s_+L:S2IQ!sA'!s_+!tM+;O2S2J!sD&J!s_'Q2=Q!s<'!sT/<!wk&!tJ$7g00L`S2KQ1oO1S2L!u;&MQ!wn+2!{I$!w_$!sy$!sI'N!w]&!s6'O!w`,S2PQ2>!sA'Q!wN/2OO2S2Q!w<$O!w<&S2R!u%'C!s[,!w/-2O!vr&O!vr0Q2G!sU,!vm+N!v[-Q2I!sH6OQ2L!sH,N!s:&11f5g00M=S2Sg00MWS2Tg00N=S2U!yi'!uC$eS2VO1!uI+f0O2S2WQ2?f0!sK&f=Q!sI1!z3$XQ2?f8!sI&g00N^S2YQ!}^+FO1Q!|t%ZQ1{!#3h&g00OIS2[Q1IfFO2S2\!w5&]!x=$E!s+$q!#4$,2^O2S2_!t0$OfS2`Q10!xn$|Q1@Q1Hg00PKS2aQ2ZQ2]g00PmS2b!#6K$!sQ'1!#B&$QSS2c!s\$!s%%Lg00R3S2d!t}+\g00RVS2e!sZ$!sc+>Q11f0i261xpB0126!se$1Q!u=%0O2!s<%S2fg00S;S2gfFfFQ2SQ11fFO2O<Q25!xg$S!sv$!ug$hOBQ1{Q2_Q!t}7Q!tx1Q2dQ1DQ1E!si'EO2S2iQ1zQ2^Q2e!sd1y!s^'1Q1Lf0!vl,!tv%g00ShQ1pQ1q!su'qO2O<OBO<g00TLS2j!#9g&>Q1?Q1E!wr%kO1S2lfHO3!z9'[!{j$kO2S2mQ1@fHO1O3S2nQ!wn,=Q10O1!t]$=Q11O1!#;/'U!sm'1@f!s>$@f0O1!t'&0f1f0O3g00UP!s1$2O3i271y!u:$7!w8'oQ2lQ2f!tt$1f0!we'EO1S2p!u+%qO1Q!x@9!x;,2fQ2gQ2kQ2!v1'2qO2!u\'kQ2qO3eO<fH!u[&!vV'!uh%2O<fCO4S2rQ2ng00V3S2sfIO1!#7S&@fI!{3%tQ2sQ1DO1S2u!sC'!x9$v!s?$pO1S2w!s?'qO2S2xg00VXS2yQ1IfJ!{m$W:S2z!#3T&!s;$!wU/fJO2S2{fJO3O2!}i%fJQ1I!sL,{Q1IO3!~\%!sX$KO2S2|!sB$y!tH$!xa$LO2S2}O2S2~Q!t>-Q2}!t?1!s7$S30Q2}!tA,Q2}!tB/30!tB+S3!s^'!t5%MO2S3!s>$3!}]%WTQ1sQ1tO2S34!tB&1sO2S35!v8't!#:c%IQ1u!#6<&S36!s/'7!sN'!s\$8g00X<S39g00XX!t&%f1O3pB0000i282Ha!xx$8S3:Q38Q39!sf'uO2S3;!#BH,8S3<f!xl$2TQ!#6F%s!vh$35eS3=O1S3>Q36p-0!s%%!z/'!s%<g00Y<S3?g00Y\S3@g00ZHS3Ag00[4S3B!sI%[]S3C!w8$4O2S3DQ!s?'\FS3E!s1&o!s-%]P!#6:&3FQ!s\&3O2S3GO3S3H!sa%Q!s\$Q!sH,!wH$IO3!sE:!su$JO3S3K!s9&1~O2S3LO3!s$%S3Mg00]nS3N!tk+^Z!s-%_!sW%PO2!sb'!yH$OO3S3P!t?'!s?%!#CS&25O1S3QO1S3R!uB%S!sO'!us&Q3G!s/'I!s/'J!s/'L!sv-}!sf%TO3S3U!t}'O!#T>$_lS3V!x-%?Q3@Q3AQ3MQ!u9'Q!tl,!tLA!s}-Q!sv%g00`XS3WQ3@O1!t;&a8S3X!s7$g00aXS3Y!sf$!s+,g00b6S3ZQ11f8O2f4g00bTS3[Q11O1O4f2!sT'!sI$:O2f6Q!sD+O4f!st0!sL&9O2f5!sL,f3!sD0;O2f7!sj/O4g00c2S3\!s9$g00cPS3]g00d4S3^!s;'d_S3_g00e>S3`Q3`g00e^S3ag00f>S3bQ!sQ&Q3_Q!sG$Q!sB%bS3c!sB:gFS3d!sB7f=O6g00gjS3e!sb:hNS3f!v`%i9S3g!xj$5O2S3hg00i\S3iQ!s<&bO2S3j!u]$jCS3kO7O7Q!tc9Q!t^:>O6Q!tY9Q!tT$Q3hQ3ig00jcS3l!tD$IO2S3mO4Q3kO7S3n!tD$1hQ3`O1Q3]!sr9!t1@mg00kFS3o!uO'cO2S3p!t1&!t&a!sw%4Q1b!|J%qQ3iQ!t&Mc!uEWQ!u@,6O2S3r!vK+s!wN;?O6!t\F]!yJ:km!tuV!x<%PO2S3t!v3$!xB'O6S3u!tZ,!sk>g00lQ!s-%m4S3v!s~$v!w>-!#Wb$!#SJ$3wO2S3x!wY-!#8%%yO3!t\'!#GR'3zO3O2!te$v!t/&WS3{!t%$t!si'ZO2S3|O3Q3rO3!u3'8!vdYQ!uiJ!uV'xQ3jO3!to+Q!tj37O2S3}O3!ue-!v$,~O2S40!u&O!t`?40!x,0S41!{=~j!|H'!sSAj!sS$y!uW'!}{br!|`-!vd&2S42!}{4!w~FhQ3tO3S43!sy$!s:%y!s/&42Q!z6$!w^,!s$3g00n:!t3,aO2S44g00n\f0f2Q2Sg00oNS45g00onS46!#De$45g010Nf0f2O2Q46O3dg011:!uG$If1O3O4S47i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#M/$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__x!#K[$Bi2C4__x8!s4$Ci2D4__x9!s4$Di2E5__x1!#KA$Ei2F!s5$!t\%Fi2G4__p!s4%Gi2H4__p!tj%Hi2I4__p!tj%I!#E6L!#I1$f;!#HW$f0f4O3S48O2Q1Gf<!s<'!#]g$49!#]3$HQ1If;O2S4!#Y'%f;f<O3!#UV+6O2f@O2Q29g011Y!#HF%4!t3&Q2!#Z:$Lf;!#_%$!#4O&O1!#Yq'f=O2S4<f8!#Y\+Q!sf+1Lf<f:O2Q1LQ4<f;!sJ-!t]&!t~$Q1GQ4:Q1Hf;!sn$2!s1%:!#Vj&f9!#[_%Lf:!t\$!tX-!#Yk'!s+V12<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$If0Q2?f>!t|&HfR!#MQ$!#OE$RO2Q1@fTO1f4f?fFQ1NfEfRf>Q1qQ1Ef6f7f:f;f=fDfKfMfNp,3PADOGi2J7__arith!{a$Ji2K7__sat15!s7$Ki2L!s7&4!s7$L!s='M3z13!s3$Mi2N3H!s3&Ni2O3z12!s3$Oi2P3H!s3&Pi2Q5cstr1!s5$Qi2R!s5$0!s5$Ri2S4cstr!s4$Si2T3Hk!sA%TO4i2U2H!s4%Ui2V2H!tl%Vi2W2!sg&Wi2X2q!s2%Xi2Y2H8!s2$Yi2Z2H7!s2$Zi2[2H6!s2$[!sh'\2H!uQ%\i2]1!tN%]i2^1q!s1$^i2_2H!uS%_i2`2H!uE%`i2a2H!uB%a!th'b1H!s1$b!#i~$g!#V:$!#xA%Q3?Q1CQ1WQ1B!#Ct$4=!#jH'3O3S4>O2S4?g012SO6!#^e+6!#^e%Q4?O2g014@Q1Sp,1mQ1NQ4>f7Q25p,3STRQ2jQ1|Q26!sQ$!{I%!#To%7O!#d2&@Q4?O1S4@O2S4AQ!#^m3Q2aQ26!s`$ff7O1S4!#gR$!#\sK!#kG$4B!#YIHf7f7!#^F%7!#^F-hOBQ4?Q4@!#Y?%!t~%CO<f0O4Q4AQ!#\p48O2S4DO1S4Ef:!#\p14D!|3%:O1O3S4F!#\m?2oQ4E!#[z%2p!s~%G!#[jK4DQ4G!u+'G!#X/'!s=$!#[j$:!tX&!#[j+:!#[j%5O4Q4FQ2sf;!#[b-;O1O2Q2s!x%&H!s@&!v2%IQ2uQ2vQ2wQ2x!#Z>/=O2S4JO2!#Z;/4!#[T1!s7$S4KQ4!#[V,Q4!#[W/4K!#[W1!t/&>!#6R$!#[\%f?O2S4L!t</f?!t;1!sI%Mf?!#\i,?!t80M!#[M+4N!s[&!u]$OQ11g015\S4P!#kJ'4Q!v%&2L!{W&!#op%4RQ2Q!#7<-S4SQ4P!#m$%BO2S4T!#6L&!u{$TO2Q4R!si'!#mQ&DO2S4U!#i8%!su/Q34Q37Q3:Q3<Q!#Zo&Q11Q!#U#%Q!#Tv%!#SK%1O2S4VQ!#S9%!#Dnuh!#E|'W!#Lz:3!#Lz/4WO8Q44Q4!#5r$9!s+$:!s+$;!#A0$!#?J$!#?$&GQ2W!#yg$H!#B:$2S4X!#;73Gf0Q1HfGQ1EO2fGfCO!#69$J!s+$K!s+$!#9:'c!#9Q%!#78$ci2d!s7&!ta%d!s+$M!s+$N!s+$O!s+$Pi2e5cstr!#70$e!s+$Q!s+$R!s+$S!s+$Ti2f3HW!#8a$ff0O9Q1=g016MS4YQ3XQ1CO1S4ZO1S4[g016oS4\!#6X%g0184Q2;!#6x$4g019ES4]Q4Zg019gS4^Q1CQ25g01:FS4_Q1C!#5N'>O3!z~$3Q!sL'Q!sG+8!sG+Q4ZQ!#z}%1:dS4`Q25!#9+$!sT,9!sT&S4aO2S4bO2Q1!#@n$0f0Q25O!#Cq$5S4c!sr+;;S4dQ4?!sf&O2S4e!s\+Q!t5$f0O2!sd-Q2Y!sD/Q4eO2S4f!sH$!}K%g01;RS4gQ1P!~\,4@!}S&9O2S4h!}g%iO2S4jQ1PO3!#6_CfQ4j!#9J7g01;o!#9L+4gg01<O!#8f'Q4eQ4i!s`;=2S4k!#:1,1!#5>+1?!#m<%!#GV$4!v['lg01=RS4m!#9f%4!wC,h!#:bI9f9!#:b%9O2O<S4nOBOB!#:i+<!#=0%!#=g$9!#uN&4o!#=?-4h!#4?$!#7|$p!#=084o!#=0%9O1S4q!#=0R!uL$qQ4n!#<U44CO<f2O4Q4p!#<J5:O2S4rO1S4s!#I_$!#97-r!#<J$<!#<J$t!xiDs!#<J+!s~$u!#<JLrQ4u!#<J&u!#9++rQ4u!#<J$<!tX&!#<J+<!#<J%7O4Q4tQ2sf=!#<J-=O1O2Q4HQ!#<714LQ4NQ4OQ!#o[-4@f0O2S4v!#<C2v!#<C2vO2S4wQ4v!#<C-v!#;1/w!#<C54@f1!#<C%g01>9Q1P!}f%!t;+!s6%!si&g!s6&S4x!}+$!#<C'!#}/$!sM'xf0!t7&!sX%!$2W%!#>j-EO2S4yO2S4z!uP1y!uP3!sK${Q4y!uP/y!uP0!#sF+S4|Q2m!s;$QQ!#<q-HO2S4}!#<q/}!#<q7JO2S4~!#<qJ!#RU;!#l+%N!#m$6OO3S50!#k`%!sP4K!#oW90O2S51O3S52!#mk,!sr$3O3S54!sw>!sL$5!sE&!#lq+O3!#>v+!#li2!#?0%3O2S56f5!s5&5O2S57O4!#l//!s^74O2S58!sM0!sj'2O2S59O4O4!#@/Cb!#@FO!#?n87O6S5:!#j=EQ3t!#@d&5;!#kI=!#hwG3~O1S5<O2S5=Q3o!t&,!tWG5=!#_X'!#_ZE!vCg8O6S5>!tjA5=Q3ig01>[S5?!t{$|Q3}O3S5@!#aW+!vSW5@!v@$!#d$&!tr;9O6S5A!#bed!#ad$}Q3tO!#au$|O!#m]~!t1$x!yp+B!uU;:O6S5C!tT-5;!#c6&!#G_E=!s+$>!s+$?!s+$@!#Gw%B012H!s+$Ii2g4__p!#?q$g!#4m>!#`2$5!#6_$!#8+$!#8;+4!#>w%!#]y$!sQ%7!sQ&5Q1?f4!#3=$D!#7X,5D!#W'$5E!#^X'Q1L!sq&S5Ff5!sQ+1If4O2f;!#8-&!sK%3!#^>]!#]r/!s+$gf0Q1v!t-&:!#`K$!$'F%?Q4@f<!uQ%?Q1Pf:O2f:!s;$Q1Nf8f9f;fCfGO=!wK$J!#J[,c!s2%i2h!#Jx%!#[[$hi2i!s7&!x,%ii2j3z!#^3%ji2k3H!s3&ki2l3z!#^<%li2m3H!s3&m!s+$!#Ke5!s+$!#K\;!s+$fO4Q4bg01?>!#Ib1O6!#I|&!#J['aO3O2g01?_!s8/6!#C$&AQ1C!#II'g01@Ag01A^S5G!t%$1Q1MQ1BO1S5Hf1O4S5Ig01B:S5Jf1O1!xS-g01CWS5KQ5IO1S5L!w6%5LQ!$HD+\O1S5MO1S5NQ1!$H|$1Q5IO2!#d`&g01DnS5O!th'1Q!tU+5Hf2O4S5PO!#L5$!$@n&5K!sJ03O4O1S5QO2S5R!tO$QQ1rQ!t?$f0O1O2S5S!#I;'5f!ux'2O2S5Tg01EJS5U!tB0O6!t<1PO1S5V!uU&V!t++Q5T!u='Q!u8,C!$Y2$!u#=4!u#%W!sv&WQ!tm225f2!tP%!uF4Q2!#h9'Q1wQ1<g01EiS5XQ!$W#1=O2S5Y!}Q&ZO2S5[g01GFQ13Q5<O1S5\g01GnS5]Q5\Q1Pg01HQS5^!s4%O2O3S5_O2S5`O2!$OS%4Y!$Q%$5aQ4YQ4ZQ5aQ!#R_'!#Pn$4Q4]!td%IDS5bQ1;g01ImS5c!s1%JKS5d!w[$4S5eO2S5fQ1ii2n2bsn10112600021012n00!ss%Q!sn$Q!si$Q5df5!sd%gO2S5hO3i2o1b!vZ$oS5i!v4%!v+'LQ5ZQ5`!wg%iQ5OQ4[!u%,!sL&5YO2S5j!u5&[!u`$[f0!sN41L!v},>O2S5k!v}&l!#EA%S5m!sk$S5nO3i2p1o!te$pg01KKS5oQ10!tN15jO3!t575Z!t$&pO2S5qO3Q25Q25Q5o!uR$0Q4[!#]9%5r!sf,O2S5sQ5sQ5jQ5!$>q$<Q5r!#Fy%5sO2!sg$1!v>+O1S5tQ5tQ5YQ5p!#Lm&<!sW'tO2S5u!#O@,!{B$4O2S5v!#UB,!{n$vO1S5wQ1PO3S5x!#O5B5vQ5w!t>&5wO2!#RU,f3O4Q5x!#R\/>!#R\&5y!#hu4>O2!#Rc,5z!#Rc85y!#Rc%>O1S5{!#RcR>O1Q5{!#U1I>f>!#U1%>!#hm84C!#Pj%5z!#S>5?O2S5|O1S5}fA!#S>15|O2Q1@fAO1O3S5~!w/D}!#S>+?O2S60!#S>K5|Q60!wj&6!#PN+!s=$!#S>$A!tX&!#S>+A!#S>%<O4Q5~Q2s!yJ&7O2S61!#SI,Q6!#9?$2sfC!#S`-C!#S`:zQ!#O|'!#g_$G!#SU0f!#jT+!y,%GO2S62fG!#A&,G!#Q#-62!#SQ1fHO2Q!#Q'-!#PP%!#Py&~!#Py7L!z<&!#PvB!w2&!#fi3Y!vr$9f1!#M{+S63!#Mk+!$%~HyO3S64!$/%+!#IR$64!#GF%t!$%~'!#E\FS65!y0'!~=%L!$a-$S66!#5Y%66!v8&P!#|3%!#CC'S67f0fOQ1NO!#eA$!#fD5!s+$!#BE%!s+$!#f-7q5cstr!#g1$!#vV$!#AVAi2r3CL!#f:$rO8O8!zU$0Q25O2O8Q4]Q4Zf4O2S68f5!#AB$4[Q68!#75-qQ25O4O3!#8w&!sZ$5O2!#8d%!#;>,f0Q5fQ1i!#:RJ6!xH%9O2S6:!#dv%pQ2SQ5aQ5h!zT%!s1$Q5hO3eQ5nf0O!#i\$b!#9u,M!su$[O2!#:s%g01KhS6;!#;,'6g01MLS6<!sO%g01N1S6=Q5\!s7$_O3S6>O3S6?g01N\Q5[Q5\!s>$!v1%5ag01P<!v0'6?Q25!uh$e!u%$nS6@O5S6A!u\94O1O!w%$BO3e!uI&6AQ6BQ5aeO3g01Q\S6CQ1SQ1TQ!$p{V!#@u+5kQ!$pW$S6D!#=_&lO2S6EQ1_Q1af=f<!$lgw!$kK$Q!$k>$Q!$k9%Q5]Q13Q19O1S6FQ1O!$lw9Y!s%-!$mC4!s5%8O1S6G!$lg%6HO1S6I!$l{-O1S6J!s71O1S6KQ5^Q6FQ6KO2O3S6Lg01S;g01SgQ46!to'bO1S6M!to&3wO1S6NO1S6O!sd$!s?$!t'$!si$PQ5]!s;&5<O1S6Q!sL-H!sL'RQ5_O5S6S!s|$6O1S6TQ1Ug01TSS6UQ1<Q!s+@g01U@!#E0$6V!yo%!w7%2Q6VO4S6WQ5h!s1$!sC,!xf$X!sl'!s\,s7!s\+Y!sV-gpO2S6Z!tJ1!s\-3!s\+[!{@&6DO2!sO43s11!sP+\O4!t0-raO2S6]!uZ7!t6,a!tl'!tH,1!t562s9!sN&!ui/0!sP,!sV45!s~0Q1_!s|7t4!s|+O4S6^O4Q1i!wa=!s_&f<!u&40O2S6_!tU68!v;+`!u0/!wC$a!u3<!te'S6b!wC'E!u68!wl,c!v90s!t/$d!wBAs2!u>3a0!xQ90!wC61!wC>6!wC2a!u385!wC0eO4O4!$y?7!~h+eO1S6fO1S6g!~E+2S6h!#4,6O7S6iQ2SQ4YQ12Q6FO1S6jO1S6kQ4]Q6jQ6LO2S6l!#9`$6kg01UmS6mQ1SQ1gO2Q6lO3d!sh$5g01VoS6nO2S6oQ!$A'&WOS6pQ6LO1Q6n!sR'Yg01XOS6qg01XoS6rQ1!ts$sO1S6t!tI$sg01Y[S6uQ!sD$Q6SQ6T!#8t$!#oh%6tg01Z;S6w!t,&v!$B4$Zl!tl$!uX%!#:,$<Q1;Q6EQ6>!#M&$6@Q5g!#3I$\OS6xQ!tX$]WS6yQ1<!v+$CO1S6z!#ME%6{O2Q6uQ6yQ6{g01^@g01^iQ6M!wu$Pf0!{v=!s+%W!x@%f>O2S6|!xf%6XQ6YO4Q!#3g+!#3L&!#TC1?O2S6}!#:V%O2Q6\O4S6~O4Q6]Q!}GL=!z-'6_Q6`O4S70Q!|m,b!tI36!#pA$S71O2S7!tE$!|M%6dQ6eO4S73O4O5!zK$!w#%1g!sd&6TO2S74O3!z2'!sM$mO4!$k|&Q6xg01_YS75Q6iO2S76f0g01``Q76O1O;!#T=%5XQ6EQ!#VI,1<f!#=b'LQ71!#SH&77!#AS%oS78!#Tz3l!#Tz&78!#R=&m!#IH%<Q5mQ5mO3e!#Ae26E!#Ae'Q6;!sk+6g01b;S79g01bcS7:!yn'S7;g01cOS7<!u'$!#AU-1<Q7;Q5mQ1<eO3Q!#@Y'!yKD6:!yA5!xf-S7=Q1iQ73!~s&!~D9Q5]Q!#?C5Y!#?I6!s5'!#>y37>!#>y37?!#>y%7?O2O3S7@g01dnS7AQ7:!#>A%!#>9-!si$2O3Q!#>9$4S7BQ6TQ1U!uf&!uC%!ux/!z`877!zJ4!#5j9YQ!#5Z/7C!#5Z8Q2SQ!#5G'7@O2S7D!#5G&Q!#5B$6hO2Q7DO3dQ!#52&Q6pQ7@!#5,-!#4h&Q!#4c'!uW$O4O2S7E!#4c&Q6w!s^%7E!#4^$eZS7F!zo$<Q6xQ75!v0,!y0>!v&%!#Go17O1O4S7G!~H+!#3hJ!uk$H!#3h0!y}/I!#3hA!#5%'!#3a&J!x#5f0O2S7K!x%$S7L!x+4!we;O2i2s1t!~=$sQ79Q7:Q72!#7r$77f0O5!#cY'g6Q1_Q69!#367?Q1^!~:&7GO2S7MO2S7NO2S7O!#3D&!~}&!sX569!v8%S7!$${&<Q7PQ7PO3eQ!~k$hRS7Q!tM&3S7Rg01i>!t]'!~e,RQ7P!~e9!w'5!vd7!#4U,?Q7H!#SX,!#7I&S7S!vzJ!~w=!#KH7!s22!#KT1!s%%:!~|,T!#31-UO!#3D3V!s95W!#3W&W!#3W$Xg01j\S7YQ7Q!#Jr+18O1S7Z!#3_,V!#3_%!sI,Y!#|u$7[O1!sN-U!sN0!#L'-!t|$2O3O4S7\!#4D0I!#<LFQ7O!#<M1Q6aQ!wP6!#C>5YQ6fO1S7!%?5+2S7^!#4ZFXO2S7_!#4Z17CO2Q7_!#4Z3X!#4ZA\!#4Z'`!#4Z/XO1Q7`O3dQ!#4Uj8!#4U$a!#4USAO2S7b!#A?17c!#4X-d!wtB7K!wl4!|o?b!|o8e!|o5!wv:!#A$%!#4f$!~}$7GO3Q7O!#4f/kHQ7OQ7G!#4f5g01lcS7fQ1K!#4q0aO2S7gO2S7h!#I}3!s%~!s%c5M!~U3!s$~!s$&S7iO2S7jQ!vN%kO2S7l!#8A'1wQ11Q1KQ7NQ1uO2!#cI&!xx'7ff0!s`$O2Q7lO3i2t1z!sb$t!#8}/!wj%7NQ7iO2Q7M!#8}$mO2!wx'OO2S7ng01m@Q7NO1!#8c'!sf+7n!s^&Q7m!#9O'ncS7o!y6&3S7pg01oO!yF'!#9O+pQ7!#E69!{zD!{^/7hO2S7q!#4{6!{\-S7r!{_@!#9PB!#]f1!#9k7YQ6NO1S7s!x5,t!xH5u!s95v!#9<&v!#9<$wQ7YQ7o!#8D6u!#8_/!#9J/t!#8z86O!#8u&x!#8u/!#5ZC7l!#5E5!#4j-Q1iQ!vu+!#FI4!#8m0y!#8mFwO2S7z!#8m2^O2Q7z!#8m3w!#8mAx!#8m'{!#8m/wO1Q7{!#8mY!#74'!v1%S7|!#8S>4TQ1[O2S7}O2S7~!#8O&80O!#RhO!#Ce5!#:?19!#h_%81O2S8!#8H%!#9+L!$ZO'!#9+-!|K-8!#Nn&!x5;!#9+/oQ7qQ7aO3Q7l!#9+-20lQ7l!#[~$!#9+422HS84!#4C%82!#4C$!uF%5Q1`O2O2S86!#5[17k!#5S284f0!sU&Q!sU+!#5N084!s^$!sy&7!#5F+lO2S88g022fS89Q7kg024KQ7jQ7gg025dQ7hQ7i!#~h28O2S8:!#~h18:O1S8;!#~h$8<!#z_B8:Q8;!#yW%8;!#~h07O4Q8!$RF0B!#~h&8=!#~h4BO!#~h-8>!#~h88=!#~h%BO1S8?!#~hRBO1Q8?!#~hIBfB!uR%fB!#~h=;O4Q8>!#~h5CO2S8@O1S8AfE!#~h18@O2Q1@fEO1O3S8B!w/DA!#~h+!s~$C!#~hK8@Q8C!wj'C!#Ml%1!s=%!#~h$E!tX&Q!#~h'E!#~h%@O4Q8B!#~h+;O2S8D!#~h-8DO1S8E!#~k$G!#~k-G!#~k9!$Pr-IO2S8F!#~j0Q!s7$!vK0FO2S8GQ8F!$@=,8F!#~n-8G!$h^8J!s8$!$#}'K!$#}1K!t8,|fK!$#s,K!t'/2|!$#s2LO!$#s0!#G]$NO2S8H!$#}-8H!$#}7PO2S8I!$$$H!$#z3!$#o$!$#j+!$FqWg027AS8J!%2-%7iO2S8K!$LoG8KQ3og027h!sq$!%2n$sO2Q1;O3S8L!$K0+!$$\9!xX,7i!vH%7iQ1uO2O2f!#~_$!$#}Y!s+$!$#tG!s+$rO3g028KQ7a!#9~$!#DW184Q88!#7;'7!#DW&29eS8M!#8a%3S8Ng02:Q!#8q&!sj+8NQ87!#bgS!#;'-85O2S8O!#@]5!#<x2!#;/A!#DTQY!s%7!sY$3wO1S8P!#D3,8Q!#DF38R!s95S!#DY%8SO2O3S8TQ7YQ8M!#DY5!sd$!#V:8!t:$!#V}/8PO1S8U!sI&8U!#Da%8V!#DaP86!w&O!#Da2!s%2YQ!%lS&O1S8WO1S8X!v%+2S8Y!#E$E8TO2S8ZO!#E$1yO2Q8Z!#E$28T!#E$@!v+$!#BE$[O!#E$,!s^$8[!#E$J!#Da@!#5-$CO2S8\!#Dk$8]O2S8^!#Dk'_!#Dkr:!#Dk&`O2S8a!#DkR8\!#Dk+S8b!#Dn7c!xa&!w{;!#Dn-8MQ8O!~q$Q86!#Dn+Q5XQ7~!#pj<8]!#pj&8d!#pj'8e!#pj27}!#p2&8e!#dk0!sB$!si'f!#:R%<Q8fQ8f!#p}57~!#p}/!s~'6!#fo&~!#ps$8gQ7<!u/$!#pn18gQ8f!#5,`!#GT'a!#GT%!v:$!#FV%h!}A2S8i!}D$!yU2!waB!#qAB!#5B-!}s2!s8$!$1V'8j!#4{4k!s95l!#56&l!#56$mQ!#qS-1OQ1cO1S8n!#4{,k!#4{/!sA0j!sA'_O4S8o!#4{;!v9%!}I28dO!#mn2!vO'S8p!#RS9!#4Q+S8qO2S8r!#4TFmO2S8s!#4T18YO2Q8s!#4T3m!#4TAo!#4T't!#4T/mO1Q8t!#dE_!z62!#3Z=;!#3Z&uO2S8v!z^&u!z^+!z[4w!wH07K!w@6!tm<!#5@08v!#4pR!%,]%!#4p%x!#4p7y!|5'r!#R`E:Q8^!#rN$8df0O5!~?,!yO&!sl9!|{:4!#>|2!|{9Y!}M4!#?l,!#]'$S8z!|{/{!s3/|O1!s$AS8}!}S'}!}S%~g02;og02<[!#?L6|!}O1U!sA-{!sA,13Q7[O1S90!#>I0!u3'!u%/!tU$91Q5^Q90Q9!$<F$92O4S93!~;&!w#&45!#Vq$=MS94!y+$h!#E<$95!$'}+!t>28W!t4/6O2S97n010!s#$20000S98!~,G~O2S99!~,3rO2Q99!~,4~!~,A!uO$!|Y$9:!~,0~O1Q9:O3dg02>:!~+B!|m2!{i9[!{i'9;!{i%!#5R4!{l&f0!{k@7!wE%Q95!$07%8rQ6=Q90Q1;Q92O3O3!s?,74O3!w+-101Q98g02?VQ95Q8qQ1fQ96Q6T!xa$2!#Sa&fO!s1'96O2O9O4!#Z52:O2S9<!#Z519<O1S9=!#Z5$9>!#V+B9<Q9=!t6'=!#Z509O4Q9>!#Z5/D!#Z5&9?!#Z54DO!#Z5-9@!#Z589?!#Z5%DO1S9A!#Z5RDO1Q9A!#Z5IDfD!#Z5%D!#Z5==O4Q9@!#Z5/4yO1S9BfG!vy+4{!#WP&3S9C!vuDB!#Y{+EO2S9D!%,}LyQ9!u+&Q9!$-t%11!s=%!#Y{$G!tX&!#Y{+G!#Y{%BO4Q9C!#Y{+=O2S9E!#Y{-9EO!$Ye%IO1Q2t!#YlAKO2S9!#Yl29!#Yl29FO2S9GQ9!#Yl-9!#Yl/9!#Yl,3!ux$!#Y]$M!#Y]1M!t%1fMO2S9HfM!#Yg,M!s~0H!#Yg2NO2S9IQ!#Yj-!#Y7%!#Y`&I!#Y`7RO2S9J!#Y`H65Q67f0fU!$X-c!s+$!#W/M!um&8\Q8b!$WE$11Q4U!xv$R!$SU&!#@}u<!#@}%9!y$$L!#@}$9K!#@}'S9MO!#~zJ!$j\,!|&$N!#7@-O!#7@9!#ARI9L!#ARK!%<~$S9P!$9q8!#80%4!s|$M!#Nm$1gQ!#;x2!#8v9!#k]'!#3[&8D!#7O-8E!#7G%Q!#fMCDQ8!&/~&!#dk$!#7G+:O4Q9Q!#7G/E!#7G'R!#7G4E!#7G0S!#7G9R!#7G%EO1S9T!#7GREO1Q9T!#7GIEf!uR&fE!#7G=>O4Q9SQ2rQ2n!#53+>O2S9U!#53/U!#53&J!#h,-J!#h,:~Q31Q33Q!#4<'N!#4<1N!#3n+IfN!#42,N!#42/I!#422OO!#fs6QO2S9V!#49-9V!#497SO2S9W!#49H1!$gu7!$g`J!$gF+zO3S9X!$g`6!#f5$[O2S9Y!$gkT!xn'!s/%!$gY$!%rq'9Z!~l&66!~b,!$go0f0fV!#6d~!#6d>!#De%!t}'Q9;!#6q'1?Q9N!sA-!#6~~Q5df=!#6~&!wN$\!#6~%[!#6~,]!#6~>9P!#_B$9^!#6TX\!#Q$PNfFO2S9_!#Pw'S9`!#6_@]!#6_Z!#{m$!%&61<O4O1S9a!w]nf0O2S9b!w?$!%G+$!w>&c!#;>K?Q9_!yI,!#;-ab!wX8!w,Cc!w,[!sf%!zn89aO!$$[%!s0$!#ol%!t6$45Q2SQ45!%JU&45!so?!x32=!x3%d!t++d!t+1f0!t0%!s~S?!s~%e!s~+e!s~6!~'k!tJ2@!tJ%fO2S9g!tM&f!yc-hO!$AwRIO2S9i!ymlg!~GM9iO!#\64!z3/f1!z#Oi2u1KpB112uf1!xCT>!vw%j!xC+j!xC1S9kQ46O3!#MJ&!$G7%!s1$!#6p%1aO2S9lO3S9mdS9nQ9m!#3d%9!#;I$!$d-$2A6S9o!sZ'!tiFA!ti%p!ti+pO2S9q!tR$S9r!xg%s!#3f$t!ts$!}&%f1Q1`f0!$z@%5Q!tC+!y<$!sd%u!uK%!#:2$9s!tu+Q9o!$2D%S9v!sz/0Q9rQ89Q9rg02ASQ!tV$!#VW2AO2S9w!#VW2wO1S9!%UA$S9y!#R`CwQ9x!#Q}&x!#F60@O4Q9y!#F6/K!#F6'z!#F6/|!#F/-{!#F/9z!#F/%KO1S9|!#F/RKO1Q9|!#F/IKfK!#F/%K!#F/=DO4Q9{!#VP/2}O1S9}fN!vr+30Q1@fN!#VP$!%17C9!%17,LO2S:!%17L2}Q:!%17&:!%17+!s=$!#VP$N!tX&!#VP+N!#VP%IO4Q9!%17,DO2S:1!#HC-:1O1S:2!#HF$P!#HF-PO!$1MDRO2S:3!#V_1!s7$1!#U\+!s7$S:4Q:3!#V_,:3!#HS-:4!$1M8SO2S:5O2S:6Q!#I^'T!#I^1T!t>1fTO2S:7fT!#Ih,T!t;07!#Ih2UO2S:8Q!#Ik/!~k7NO4O1O2S:9!$-Q'1IQ:9!s1+!s<-!#3W:P!sj%!sQ$!#J>1!#K2'XO2S::!#K2-::!#K27ZO2S:;!#K2H!$3#xQ3o!#K'&`O2S:<!$2zG:<Q8JQ!$2bI!uj&`O!%O,$`!$2bT!&,{$!$2hgO2S:=!#7|-9r!up&>!#7t$!~'&G!#7q+1f0O2S:?!sF&=Q11f2f1O3S:@!$u#%:A!s>&1f0O3S:B!sd,2f!z0$C!sd$S:D!xN&:D!sX&3f2O3S:E!s>%g02C!sl%2f1n20!#=S&12!s-%!#3e$!%o$%!tz&:!&2s$4!s+$5f0!#;XACO4O1S:F!#;X&!s0$!uy%GQ1`!uO%H!|z'GQ1`O3S:I!v1&11!t,BDO4S:JO1S:KO2S:!#]C%:!#]C&S:M!sx$Q28g02CQS:N!u=$I!sk0EO4S:OO3O1S:P!w&'QQ28Q!sU+:JO3O1!ta<:OO1S:R!u[+R!tN&!uE&S!wM'S!s{0!tR/FO4O3S:TO1!wa,hQ:JQ5JfDO1!%vw$Q:1Q4cfC!%RR%:JO2Q!%Q;-DO4O6O3f1n211!x:$1!x:,Q:Qf0f1O1Q:Pg02EHS:UQ:T!t]$CQ4=fFO3S:VO2g02Ea!%[e$i2v1!x^%vg02FPS:W!%[~%:UQ:UO4!vw%G7Q!s?-g02GiS:X!}e$g02HG!sZ/g02I:!s4%O2!s9$Xg02IgO!v7:GO4O3!ts,GO3f0O:i2w5lemm!&^-$wg02JXfFO!{1$!w&$VO1g02L9!&kP$fP!#bQ$:Y!#8\$2?Q1EQ!s4$1HQ:Y!&cB$:Z!sD/1LfQ!s\&[!sN&[!&yD%HQ1LfR!sC&\!sc&]f0!s~'\!vc$L^!sP&S!sP&^!&$=$3g02M=Q!%Ys/!%|z&S!%|z&:_O3S:`Q4dQ1>!&g,$:a!sH&O2S:bQ4=Q1wQ6zQ45Q6zg02M^S:cQ:b!#B;$:dg02N>S:eQ1CQ:_Q:bO3Q1h!%%S$:f!#tU/0Q6zQ1=Q6zf!%?r$CQ4=O2S:g!%?]&S:hg02N\Q45Q:dQ46!#BN&!#4i&:c!#3O$!#4f%m!#49&i!{b&1m!sF&!sU+!sG$!#F/%!}&%jQ:i!sF,3!&GU'!{y+O8!#4\%0!#4\D!tm$:j!#4\14dQ!vf%T!vf%kQ!&$%%mQ!s2$!#9,$!#?<'!s/&!xO$lQ:7O2O2S:m!#EN%!#CM'mQ1@Q2?g02O[S:nQ:kQ:m!#En8!%~u-4lQ4mQ:aQ:l!#CfI1EQ1EQ2iO<S:o!u=&Q:7!#FPITfT!#FP%TO2O<S:pOBS:qQ!&##1!#J=+!z`6T!z`+!#:~%s!#J[1:sO1S:t!#J[$:u!#FkB:sQ:t!#F0&t!#J[0JO4S:vQ:u!#J^/U!#J^&:w!#J^-:8!#J^,:x!#J^8:w!#J^%UO1S:y!#J^RUO1Q:y!w4JUfU!w4&U!#J^=NO4S:zQ:x!$UB5VO2S:{O1S:|fX!$UB1:{O2S:}Q1@fXO1O3S:!#JvC:|!#Jv+VO2S;!#JvL:{Q;!#Jv&;!#Jv+!s=$!#Jv$X!tX&!#Jv+X!#Jv%SO4S;1Q:~Q2sfY!#JT-Y!}:$;!#JW7s!z@<[!&4m,S;3O1S;4!#Kj+;3!s{%5!#Iv%\O2S;6!#Iy/\O!#Iy0!sI$7f\!#Iy,\!#Iy-;!#Iy+S;8!s[&]O2S;9Q!#K-&!#3&$;:!#LK/!s:%!&Os&:lQ1E!#LC,1E!t3$S;<!sG-!t6+=!s5$!&%s+!&V<$S;>!#MW1!s7$!y//;>O2S;?Q;>!t:-;>!uG0?!#MW4f1f!s7%1!&'70bO2S;@O2S;A!tF1@!tF3!sK$BQ;@!tF/@!tF0B!uW-C!#Nz/c!s;%DQ!#pZ4eO2S;!'1;%;F!xX&;E!#LQ7gO2S;G!#LQ5S;H!&'O@!&W%8!&&22!&q`654!&p?,!sX?!sO%!sMD!&+_+!s/$52!&'N$;I!t5J!sO%!&'{5!&'}959f6!s1'7f6!&'4%6O2S;JO!&qC-56f6Q58O4!&'Hr!&#hB!&%T%!&#c$gQ11Q8!x{$KQ3q!&`=+!&#k;5AQ!&nfI!u+QC!u+A;KQ3i!&da+!&qSS;O6S;L!t2Hm!&+f|!#U#A8JQ!&oG'!sSB!&q2$r!&+b`!&g3%m!tAO!v<P!sv@j!uf$v!tW'tO3S;MO!&+t_!&+G<<!&rs0!|/B8J!&46,;N!&i'+!&+s]A!s+$!&+y/!s+$gi2x4__p!&gj$x!#6ED!&+Z$!$UD$1f0Q1?f5f4O2!#8x%f7Q!&f0%!sO%!'=g%f6f3O3S;O!sK%!&fA&6Q1IO3S;P!sX,!#=o%3O2Q!sT&!'VE%IO2Q!sO'?f5Q5F!#<m+If7O2f>!sA'1PO!&dxD!&d`H!&,N5!s+$x!&,T$;<Q;;!tQ$?f:f<O2S;Q!ty%!#<I%QO2f:f<!'KE$fj!&,R%=fGfdO@!x+$!&,T5!s+$!#]R$i!s+$j!s+$k!s+$l!s+$!&+z@!#]pN4O!%k+$UO4Q!#No$46Q:d!%i|%!s4$!#wU$!#QV&f0Q!#Q@$!#CM'U!#CM%!#NQ+U!#C@$RO3Q!#QV3!#Q@'o!#RT%!st&>!#J3%TO1Q:kO2S;SO3Q:hQ5O!sL0:aO3!#RC'!sc3UO1Q;RO2!#x_$!t5$pQ!%|i$!sS-O2S;TQ;TQ;SQ:aQ2S!sF%!#R>%;TO2!&QZ+!sI$!#M++LQ:7Q:mO2S;UQ:l!&Q,D;SQ;U!#K_M!#Om%:p!#Q1%:qOB!#Pg%:oO<Q!#M\$!#K-$!#HZ/!#HK7;4Q;5Q;:Q!#E\0f^!|~2^!#Go1^O2S;Vf^!#Go,^!#D-/V!#jj2_O2S;WQ!#Ff-2f0O2S;X!#Ff2X!#EF2XO2S;YQ;X!#EF-X!t>0Y!#Ff53f!y|$Z!#Fi$;AQ;CQ!#EN-;FQ!#DZBQ!#DWD!&HS'DO3S;[!s='HQ50O3S;\!#C#%S;]!sa4!'6W,55!#CQ'S;^!sP?!#E;+5!#DU,S;_!s[4CQ1!#SF%;`!#ET6K!sf0a!sf93RO2S;b!ud3;`O3S;cQ;\!#F$;!tC6!&L$'T!#Fh%d!tQ0e!un=IQ3T!sP-f!sP&!s/5!tM,c!t2$!sW&g!sE4[!sE/h!sm'!s/>g!tB<!s/,!u84!vX,!vl%QO2S;i!v7-K!#Ib4!wQ+!xB+!y$+;]!#I_2!s$K!&O-8!#rJ$f2Q58O4S;j!&Nh1;J!'<\-f3Q57!#J2t!#EOE!#J/%xQ4!|b$k!#Bg&5>!#E3Y;k!#E30!&JTI!uNy42Q3hO3S;l!#FjHyQ3iQ!sS+!ux[l!#H,Ny!#KC~!#KCH40!tyIhQ3i!sS,!#P:=CQ3nO7S;m!#M`~!#M`:x!uCH4!':x$x!#M`ax!xYN!tA&!xYP!#~`\!&S_';L!t6~!yRK40!&T9/!#NRJ!&5r$!'9]'!'8V-!#NQv!#N@F!#B%%5DO2!'4>$GQ5Ef7!#M^2Q!#AS$=Q11f2Q;Z!#B>-Z!#B>,f!'|K%;n!#NH35!sJ,f5!#OL&:Q!sP67!sP+5f7!#Dg,7!t7/5!#CN+!#N{'9O2S;of=!s:%2XQ1Hf8f!'7_%!#HE%f6f7O2f8O3!#O@C!#OFa!&Un%Hfj!#Q'&Q!#Qd'?Q1EfjO2O3!#O8'<f8f:f7!#O>%dff!#O>~!#O>O8Q:gg02P=O6!#Lh%:rQ:kO3g02Qk!#rc/Q:kO4O6Q:c!#v:&!&96'U!sb'`Q:b!sb$RO!#l6%!#z%$4O6O!'e`+bf0O1Q:]!#n7%!s5$!#x0,2110!s3&!t+$pQ:Z!$?o2HO2S;p!#t:1;pO1S;q!#t:$;r!#N4CpQ;!'c}&;qO!#t:/GO4Q;r!#t7/R!#t7&;s!$_#4RO!$_#-;t!#t>8;s!#t>%RO1S;u!#t>RRO1Q;u!#t>IRfR!#t>%R!#t>=KO4Q;t!#t;/:5O1S;vfU!vy+:6Q1@fUO1O3S;w!vuDv!#s~+SO2S;x!#s~L5Q;!$DI&;x!~8+!s=$!#s~$U!tX&!#s~+!#VE%yO<fPO4Q;w!$?y+KO2S;z!$?y-;zO!$a>%W!#tH-W!$?vEYO2S;{!#692{O!#Q]1{O2S;|Q;{!#6E-{!#Q]/|Q!$?v7ZO2S;}O2S;~Q!#T2'[!#6>1[!t>1f[O2S<0f[!#6I,[!t;/<!'hO+Q;7Q!#p}4^O2S<1!$>M-<1!#pz7`O2S<!&KP_!$bYP!&KA+!'N6'tO3O3S<3Q!$bM$iQ9X!#=i&!$bNU!'s%$Lf!&,/'<4!$bI$9Z!$bG3c!$bG~!$bGA!wE$Q!$3\$!s'$?Q9V!$U,,!$bW,!sQ&\O2S<5!sT&1!$WXzJO4O1S<6O2S<7!$:h$<6O!$WX'<8!$WX5!$bDY<7O2S<9!$V~KWO2S<:!$W%:!&H,8!$]i,!&]Y'!&]Q$1?Q<!#gW$S<;Q9JQ!&]H4IO2S<!%&O2<<O1S<!%&O%<!%&OC<<Q<!%&O&<!%&O1HO4Q<!%&O0S!#:,&<!%&O5S!#:,/<!%&O9<!%&O&SO1S<!%&OSSO1Q<!%&OJSfS!#:,%S!#:,=LO4Q<@!$/B5TO2S<BO1S<CfV!$/B1<BO2Q1@fVO1O3S<D!w/DC!#:?+!s~$E!#:?K<BQ<!$vr&<E!#6d+BQ<E!#:?$V!tX&!#:?+!&$?$<fQO4Q<D!#:<+LO2S<F!#:<-<F!#:<&X!#:<-X!#:<?;}!#:22!'zF+;~Q;!'z;-;!'z;/;~!#:#8[O2S<GO2S<H!sM$6Q;8Q!$-{$!#931_O2S<!%%y/<I!#937aO!#90~!#901<!$t9$Q3iQ64!#8o]<!&z`%66!#8^3d!#8^~!#8^7O!+<4$!#5h';O!+HZ&9J!#8S'!$g&2Q:^!w?+!sD$!#8XxK!#8X$JO2S<K!#8X%JO!%F-9!$i/CQ1LfT!u'+!&9\8!#92NK!tQ-!%{$,L!#8fRofT!#4>'!vw$S<LO1S<M!$D?%<MfUO!$D>,<!~?$N!#Ez'!$D/4Q:nQ<MQ<N!#4+JLQ<L!#4+&LO2O<S<O!#G9+;y!$Bp3f!wZ$P!#:72PO1S<Q!#:7%R!#6-CPQ<Q!tE'Q!#:70IO4S<SQ<R!#::/T!#::'T!$BR/7!#:3-U!#:39T!#:3%TO1S<V!#:3RTO1Q<VQ:p!#9X9MO4S<WQ<U!#9[5UO2S<XO1S<YfW!#9[2XO2S<Z!#JL&3S<[!vVDY!#9^+!t%$\!#9^LXQ<\!w9'!$?g+!s=$!#9^$W!tX&!#9^+W!#9^%RO4S<]Q<[!#9a+MO2S<^O1S<_!#9d,^O1O2S<`!#xk?!#Lq,Q1Lf[!#GS'aO2S<b!#9p/<aO!#L|0!sK%cQ<a!#9{,<a!#Kg/c!#9{'S<d!#9~-Q1Lf!&~f%!sC$!vW$!#NP-]O2S<fO2S<g!tU1f!tU3!sK$hQ<f!tU/f!tU0h!tU-i!#;U/^!s;%j!tM+!#;=$k!#NV/_!#<D+Wf_!#NL,_!#<`/W!t4-l!#C2%`O2S<!'D{6bO2S<n!#EO%o!#<O&n!#<O7dO!#<O6S<p!'D~`!#wR&51Q5!#sH%!'D{>51!s8'LQ!#w}/!#t_-!#t31!#sv3!#t>&!#so$!'Cb-O!$?/r!'C6BgQ11Q7[O2S<q!$?:+40Q3jO3S<!$:;a<!$:;15>!#pbt5A!#p8F!uN,!#Sr$j!$:K$<s!$Ae-!#p2G!uf@!$<N$!'}~&!sras!#lA0!$;>Ny!#kj1!'A-j!s+$!'@~M4!$,v$!~k$t!#4H-tQ1I!#kz$!#IQ&f!+Y:%f1Q1?f4Q1Lf3!#5q&!#k5%9!sH,!#[7'O!#<g$!$:M%f6O2S<uQ2?f4f5!$:]?!'@yYH!#7`+g!#8w'!'Uu%!#7B%!'VQ'f8!tw$S<w!sA&!#6l$gO2O2f8!s1$Q1@fiO1f:f9f;fAfF!'AC/!#H/$!$qG:!#jIsQ:^Q<8Q<9!$7]+<MQ<M!#>f'<NQ<N!$7RD!#Cw$<O!s/+O<Q!#Ax$!#?}$!#=Q$<_Q!#=/A<bQ<dQ!#;\$<gQ<iQ!#:A$<kQ<lQ!#9G-<oQ!#8V6Q!#N#5!'l<-!#3=D!'kf'!|PAS<x!v,'1f0!$;z$1!s>$yf0f:O!'yf$!xC~!xC>!w@W!#?j$!#S$$!'\E0<!'2A+<HQ<!'28,Q<!'29/<H!#>G,{!#?U/\!s;%!+Pe+!#@v$}!#?U/]!#?9+9f]!#?U,]!#?U/9!t4-~Q;VQ!#?K-!#fK%S=0!#?A&2!#?A1!#?c%!#?:1=1!'s,;!#TiA!#86U!+69%!#7Y&S=2!#~_Y!'sH<4!$MO0!$#F\!%L''=2!#9S$!#9OKG!#8z,H!#hg%PO!$oX$1GQ4Xf!y_,1IQ1Lf!x&'!s>$HQ=3!$_u$!#7m?!'tu%e!$tE%EfefDfaO!'Oy$!#iM~!#iM-!#5AWzQ<{Q!{y%<}Q!{12=0Q!zQ2!#Gh&Q1Lfc!#9~&=!#Zl%!va%=4!#Gm6Q1Lfe!sW+!#fr%=6O2S=7!#]O/!+oQ&Q1Lfd!sW&!t,%!+jN'=5Q1!+jN,!st&O2Q=6O!+7>+2>!s@%Q2SQ2Tg02S4O!+h'$=8O3Q1GQ=7Q2?Q=!':n$O2g02SZS=9g02T6S=:!tV,f!tV/S=;eQ=;Q27Q!$cg%Q!+q$1hO2S=<!tr1<!si+K!s3'S==!t}2!sT$!tl'!vl&=!#=w$==!u[+9Q!tj'fi!tb+>eQ=>Q2MQ!+m/,!sq%2R!sY&!+%:&=?eQ=?f0Q39Q38f<!'=w$i2y1!$}[$yQ38Q3;!{?$yf=Q3=O1!#LK'Q!#BV1!#LK/A!#Kj&!$E]'iO3!$DZ3G!$Hc,!+ZK'!sc,!$Bq'!$H{'51!$E4%O3Q3NQ;dQ3VO!#Qq$=@!tJ&=@!#Lw=!$e5'7!#Lw14Q!$e04!sJ3!'il&7O2O4!#M@G!s=:!+K_SrO!+K_<6NO2O3Q!+KDP!#7f;;N!#JSE!uMj;MO3S=A!uP6;KO3Q3h!+Oje!#9ID=A!#MBf!$;m%t!sr34WO8!+Ota;M!t%$j!tuK!#Q[9BQ5A!sdE!+Py\sQ!'ii/3n!$<M-!$<QgB!#Ou/!#43=!+H{-5f2O2!#7$'f7O2!$cl$!#6k%1GQ4XQ2?!$$0'!sc07Q5FO2S=B!sg,8O2f3!sg/!#7C$B!#;1,!#O^2Q<uQ1GQ;o!+~N$=Q11f!#Dd$Q1GQ2Xf?O2Q<w!#P9=!#PQZ!+Id-!#P]%!#@-$q!#@-%v!,%I+qO2S=C!#:e%=!#;9+q!#=B'D!sC%1NQ1KQ!sQ'1Efq!s6$!sD%f9f;f<f=fPfkflfmOA!xS$!#K?/i2z2z!#K3$z!w2'!#>[,m!#<R-!vE$!#A+$Z!s+$!+Ge%!s+$\!s+$_!s+$`!s+$!+G7%!s+$b!s+$!%DA~!%DA$8Q<:!'Nd-?Q9J!$+i+!s@,i2{3Hj!'m^${!s+$u!s+-b!s2:!s8+012uQ!%DD%kQ6nO3Q!%X49Q9t!sF$!sZ$!%W/4u!sc%!%Vt5v!s]/0Q9rQ!%Fi,:>!s^%!|t&!%8s'?!s=%28Q:@!%@y&S=E!s7$BO!t&':C!sM$S=F!{z&=F!sH$E!%AT,UT!%F7C!+|J%!tS&=!+Ql$7!s+$6Q:H!sy$IO1g02V5Q1>Q32O1S=GfM!'Os$!#t]%:MO!#x#&:LO!$gJ,=GQ=!&+c+33Q33!#VkD=GQ33!#n2I32Q3!&27&32O2O<S=H!sh&=H!#sa-:1!#sW-:!{t$3S=I!%2pC!sS$!t0%!%U-$!#sO+CO4S=JQ=I!#sO/N!#sO&=K!#sO-9!$#Z%4@O2S=L!#sO8=!}n$2ffNO1S=M!#3D%!#sOKNO1Q=M!$-\INfN!$-\%N!$-\=GO4S=NQ=L!#t&5OO2S=OO1S=PfQ!#t&1=OO2Q1@fQO1O3S=!%}pC=P!#t#+!s~$R!#t#K=OQ=!$C~%Q=R!#8a&!s=%!#t#$Q!tX&!#t#+!&Wy$<fLO4S=SQ=Q!#t#+GO2S=TO1S=U!#N%&@Q=!%AC$=VQ2sfS!$-h-!%ED$=W!#Yk<XO2S=X!#Yk0!$lY+<ZQ<!$lN-<!$lN/<Z!#X]+=YQ:}Q!#YY'WO2S=Z!#YY/WO!#sK/!sI%[fW!#Yc,W!t+/=[!t+-\!s[&!t}$]Q!#Ym-!%Xa%S=!%H~$IQ:;!#r07\O!#r07=_!#`X5<xQ<yf0f8!#_2/!$,j~!$,j$4Q!}i%!{;%!xj%=UQ!xH,!x98=XQ!wE+=ZQ=\Q!vA/=^Q!uZ8!zu%!#\MU!#[V<!#chB!+mk/S=`!#Do'=`!#DaH!|z'GQ2WQ1H!#Qz$!yU%4XQ1Hf1f2!xP0!$3&,Q1Ef_f[O!+P9;!s+$!$3+s!s-$!#>%An0112o01!&Db$f0!z4&!sJ%oQ9Kg02Wbf!+hP$6Q9O!#?i,8x!s3,OBOBi2|3sfE!s7$|OB!s-Ii2}2W!u;%}!s+/i2~2C!v=%~i305chunkpB2130i312RD!s2$1i322HW!s2$2i332A!s}$33i343HalpB0134i352Hj!s2$5i362Hk!s2$!+ny$!#66$!+n/$2i372IH!sD$!#>B$3O3Q1l!'h]$3o").
Qed.

  Lemma strlen_wentry : forall (j : Z) (a1 a3 a4 a5 a6 : word),
    (0 <= j <= len)%Z -> ((A + j) mod 8 = 0)%Z ->
    evt psegs POST (ST 0x2c054 a1 (Z_to_bv 64 (A + j)) a3 a4 a5 a6).
  Proof.
    intros j a1 a3 a4 a5 a6 Hj Hal. pose proof A_bound as AB.
    do 6 zstep.
    replace (A + j + -9)%Z with (A + j - 9)%Z by lia.
    replace (A + j + -8)%Z with (A + j - 8)%Z by lia.
    apply (strlen_words (Z.to_nat (len - j)) j); lia.
  Qed.

  Lemma strlen_head : forall (k : nat) (i : Z) (a3 a4 a5 a6 : word),
    (Z.to_nat (len - i) = k) -> (0 <= i < len)%Z ->
    evt psegs POST (ST 0x2c034 (Z_to_bv 64 (A + i)) (Z_to_bv 64 (A + i + 1)) a3 a4 a5 a6).
  Proof.
    induction k as [|k IH]; intros i a3 a4 a5 a6 Hk Hi; pose proof A_bound as AB; [lia|].
    do 3 zstep. if_cases Kal; zify_cond Kal.
    - replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
      apply strlen_wentry; [lia|]. revert Kal. zb_masks. intros Kal. Z.div_mod_to_equations; lia.
    - destruct (Z.eq_dec (i + 1) len) as [E|NE].
      + pose proof (u8ro_read psegs m A full len _ _ STR full_nth_len ltac:(lia) eq_refl) as RD.
        do 4 zstep. if_false. do 3 zstep.
        replace (A + i + 1 - A)%Z with len by lia. finish.
      + destruct (full_nth_lt (i + 1) ltac:(lia)) as (b & Hn & Hb).
        pose proof (u8ro_read psegs m A full (i + 1) b _ STR Hn ltac:(lia) eq_refl) as RD.
        replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        do 4 zstep. if_cases K; zify_cond K. 2:{ exfalso. exact (Hb K). }
        replace (A + i + 1)%Z with (A + (i + 1))%Z by lia.
        apply (IH (i + 1)%Z); lia.
  Qed.
End Proofs.

Lemma strlen_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte),
  bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  mem_inv psegs m ->
  evt psegs (strlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 str slack m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c018) fc None m (seg_rom psegs)).
Proof.
  intros until slack. intros STR NONUL PAD MI.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  do 3 zstep. if_cases Kal; zify_cond Kal.
  -
    eapply evt_eq.
    2:{ eapply (strlen_wentry _ _ _ _ _ _ _ _ _ a0) with (j := 0%Z); try eassumption; try lia.
        revert Kal. zb_masks. intros Kal. rewrite Z.add_0_r. exact Kal. }
    unfold mkR. rewrite Z_to_bv_plus0. reflexivity.
  - destruct str as [|c str'] eqn:Es.
    +
      pose proof (u8ro_read psegs m (bv_unsigned a0) _ 0 _ a0 STR eq_refl ltac:(lia) ltac:(symmetry; apply Z_to_bv_plus0)) as RD.
      do 2 zstep. if_true. do 2 zstep.
      replace (bv_unsigned a0 - bv_unsigned a0)%Z with 0%Z by lia. finish.
    + assert (Hc : bv_unsigned c <> 0%Z).
      { intros Hc. apply NONUL. left. apply bv_eq. rewrite Hc. reflexivity. }
      pose proof (u8ro_read psegs m (bv_unsigned a0) _ 0 _ a0 STR eq_refl ltac:(lia) ltac:(symmetry; apply Z_to_bv_plus0)) as RD.
      do 2 zstep. if_cases K; zify_cond K. { exfalso. exact (Hc K). }
      do 2 zstep.
      eapply evt_eq.
      2:{ eapply (strlen_head _ _ _ _ _ _ _ _ _ a0) with (i := 0%Z) (k := length (c :: str')); try eassumption; cbn [length]; lia. }
      unfold mkR. rewrite Z.add_0_r, Z_to_bv_lit_self. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzio: memrchr and strrchr                                                 *)
(* ------------------------------------------------------------------------- *)

Definition memrchr_entry := 0x2c128%Z.
Definition strrchr_entry := 0x2c0ec%Z.

(** [r] is what memrchr(P0, c, |bs|) returns: NULL when [c] is not in [bs], else the last place it is. *)
Definition memrchr_res (P0 : Z) (bs : list byte) (c : byte) (r : word) : Prop :=
  (r = Z_to_bv 64 0 /\ ~ In c bs)
  \/ (exists k, (k < length bs)%nat /\ r = Z_to_bv 64 (P0 + Z.of_nat k) /\ nth_error bs k = Some c
              /\ forall j, (k < j < length bs)%nat -> nth_error bs j <> Some c).

Definition memrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P0 : Z) (bs : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ memrchr_res P0 bs c r.

Section Memrchr.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte).
  Hypothesis MI : mem_inv psegs m.
  Hypothesis SRC : bytes_at psegs m P0 bs.
  Hypothesis LEN : (Z.of_nat (length bs) < 2^63)%Z.
  Let MU : munch [] m m := munch_refl [] m.
  Let WM : wmono psegs m m := wmono_refl psegs m.

  Notation POST := (memrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m).
  Notation ST pc x10 x11 x12 x13 x14 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom psegs)).

  Lemma memrchr_loop : forall (k : nat) (x10 x14 : word),
    (k <= length bs)%nat ->
    (forall j, (k <= j < length bs)%nat -> nth_error bs j <> Some c) ->
    evt psegs POST (ST 0x2c134 x10 (Z_to_bv 64 (bv_unsigned c)) (Z_to_bv 64 (P0 + Z.of_nat k))
                      (Z_to_bv 64 (- Z.of_nat k)) x14).
  Proof.
    pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    induction k as [|k IH]; intros x10 x14 Hk Hinv.
    - do 1 zstep. if_true. do 2 zstep. finish. left. split; [reflexivity|].
      intros Hin. apply In_nth_error in Hin as [j Hj]. apply (Hinv j); [|exact Hj].
      split; [lia|]. apply nth_error_Some. congruence.
    - destruct (nth_error bs k) as [b|] eqn:Hb; [|apply nth_error_None in Hb; lia].
      pose proof (u8ro_read psegs m P0 bs (Z.of_nat k) b _ SRC ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia) eq_refl) as RD.
      do 1 zstep. if_cases Kz; zify_cond Kz.
      { exfalso. assert (Hx : (0 < Z.of_nat (Datatypes.S k) < 18446744073709551616)%Z) by lia.
        rewrite Z.mod_opp_l_nz in Kz by (rewrite ?Z.mod_small by lia; lia). rewrite Z.mod_small in Kz by lia. lia. }
      do 4 zstep.
      replace (P0 + Z.of_nat (Datatypes.S k) + -1)%Z with (P0 + Z.of_nat k)%Z by lia.
      replace (- Z.of_nat (Datatypes.S k) + 1)%Z with (- Z.of_nat k)%Z by lia.
      zstep. if_cases Kc; zify_cond Kc.
      + apply IH; [lia|]. intros j Hj. destruct (Nat.eq_dec j k) as [->|Hne]; [|apply Hinv; lia].
        rewrite Hb. intros E. injection E as E. apply Kc. rewrite E. reflexivity.
      + zstep. finish. right. exists k. split; [lia|]. split; [reflexivity|].
        split; [rewrite Hb; f_equal; apply bv_eq; exact Kc|]. intros j Hj. apply Hinv. lia.
  Qed.

  (** From the entry: a1's low byte is the character, a2 the count. *)
  Lemma memrchr_spec_sec : forall (x10 x11 x13 x14 : word),
    x10 = Z_to_bv 64 P0 -> Z.land (bv_unsigned x11) 255 = bv_unsigned c ->
    evt psegs POST (ST 0x2c128 x10 x11 (Z_to_bv 64 (Z.of_nat (length bs))) x13 x14).
  Proof.
    intros x10 x11 x13 x14 -> Hc. pose proof (bytes_at_bound _ _ _ _ SRC) as AB.
    do 3 zstep. rewrite Hc. replace (0 - Z.of_nat (length bs))%Z with (- Z.of_nat (length bs))%Z by lia.
    apply memrchr_loop; [lia|]. intros j Hj. lia.
  Qed.
End Memrchr.

Lemma memrchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (P0 : Z) (bs : list byte) (c : byte),
  mem_inv psegs m -> bytes_at psegs m P0 bs -> (Z.of_nat (length bs) < 2^63)%Z ->
  bv_unsigned a0 = P0 -> Z.land (bv_unsigned a1) 255 = bv_unsigned c -> bv_unsigned a2 = Z.of_nat (length bs) ->
  evt psegs (memrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P0 bs c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c128) fc None m (seg_rom psegs)).
Proof.
  intros until c. intros MI SRC LEN H0 Hc H2.
  rewrite <- (Z_to_bv_lit_self a2), H2.
  exact (memrchr_spec_sec ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m P0 bs c
           MI SRC LEN a0 a1 a3 a4 ltac:(rewrite <- H0; symmetry; apply Z_to_bv_lit_self) Hc).
Qed.

(** strrchr(s, c) = memrchr(s, c, strlen(s) + 1), so a NUL [c] finds the terminator. *)
Definition strrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo P0 : Z) (str : list byte) (c : byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ memrchr_res P0 (str ++ [Z_to_bv 8 0]) c r.

Lemma strrchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte) (c : byte) (lo : Z),
  stk psegs m lo (bv_unsigned sp) ->
  bytes_at psegs m (bv_unsigned a0) (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (bv_unsigned a0 + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  (Z.of_nat (length str) < 2^62)%Z ->
  Z.land (bv_unsigned a1) 255 = bv_unsigned c ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (bv_unsigned a0 + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 32
   \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  mem_inv psegs m ->
  evt psegs (strrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (bv_unsigned a0) str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2c0ec) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST STR NONUL PAD SMALL Hc LO SEP MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  carve_frame 32%nat ST.
  do 7 step.
  call strlen_spec; [eassumption | exact NONUL | exact PAD | assumption | ].
  do 7 step. release_frame FR ST (bv_unsigned sp). step.
  lazymatch type of POST with bytes_at ?sg ?mm ?A _ =>
    assert (B1 : bytes_at sg mm A (str ++ [Z_to_bv 8 0]));
    [ refine (proj1 (proj1 (bytes_at_app sg mm A (str ++ [Z_to_bv 8 0]) slack) _)); rewrite <- app_assoc; exact POST | ]
  end.
  call memrchr_spec; [assumption | exact B1 | rewrite length_app; cbn [length]; lia | reflexivity | exact Hc
                     | rewrite length_app; cbn [length]; repeat rewrite unsigned_lit by lia; lia | ].
  finish.
Qed.
