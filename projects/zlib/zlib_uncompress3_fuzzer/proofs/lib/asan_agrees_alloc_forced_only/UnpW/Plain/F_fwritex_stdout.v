(* reloc-zl14c b0762e5c2396985c0f1681f2d2b9920e *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_stdout () := KReplay.lz_vm "#$MLI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u_25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!s}83and!s~>2le!ul>Z01!s`>tC!t?8notC4!s[&5Lists4List2In!t8@!vYH1!tA,!t%%7ListDef5skipn!v]=to!v]$99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Exec3evtC:!t,s4UnpW5Plain4PImg5psegsC;!t6~@F_fwritex_stdout4Scan7scan_stK!}Z@1!xg+9micromega;ZifyClasses7rew_iff!sMB5mkrel!yt88iff_refl!siEappK!|w;!{==>pow_pos_nonneg!}#=pow!}#84True!}$>:pow!t'&!vk<4list02I!uZ5:ZM!ue,!t#$!xn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!~Y@3!t6K2!z=A2!u{N1!wCB1I!sFA!w776VarMap1t!uH8!sD,!xG7!sD,!t$75Tauto8GFormula08I!vPC7!sQ'0C!su;5eK!#;|/!u^3uni!t\?4kind01!t|F4K!t|L1!y`>5PExpr!sI8!st13Op2!spG4!sIE!z0=!v=%!y]=6option!zS8!v?35!sJF3!umI5!x]<8B!sq&!sH6!|4-CZ!sT$Checker_sou!y:?bool!#Ao-!sF81!t@A=!t@0!sR6!|&&4find!#=Yx3Mem>bytes_at_bou!t7w6Common<F_fmt_fp_lib2zb!#9Y<add!#Fs;6length!#;k76eq_ind!#?u~!#>e49zb_!tb>8!tb%_rI!|?C0!|aD!#D4;6firstnC!#Ia?7Z_to_bv!xOu4Spec6Prelim4znthC3!tW%7tactics<f_equal_help!u;;3map!y&<8ltb_spec!ve<8BoolSpec!#?j=3ltb!tM<nth!s_34Znat5Nat2Z8inj_succ!sJ>9i!#Au'!xy79False!z`$!sE77!vC&!sC23Nat3sub!#Jz6<!z7%_!#I{@3max!t@9iff_sym!uI>7inj!#F8E6mkapp2!so+5!sn$8PeanoNa!u:,!t7=;!v~%b_!t{$!t;48ZifyInst@!#Ow$_!#LG$_eq!yI=max!yI7!#G4%or!#@ZA!#=xF6!#:;H3!#<_D!#R{85!yI$!{8-!vw7!#6,4!s=,!yJ59n!yG4!s{67add_0_r!sh7:!#3t$_map!t/8!t'$!sD%ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!#;?|2wa!t'}=!#<D'rea!#?/25!w1$2le!#E|7!|g/;!#PH%_rev!|L>6inj_le!~#C!y@5!y}&proj!#Ip,!#9T1Forall!tz-!x\-=!sC%_f!s,$!sH76nth_InC!uy9t!uLDt!#=f~!#=f4=split_at_znth!#;s~im7z!#>x7!#OE,app!#Bo{8PropExec5v!y0%!#>|>;bv_unsigne!#Eby4StepF!t2'_!#@<%_add_r!t@~D!t@7!#4h:5Riscv3Sem5alu64K!sN@5Instr5aluop01!x6~!x6&7alu!u4$!vLx8!wf$ast;sf_evt_step!t9y5Frame3mkR!vS~!vS'seg_romK!#jFC1!|0AD!yV'obligation_1!y7Hinstr0:!vjy6MState2MS!tZA7Prelude4tree02!sSO1!#>#Y:fetch_word!#SPA2!t0Z8is_ecall!#Tx<prod00I!wnM!#UL=!sr$1!#3C@7DecodeC:d!s-$_any!}f~Fast8sf_congTK!vcY>machine_result01I!#C^Y!sn'state00!~:~!~:&6v_addi!}nA9bv_!#:v%!{ZIzext!syA:bv_extract!#g#=N!|GM6BvBase@le!#G;$_to!|E$!#F>|3zxb!t+}Azext!vA'!uI$!#=x}@!#7?&lit_self!#PA;!#Ld+!xL?6!#>bF!yD+sext!{P~!{P&9b_add!t:y!#3S/<sf_load_goal!#:|M6!sRHmsize!#Aav!u:0?sf_install!uB$I!#CtC4core00K!sOJ1!y2I9bvmap_se!w{~!w{$7s!#y3$!wvN5!sRG;branch_cond!ukK6bv_eqb!#;:~!#;:,1!{u~!{u'!u{&pc!#_h<!ug|7ZBridgeBinr64!#N`'_lit!t?~dge6zr_lit!#]oD7!v4<6eqb_eq!#R[+7!#XC%9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!$/m$!v0u4Spec5Stdio=after_last_nl!uK?@reflexive_proper!sS?:respectfu!sz@I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!vzE<eq_R!sU=!t4,?eq!u_&!t`3!#c3+mi!#i6>in!#^eA3inj!#g\>7Inj_Z_Z!#dv?!tR6!#_#2!tu?8min_spec!#^e7!#kp%!#q_%!#]h~!#]h3C!zX0_found!#A9<eqb_neq!#8yM8!#b278eq_!}t$!#A3~!#A3$8!#XF%i!#:RS2!#_`;4neg!#q&+4Bool!s'$=negb_true_iff!#m9E7!|%?Bsubr!|e&!~k4!vk-3iff!sn5>!sn+_Prop@not_iff!#5v6Program6Basics4flip!sD=imp!#3s?F!u+/!#4NH@!sY1f!sS@5flip2!#5E?iff_flip!#8_$!t'-!s\?N!#4]'_partial_app!#9ENiff!#5J-!~F58!#p&%!#qh?8sub_diag!sh7A!#pM$!sn&comm!#ps=app!zb6>!zb$f!#yd$ff!#3t~!#3t4F!#3t0app_non!#m079!sC$il_l!#3&{:Stdio_pure=!#AS-8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof.
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.

Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof. reflexivity. Qed.

Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof.
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; lia|]. apply IH. intros H; apply NI; left; exact H.
Qed.

Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof.
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof.
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. lia. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.

(* [comment removed for export] *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import F_syscalls F_printf_iface F_stdio_write F_fwritex_gen F_stdout_write StdioFiles Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof. intros. unfold zb. rewrite skipn_map. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.

(* [comment removed for export] *)
Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
  Variables (wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at psegs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.

  Definition scan_st (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b27c) fc None m (seg_rom psegs).
  (* [comment removed for export] *)
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evt psegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 l) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b294) fc None m (seg_rom psegs)).
  (* [comment removed for export] *)
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evt psegs POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + l))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b2b8) fc None m (seg_rom psegs)).

  Lemma scan_loop : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evt psegs POST (scan_st k a3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_fwritex_stdout ()) [] "#+m$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000OQ!s-$10S11g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17!s2%8O1S19O1S1:O1S1;g003YS1<Q!t&$43S1=f2O!s2$SS1>p,1lf1O2S1?O3g0050S1@g005KS1Ag005gS1Bf2O2S1Cg006ES1Df2p,1lO!s;$Eg006aS1Fg007:S1G!t6%7QS1H!tv%7oS1I!u+$!t|&JO1S1KO1S1Lg008TS1M!s[%92S1NQ!tb&3O2O1p,2bsO3O3O1S1Og009RS1Pg00;1S1Qp,4POSTg00<YS1Rf4!s[$3S1SpB1000!s+/i202a3pB1120i211k!s1$1S1Ti221npB0122Q11Q1;Q!vK$Q1=g00>TS1UO1Q1?O3Q1EQ!tS$?3S1V!sL+Q!sG%!u+%4O2S1WO3!sD'BQ1WO3S1Xg00?ZS1Y!s<$1!sE%O1Q11f0i231x!tO$3!s>-!v1%@?!s9%f1f0O3S1ZO1i241y!sU$4!s[%S1[!tU,1f0!sq'B!xT$@]S1\Q10!tG'!u%%=!sP0!s1-0g00ABS1]!sP%f0O1O2!t6'^Q1U!uJ$!sD%BO2S1_O<Q1W!s%$!s<%WO2O<f2O4Q!ul$A\S1`Q!x{$!xp+a!s6'I!s%-!sB&b!s,%cO1S1dO1S1eO2S1fQ1D!tH$aO2S1gQ1A!s4$eO2!s?%g00BDS1hQ1a!s<$S1iO2!xn/S1j!s['!si$kg00BaS1lg00C=S1m!s`%f1O3pB0!yG$52Ha!up$5S1nQ1kQ1l!si'!t'/!sF$op-0p-0!w~+CaS1pg00DAS1qg00DmS1rg00EYS1s!sI%FBS1t!s1&k!s-%GLS1u!v$%2S1vg00GjS1w!sC%HSS1x!xT$O2S1yO3S1zQ!sC$Q1UO2S1{O3S1|g00I2S1}O2g00I^S1~Q1qO1O3S20g00J>S21!s8$g00J^S!{[$g00K<S!xx%1O2S24f2Q!s5%2O2S25O4S26g00KZS27!z`$g00L8S28g00L\S29!s;'MGS2:g00MfS2;Q2;g00NFS2<g00NfS2=Q!sQ&Q2:Q!sG$Q!sB$OJS2>!tX%P5S2?!yv+2@g00PXS2Ag00Q?S2B!sL%QbS2C!sL$!ym&2S2DQ!s9&I!s9+EO3S2FO4g00RES2GO7g00ReS2HQ2;O1Q28!t_:SGS2I!sB;kS2J!sB7f4O6S2KQ!u]9Q!uX$Q2Eg00TOS2LQ2DO4Q2GO7O7Q!t`+!t$95O6S2MO8S2NO8g00U6!sM,<O2S2Og00UXf0f2Q1]g00VJS2Pg00VjS2QO2Q1<Q!s6$WJf0f2O2Q2QO3dg00X6!w3%f1O3O4S2Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!|9$9i2:4__x!#39$:i2;4__p!sB%;i2<4__p!sB%<!|@/!#6,,>f0!zB%SO3Q1@f3Q1Df2f1O2O2f5!~'&2T!}5-9!s+$:!s+$;!s+$<f0Q1PQ!#8p'Q1Rf8f7O2O3!}x%f8O2f8!#9^$f5O6i2=7__arith!uK$=i2>7__sat12!s7$>i2?!s7&3!s7$?i2@3Hn0!s3$@i2A2NI!uN$Ai2B2Hk!s2$Bi2C2H!#9S$C!s+$!#6f$1Q10Q1T!ui$!#9e+Q1xf3O1!#9d2XU!u?$1mp,1Sg00Z>S2U!#;_$1p,3SRCO5Q1@!uO%p,1SO2S2VQ1Ag00[gS2Wp,1S!#:l$\DS2XQ12Q13Q17O1S2YO1S2ZQ!sw+O2S2[O1O2Q!#6J%HQ19O1S2\O2S2]O2O2g00\dS2^Q10Q2[!u@$@Q!t?$Q!t:+!#9,$Q!sW%!ui$2f0Q2XQ1!#=i%2S2_g00]@S2`!tI'6!so6Q2_O1S2a!ss+g00_8S2bg00_VS2cQ21Q2ZO1S2dO1S2eg00`8S2fQ2dg00`ZS2gQ2ZQ!#68%Q1M!s4$NQ1>!#=I%!uY$!#34%hf6O2S2iO1S2j!v3-3O3S2kO2Q2e!|V$ef0Q!t1$Q1pQ2Zg00a9S2lQ2Yg00a_S2m!s`$Q1>Q2hf7O2S2nO2O2Q1~!t{&oO3S2pO2O3i2D1o!vA$Dg00cBS2qQ2dQ2e!t0%O1S2rQ2rQ2k!t;%Q!t6$Q!t1'2i!t#$!sw%sQ1]!sc%!|,%Q2rO2Q2b!v'%c_S2tQ11!ux$1!sn%f0O2i2E1z!tP$ES2uQ1M!sD$j!#BZ%S2vO4S2w!ud$<!t+$!vp/f0O3Q2pO3i2F1l!sl$F!t@%Q!t;+2uQ2g!{J$!wL&2v!#3q$x!s{+f0!sk$!sf%g00d;S2yQ2iQ1B!xb$d]S2zQ1D!s9'!#<w%2i!sD$eAS2{!sA'O3Q2{Q2n!sN%2PQ!s_%!wR%8O2S2|!#9Q%}!sl'|O2S2~!uU'!u,<!v8%!yS%2hf:O2S30O1S3!#E~&S32O3O4!wo1PQ11f1!#@2$e^S33Q11Q!sY&Q1BO4n010!s#$20000!x;&O3f1!u,,9O2S34!up&!#EQ-xf<O1O1S35!#EX&!td$6!#EX'2WQ1=f<O1!{N,Q36O3S37Q!#Ed7!#Cr$!s9,[Q35!#D[0Q2Wf0!|E-38!sA%S39!t:&O1S3:O1Q!#EON^!uC&Q3:!s^'!sa+x!sa&39g00f:S3;f<!uM+!#F$&<O1O2O<O<Q36Q36!s?&36O2O<f8O4S3<Q37g00f^S3=f=O1!#CT&!s3$O2S3>Q3!#3x%3?!y2'aO2S3@Q1fQ1jQ1nQ1oQ1`Q1aQ2\O2S3AQ!#Ed'2\!#Ed&Q2]!#ET13B!#Do&m!sb%!#E?+!uw$5S3C!#E9/!sh0!sF$D!#;w0!#C]$Q!#CS%Q26Q!#Bx%!#@b9!#?{AB!s+-DQ!#B_%!xQ,EO3Q2EO3S3FQ2LQ2@!#@G%!#@E+NO8Q2OQ2R!#>u$!#>i$!#>`$!uX$9!s+$:!s+$;!s+$!#>@1!{R$1>!yq/f!tJ$G!~$&!#>2E!}wQBO2S3H!#Pt-!}q1!tE%!}C$!#>u%BO2fB!|u$8f?O!u[%=!#>_$!#>T&G!#>e%4!s7$Gi2H!s7&5!s7$Hi2I5cstr!#>x$Ii2J4cstr!s4$J!#?4&K1H!vA$Kf0!ze+34O2S3IQ32!xc$!}S$]!s1'f0!#Ci%!s@'!u`1;O2S3JO1S3K!uc&!#7^$!~\'!s]:=O2S3LO1S3M!#58'N!s`$!w0B!#Dz$!vk0!#5N$!t%+>O2S3OO1S3P!#5`+!w5+i2L1E!xE$Lf!to?<O2S3QO1S3R!to&!|#$1O1O3g00gC!y%E!sU'!t}8!un&!tk1g00gb!t`,!#@f%O1Q3N!su'f0O6Q1<!sC+Q3NO2!s1&!t@'2S3SO3Q!#B#%!sA%!uT$!v0&O3O2Q1!{;$10f0Q3S!#;f%2f0g00h?S3TQ2_Q3PO2S3Ug00hV!se1!tQ'3U!sc$!#90&0Q!s_%!vd+?O2S3VO1S3WO2S3XQ1U!#96&g00i7S3Y!#Hi$Q2aQ!s2%3VO2S3Z!#@c$BO3S3[Q1Y!#7Y&<Q1!zv$=!#9=+0!#VY$iT!#:6%1=f!s>$!#DY$!t<%0!#X4$g00j!#X?$2!uh&!#X7&3\Q3!vG%1!tV&1>!sO&2i2M1m!sN$M!vD%S3]Q2a!sQ+f0!#Wn'3^Q!ue%_O2g00jTS3`!#9g&!#:M+g00k:S3a!#:U&=Q3]g00kZS3bQ2_!t&$]!ym$aO2S3cQ3WQ3_Q1\!se$!sn+N!#;+/=Q3^g00lAS3dQ3VQ3V!#:F&VO2O<OB!#YX&_O<f0O4Q3[!#>/2B!#<N$e!#>/&@O2S3f!#>/1BO!#>//fO3S3g!#>/Ke!s?/!#=l$!tD&hO!#=lUBO1Q3h!#=l=Q3;fB!u,+!#=g&B!#=g+fQ3f!vG'fO2O<f>O4Q3gQ3=fCO!#=_,C!uf%?Q3@g00lnS3i!zy'hfCO2S3j!xb$mPS3kQ1@!#=F%3j!#6=$!yn+3jO2S3lQ3j!}=%@Q1AQ3j!#B`%!sO%l!{`$!{i$!|/,hfDO2S3mO2!sJ$!tL+af0O2S3nO2Q!tG0n!tG3nO2S3oQ3n!tG/n!tG0o!tG7a!#S%$!vZ$!#@:,3AQ3BQ3CQ!#>~&!s%/!x3-!s%+pQ1qQ1rQ1s!s5$w!wq'!s%5U!y%%pO1S3qO1S3rO1S3sO1S3tO1S3uO2S3v!so03tO2S3w!s:1sO2S3x!s:1rO2S3y!s:1pO2S3zQ1t!s:$vQ1{O3S3!s'$|O3!s$%Q1}O2!u;3!tS+3wQ!sQ%!sM8!t#+3vO3S3}!s[,!tU0qO2S3~!so&!t@;!sc43~!sl'yQ3{!t}2!#`1&!s;&!#CZ'!x<$!#`0&mjS40!#9T$!#`'&5O2S41O4f!sR+!s=$4O2S42f3!s5&6O2S43O4O4!#DQAg00nHS44!#DV8!#^L7!#]E:8O6S45!#EJA!#`;$JO2S46Q2A!#EU&!s=%!uR$7!s4'bO2S48O3S49!#^q,I!#FgT49g00nlS4:!#FC-!u;99O6S4;!#`+0!#H&8!vRh:O6S4!u5C8Q2AQ3F!u{E!t29;O6S4=!t2G!v<+!uvG!xVA@Q4:Q!#f++!#lZ'4>O2S4?!t6&S4@!t5_g00oSS4A!u8$?Q3EO3S4B!u@$F!#Ks3!u<V!za&!v4'S4C!suDI!vJ\E!t4+D!x8;<O6!uHb3E!t:$D!v<h7!v<$!sr'S4E!#iGB=O6O8!s$1!#PNFi2N4__x!#DF$Ni2O4__x!#DN$Oi2P4__x5!s4$Pi2Q4__x6!s4$Q!s+$!#Q-%i2R4__p!sj%Ri2S4__p!sj%Si2T4__p!sj%Ti2U4__p!sj%U!#</G3kQ1@f!#HI$1f3!#iG$5O2S4F!#=h,4FQ1BO2f7!#=\$!sZ$9!sZ&6!#Rg%2!#T/,4Gf3O2S4HO3S4I!sm$f:!sV,BO3S4J!#>>$AQ1B!#8B$K!#DA'f7!#D<,1>f4!t`%LO3S4M!sm&7!sm$!#gp'f7O2f?!sw&!sb%f7!#?j&f7f8O3fC!#|V4!s+D!#Tj0N!s+$O!s+$P!s+$Q!#U&-!s+$R!s+$S!s+$T!s+$Uf0g0106S4NQ1DfL!$#u$!tx$>Q2hfLO2S4O!#Aj%DQ1BQ4O!u1+5!u^&D!#Ap+!wL$f7Q1=fNO1f5!sx%Q2af6f8f:f;f<fIp,2L1p,3LENOD!#UP,G!#U-&V!#U?%!zz%Vi2W!s7&!{,%Wi2X3z!#mU%Xi2Y3H!s3&Yi2Z3z!#n$%Zi2[3H!s3&[!#U{$!#Us0\2E!#V;$\!s+$L!s+%!#LL%L!x_$1!|~%!#S?<@O2S4P!#XI'Q1pQ!$#K&O3Q!#hQ%d!#Rp-f2O2S4Q!#@z$!#U+:AO2S4RO1S4S!#S?+S4TO2S4UO2!#T66U!#V&%2o!tE$Z!tH%!#^u%4V!t<%O1S4WQ4WQ4QQ4UQ1]Q2ZQ4V!#i\%4WO2Q2q!t%'lQ2YO1S4XQ4Xf2Q4T!#Nf&Z!sV'XO2!#S~$g010SS4YQ4SQ1UO!#Sv'1f3!uQ%f0!#UW,!#T,%!sa$1!uq'U!vy&!uh&O3S4Z!sU$!sD$!sr%f0!sb&EQ2!#V8,!w:$2f1O3S4[!w{/!tN,Q1Uf0!tL/F!#Lu&!tL'4[!#WD&4Zf0O6!s@%g0113S4\!uO'!u<,g011J!u#-!#Q#$O5O6Q4Sg011hQ4SO1!#7D$!#mf&oO2O8Q!#YBB4[!#Y=,4U!#X}%e!zV%i2]4rest!s4$]i2^1c!s1$^!#To$n10112F0102012112E12Ff0O1!{D%i2_2l!{\%_!s]$Kf0O1i2`1bn200212`000010211000!s'$i2a2b!sZ%a!s+$`!u8'xQ2sO3e!#o00Q2wO3g!|Q+!uV$!#no,5O6!#sD%2j!uz/!xd%4!sa%k!v9-!#pO%!s^$!tE%k!tE%O8g013IS4]!#x#%g014NS4^!#uM&2iO2O!vu+O4S4_g015k!#xV,!#tK+Q2i!sP'!#x\$!#V-28!#BJ$`!#V-&6O2S4a!#V-18!#V-/4aO3S4b!#V-J4`Q!#V-3!tD&c!#V-V8O1Q4c!#V-A8!u,+!#V-&8!#V-'4aQ4!#Z<&4aO2O<f4O4S4dQ4bQ3=f9!#V1-9!#<O$e!#V4$!#SC=!tV'!#k@2!#N8$5f1Q!#N^%O4S4f!#kUC!#DL9!$+lBDQ2LQ47!#BG'g!#C@-!#E1E!#lW,47Q!#lG$DO3S4h!sy+i!#l9O!v7,@f2Q1D!~-%S4j!#?s&!#@]%!yw-!#9B$k!#oH/!#l@/f0!#?k%>O2f!zu%;O!#jp$!#k5/!s+$!#<o%!s+$!#;q/Q2bQ10Q2_!#88$7SS4lQ4\Q1NQ2n!|o-2!#aR'2g017mS4mQ!sP%2j!sK,S4nQ2_!uK%2W!#Yp%2iO2S4o!#C0-pQ2aO2!#d<+4l!zv$Ag018XQ4nQ4pQ!#bN6Q4Y!#bI+2Wg019:Q2jQ4o!#b2EQ3dQ2i!~j$!#;2$iO2O<!#4n'!tm&!|:'!t{,qOB!#cR%3cO<Q!|00!{y+!#]\$34!#]R24O!#]R14O2S4rQ34!#]R-4!#]R-4r!#]R230O!#]KG!vF,!s%&!#Yh1!#\/&!#[|'!#Yh'3zQ1|O3S4sO3O3S4t!#ZS:xQ4s!#Z25S4u!#Z16Q42f2Q!#Yu&3Q11!#Hq$vO4S4w!~]C!#V0g7O6!#NUG!#x'-E!#Ry%x!#T@&6O2S4yO3S4z!#VTC!#ZqB!t>&!#S'+{O7S4|O7S4}!#Y:C!#UU_Q!#UB%!u['4y!#E+$!tT$~!#TY|4y!t4'50Q4;O7S51!#X|`D!u>$!#UX'52!#8,H!#XH%!#7y$S53!#U2/!#SjP!s+$N!s+$O!s+$P!#89%B012<!s+$R!}N<!#R&$5!#FE%0Q4H!~k&!#Rr'0!#Qf$54O2S55O2S56!#8<%!s3$7!#@#'f6!#4Y,58Q4LO3S59Q1@Q4Kf:O2S5!#Rb&5f6O3S5;!#7C$f5!#9b,6!$&i0!#QKW!#QE/f0Q1Df@!#Q'+4P!#Py/PO2!#n}%!sK%Q2af5f6f8f9f=!#PO%=!#:j,!#:d4V!s+$Z!s+$!#Oi5O4Q2[Q!$;?,O9!#E;%eQ4_!$9P%2sO2O3g019]S5<g01:8!wk'!#U8&0O2S5=Q1D!$&R%!$Ur$9O1O1O1S5>O2O2S5?!x_$^S5@!#LO&5!z%$1G!#M6+O3Q5@f1O1!vp-3S5B!#N/%5BQ5A!s2%g01:YQ11Q!su+p,3BYTO4Q5BQ2yQ!$6\%Q2zQ2}Q2~Q2{!s:'!$7@$!#9G&!$7@'30Q!$7y,!#9F$!uY&!$6<,!#}h&R!#QO,5C!$6:0S5D!x5%5DQ!uu%!$6C$3JQ!$696>!vF%E!#H$&<O2S5F!#H$1>!#H$/5FO3S5G!#H$J5E!#H$4!tD&H!#H$V>O1Q5H!#H$A>!u,+!#H$&>!#H$'5FQ5!#Q9&5FO2O<f:O4S5IQ5GQ3=f?!#H$-?!}o%J!#H$@!#Gw3!#Gl%!#<0+!#dv\!#lP+!sSB2L!$4b%5>O2S5K!#;P,!#6-8!yy,!~Y-!yJ&0!~;-!#F#G!wj$!$1b/JO2f4Q5Cg01;;!zv1Q4mg01;VS5LQ3R!#Ei%D!#B+&QO2S5M!#EY15L!xO$Dg01;nQ3RQ5M!#E&I3QQ3Q!#Vq&QO2O<!#D]-!xe0!xV+!#D]%V!#D]2V!#D4'3ZQ3V!#DR-V!#DR-3Z!#DR2!#6Q$!#DRT!#C?,!#BpE!#@0e!#?PD!#>\D!#>/K7Q!$UY-S5N!#=|~!#=|156Q57Q59Q5:Q5;Q1Df5!#<WzF!#f\2FO2S5!#f\/5O!#<a$HO1!sU%!#<a-C!#<ahO5!#P2%!}^$!#\c;!sU$!#\]'!#9}'!$N+&|O2S5P!#9[%P!#37%S5QeQ5Qg01<!$:k%34!#9b2;!#8D$R!#9b&9O2S5S!#9b1;!#9b0SO3S5T!#9bKR!#9b4!tD&U!#9bV;O1Q5U!#9bA;!u,+!#9b&;!#9b+SQ5S!#9b&SO2O<f7O4Q5TQ3!$I1%!#9_&<O!$1l'!#9\<!u0+!#O\1~Q1|!#O\%S5V!#O_+S5W!#[&7vO4S5X!#Z}Z!#:SE!#w7'!#Zz0!#JjVEQ2A!#[s+!sr,!#OD9i!#3xAhQ2L!#Ka+!#Ju$!#3qL!wI-!#EX&1O2S5YQ4!$6='f3f1!#t3,Q4H!|:%4Hf4O2!#3g3!#3U1f0Q2afA!|/$>!~U&5!~U-!#[|H1@Q3IQ1DQ34g01>LS5Z!$\f+O2O2e!},%!#kw%!s?$g01@2S5[!w<$!#j3$NQ34!#po1!~f+!#Y1$!#qI&2W!~O$!}o'!$Jo-3O3Q3<Q37Q!$Q%%3>!{NI!#B22!#bn,!yH@!#aO&2DO3!yS$!#Pe$hQ3E!#SW'!xaG!tV'!#4L$S!uZ$G!uZ-3!x+/f0!$M+$O2!wsU!#>q$6!t/$!$Oa,O3Q2b!tJ$WQ3J!#{D-1!x&3Q!w}/!$J#,!wx1Q!wx-f0!wj2!uj$Ef!$wm';O2S5\!$I<&!t;=K!t;:J!y5/5\!y$32bQ1;g01@OQ2lQ1:!#mO%!va%S5]O2S5^!sA&1>Q!$rr%!#Kf$_O2S5`O2S5a!$gc&;f0!sn+Q5]!sY/=O2S5bO2S5cO2S5d!ua&`S5e!tT%!s_/g01B7S5fQ1:Q!t1%g!#:}$hQ!sU7Q5_!sE%iQ5eQ1]Q1;Q5iO2Q5hg01BaQ5_Q5]O2O6!s\-!t'%^O2Q!t''jg01DSS5k!sy$g!sV$!uL$Q5jQ5iO3e!s5'a!s5%g01FCS5lg01FkS5mQ5^Q5`O3S5ng01GW!s6&!sn-nQ5iQ1;eO3g01IAS5o!$m2+g01Jlp,2ra!tt2p,2spO2!vi$9!zQ$2S5pp,2gpp,2t!s'$0p,2t1p,2t2!wu'H!%'01!${'04!s/17!#TZ$!s$<2S5q!t#%!y2'r!s5'4wposO2S5s!tH&!xU%t!tV'LO2S5uf<p,2a4p,2a5p,2a6p,2a7!sy+SO2S5v!sY'BO2S5w!s4%!yP%xQ5^p,2s6p,2s7p,2s8p,2s9p,3s10!s+$!ut$3p,2t4p,2t5p,2t6OOp,1F!v14I!v'44!s/1IQ4>O1S5y!uv%S5z!s,%{!v:5S5|O2S5}p,2fcQ2HQ1;O1S5~!#w7%LLS60Q1QO1g01N6S61Q13Q18O1S6!$0g$!tR2I!t[-!sA/4!s>1!sD+JO1S63!t^-64!tq465!s956g01NYS67Q62Q66O2O3S68g01OLQ5mQ!tv&!t+$9Q1HQ5yO1S6:Q67Q!s7%6!#5v&61!s8&1IQ1KO1O1!sK-4!sK363O1S6;!sI&6;O2O3O4S6<!sh$6O1S6=g01P8S6>g01QXS6?Q1;Q!s+@g01RE!w@%6@Q2fQ1;!xn%2Q6@O4!s8+a5!s83t2O2!sp'!s`,s7!sN&O4S6A!s=+gpO2S6B!tN1!s\&Q5w!sZ&S6C!s9't!t'63s11!sP+D!$G5$!t-&raO2S6E!u\7!tj,a7!u:0Q5r!u889!u8-F!ue,0O2S6G!u8:^!tf+H!s9'd!t'7t4!sO+IO4!u9$5~!wh=!u2-!wX1Q5q!u288!u2-J!tD,!wD$K!u2:x!t$2uO2S6L!u263!u2+M!wC,Q5!t'$N!u5>Q5v!t12s!xL90!u4+!tC,1!sQ,!ud4!zd54!w;8!zz'!v6%OO4O4!#547!#8E3!#4e$S6PO1S6QO1S6RO1S6S!~m+2S6T!#4n$!#4f$Q!#4a%O7Q1]Q2cQ12Q62O1S6UO1S6VQ2fQ6UQ68O2S6W!#HB$6Vg01S2S6XQ1QQ5}O2Q6WO3d!sh$Pg01T4S6YO2S6ZQ1!%+2$1TTS6[Q68O1Q6Y!sR'cg01UTS6\g01V4S6]Q1!tp$^O1S6_!tI$^g01V`S6`Q!sD$Q6<Q6=O4O2S6a!t\&_g01W@S6b!t,&aO3dg01X1S6cQ1;!#3:$YYS6dg01ZaS6eQ6>!xl7AQ!~O,!~6'!#AH3>O2S6fO2O2Q!~1&!}|,FQ!|~,!|e&f!}<$gQ!|L%S6h!|O6JQ!{Q;!#;^$>!t<%@O4Q6LQ!{2&6NQ!y/-!xC;O2i2b1!$5X$bQ5lQ!#@J%tO3Q5df0O5!$:d%!t;'O1S6iQ6i!$2w&3LO2S6jQ5c!#Sv&;!#kh%6iO2S6k!#Vt2?!z?%l!#FV&=O2S6m!#Vt1?!#Vt/6mO3S6n!#VtJ6l!#Vt4!tD&o!#VtV?O1Q6o!#VtA?!u,+!#Vt&?!#Vt'6mQ6m!s?&6mO2O<f;O4Q6nQ3=f@!#Vt-@!#VtO!#NO1!#V@-!#w}HF!#NO/!s='!#Nf$!#{<$!$vs$!%=W'6pQ2EO3!#NuO!#TX3!xV&f0Q4kO2Q2W!s3$f!$I~$!|V+2O2S6q!#O=2!#TC&fEp,1lp,1SO3!#OGR!$>u$1;Q4^Q6jO1S6rQ5d!#IK+!s5$!#Hj$Q2^!sO&!{U'OO2S6sO1S6tQ1;!%790!#3<]?!#U]$!#39%S6uQ6EQ!~kX?!~k>S6v!~nC!#NK%!#Ov'[hQ6tg01]QQ13Q14!#G4$6wO1S6xQ61Q6xQ1BQ67!s/%!#Dj$yO2S6zO2S6{!vC$<Q2c!#Bq%|Q2cQ2dQ6|Q!$?S'f0!$??+!uB%g01^9S6}Q2YQ1:g01^dS6~!s1%_MS70Q2Yg01_kS71f0O1O4O3S72O2S73Q5~i2c2bs!$CF$300021112c00!t'+`kS74Q!%3}03VO2S75O2S76O1S77O2S78!#QT'79!#UT%!#P>$6tO2S7!#W:$<Q!uM8!wW&0O2S7;!uX-!tq$!tk6!t;+E!#R7%6tQ79Q2^Q2e!s|3Q6sO2!vT/!%7l+!sP,!zu-VO2O1S7<!$CH,7=!t=&DQ1]!t116t!sN/>O2Q!%8i,!vU3OO!w>$?!$H&$2S7@f7!#~z'7@Q7>!|V%!%8M&!sl&76!%80$7AO!%9{&!vd-f0!vE<!{S%!x,44PO2S7BO2O1O2S7C!uS+!vj%77!zH&6|Q6gQ!sF+`Q1]Q6|Q78O2Q!z/'Q!z&$Q!y}$Q71Q7A!yy%g01bIQ76O1O6Q7=f0!%&N%K!w[&7:O2g01d5Q6t!sJ$2WQ7!#Q|$g01eaQ7:!%>S$!yH@!s\&6z!~$$!yNE!v/+7!#{d$7D!#4z%!t296{!zJGD!#W|$fBS7E!{V%g01fgS7F!~G$:Q6yO3S7GO3S7Hg01gRQ6tQ6x!s>$!uY'g01i>!tF'7H!$>:'2dQ7!#o`$cS7IO5S7JQ!u+/!s5$Q6|eO3Q!#Xg-!#5N0u!#B8@Q7<O2Q!#K\/!#5T@Q61Q!#T75!#Sw4!s/$!#U^$!#SI%7KO!#S\27LQ!#SW$7LO2O3S7Mg01jjg01kVQ6Y!#Rd%!#SL-!sk$!sQ$N!sD36:!#S@$yO5S7OQ6=!#9b3!v'=78!u{9!#XX4!#I}+S7!|\$Q!#8s8S7R!|D$!#Is&7MO2S7S!#Is&Q!#In$6TO2Q7SO3dQ!#I^&Q6[Q7M!#IY-!#I<&Q!#I7'!uU$O4O2S7T!#I7&Q6b!s^%7T!#I2$lB!t0$!t_%!yt%!zd$7<Q7GO3!z#+7I!~W&6dQ6\g01n1S7UQ1;!|#$Z!$2{&S7VO2Q6`Q7UQ7Vg01nZg01oC!w_$;Q7Nf0!#=p[@!#=p07W!ztB!#7[+4P!#4{$Q!#S`;!#>JB@!#>J>7XO4O5!xy$!~A&T!#9R&=O2S7YO3!xm'!sM$mO4!%-,&!vm$eQ7RO2S7Zf0g0203Q7ZO1O;!#;l%75Q11!#AU?!v$D7;!ur27X!zy&!zW;!#<-'!#3;\!#7o%5O2S7[!#3F5S7\!tQ>!#3I<!#b=4I!#3a;!s%%!#`X$S7]!#3[-^!#3n2!s$3S7_!#3~&_!#3S$`g021ZS7ag022F!#3~6^!#`#3w!#`G-!tP$!sF&13!#a4$7b!#3@+!#dI$S7cO1S7dQ67Q7bQ7d!tL%eO4S7f!#4`%!vZ&2PQ1;g0238S7g!w5$[Q5uO3S7hQ!#Wh5!#es&6P!ua3iO2S7j!sZ96RO1S7k!sS,lO2S7m!$<L17n!#X;<!#56+`O2S7o!#5617QO2Q7o!#563`!#56Af!#56'p!#56/`O1Q7pO3dg023eS7q!zV$!|w$!|HS!{'&BO2S7r!|S:f0!#Uh:!|R$4!wl%Q7h!#6Y&QQ7FQ7b!s2$eO3O3!s?-YO3!vw-101Q7ng025MS7s!si$PQ7iQ7lQ6=!y3$!#qR$1Q7iO2!s1'lO2O9O4Q7h!tI$]Q2P!#Gb$t!v{&!yB&r!yB$!%Cs$P!sA0!#At%!#Eo&HO2O2!sS,!#NijC!#7w/!wPH!ta+j!#GR$u!#7{^C!#[4D!x%$f1Q7jQ!{X3!#67:i2d3HnlpB112d!%Ew%!vv94R!vv+S7vQ2QO3!#XC&LO!$;w&1L!#vV&uO2S7wO3S7xdS7yQ7x!#8p&!%7-$!#a6$279S7z!sZ&!vS2mO2S7{!vX%|!y%%}!tE$!#8;$f1Q1L!#{^'PQ!sm+!w,$1LO2S7~!tu%!$p4$7|!tG+Q7zf0!sJ%80!sz/0Q7{g027VS81!s1%9GS82Q7{!#]f2FO1O1S83!#]f&DO2S84!#]f1F!#]f/84O3S85!#]fJ83!#]f4!tD&6!#]fVFO1Q86!#]fAF!u,+!#]f&F!#]f'84Q84!s?&84O2O<fBO4Q85Q3=fG!#]f-G!#]fI!$i624!$4z|!$hv+87!$@\F!$HG/!$4[@!swHg02:lS88Q!#_E+aO2S89Q1:O3S8:!t=+S8;!$4zBQ11Q5?Q1@Q5YQ1Df1!%hn'!$4<+f0!}q,OO2fC!$/9T!}2$8<!|q/7{!|E&=!~`&!y[%@!|f,!$k:$8>!sF&<Q!$yP'8?!#HE%8@Q1Z!sX,!%Xk$8A!sX$S8!$TY&8B!sd&3f2O3S8!%'i%g02;O!t4%f1n20!#5=&12!s-%!{[%!%MP&8!#dg&8@!v5$M!s+$2S8E!v>-5OO2S8FQ1L!tv%G!}{&!s9$O3S8Hp,2FDfG!#4Q1!$D3$GO2S8IO2S8JO2S8K!#302I!}j%L!#30&!sV$M!#301I!#300MO3S8N!#30KL!#304!tD&O!#30VIO1Q8O!#30AI!u,+!#30&I!#30+MQ8M!#30&MO2O<fEO4Q8NQ3=fJ!#30-J!#ipL!$9>=!#33O87Q5NO7S8P!~7+8P!$>|H!tY'@Q!$]C%!%Kp&!}?+f2!|C%Q!$>W4f0!xm$OfL!#i2T!#:a%8J!x{&!$7n;!%-~'HO2S8RO1S8!%+<'8T!%'o%0!%0R-!tc$!sT$U!$8''S8V!$9D/;!#<Y-!tI>8I!$?M21L!t:,8M!$942!su9!tv'Q1LQ!tW%S8WO3g02;o!uv&11O1g02<i!s0'=YS8X!t'%1Q8X!v29I!$@`,!tn6!v&&!~%$Y!ty0S8Z!t4$?DS8!%/E,1i2e1s!xL$eS8\g02@1S8]!sG-!uX-O1S8^!u2'O4S8_g02@XS8`Q8\Q!s4$ANS8a!sd2!uV&BES8b!sa&O3Q!ub&Q8Zf0O7Q8YQ8Yg02C4S8c!va$YO2O9i2f5lemm!&1r$ff0!$?o+5Z!w0%O!%=1-8d!tC+f0Q8Y!#hf/0g02C`S8eQ8SQ2_O2S8f!~{$!#4t,0!#4t0!sg'2Q4m!sN/Q8fO1S8g!tI/hQ8U!#5j,g02D7S8i!$Ym%8RO2S8j!%]7$8k!s_/l!s_&!#6%IhQ8lQ3`!sS'!s%-2W!#5k:!s1,!sJ$!s%$]Q11g02D!&%1$1g02E7Q2W!%`R%!#Y%&!#9}%Q8gQ8k!#7/Q8fQ8k!$}67g02E[S8m!sh'=Q8ig02F;S8nQ8SQ8j!$_:I8RQ8R!#7N&R!$_:0BO<!w,'!s-+4qOBQ8UQ8U!s['UO2S8oO<!#;;2J!{W%p!xD1!#8@%!y:/UO3S8q!x,Lp!#;04!t9&r!#;0VJO1Q8r!#;0AJ!u,+!#;0&J!#;0+!v'$8oO<fFO4Q8qQ3=fK!#;$-K!#;$,!%`Q-KO2S8s!$bx1!s7$!vL%!{_&sO2S8tQ8s!$c',8s!$c'-8t!$c'3OO!%Y`$2F^f0!|C&u!t7+!s9&!se'i!sI+vf0!t4-!%`w$!sL'vQ2a!t3%S8wQ8if!%gT%8x!v2$!%%iR!$XK4}!%%%-!%`I93u!~R%y!%&IHzO3S8zO!%]80!%_7:xQ!sQ%!%_7AwO3S8{!tz=8{!sY4xO3S8|!%`s$8}!tW;w!uJ-!sP$~!u%F!ut6{!ufA!%`],8}O3S90O!%`J8!sm+2!%,G5!%,M%3f4!%8x+f2!s2-!sI+!s8%f3Q41O4O4!%,cp!%+3I!%,4$7O2S91!#O<,!%_ZVyQ4:Q!sl+!tLG!%&u'!%_dt4;!tOA91!%_IJ!sl?3F!$toM!tA%!%_Xr48!#Tk&92!%0i`!$4[$8!%,q$93!%_;P!wL:DQ4<!u]b4y!%\c/!$q,H5!u51S94!%\qR!s+$!$q/4!%\Q/!s+$R!%[nL0f5!#9;+f3f5!#9:&f0f3!#:E&!sX$8Q!%[F%Q1AQ4H!#:r$!%[B%4KQ4MQ!%0,$<!sh+8f!&7u+58Q1>f7f8!$8:%!$rL@!$rRH!%ZP5!$rX$T!$rX&!%Ya'hfTO2S9!uT$Df7Q2a!%Yn&VO1Q2a!sY%!$rY%:f;fQ!$g+%?!#Ob,!$rU4W!s+$X!s+$Y!s+$!%0J?XQ!#I<%g02G@S96!s6$!#OX&!$[}%1Q8dQ8UO3eQ8XQ8WO1g02GbQ8TQ8VfDO3O6O2i2g3SP!%Yx$g!%Ew%d!s+$K!s2-!s8+01!&@>%PQ7vQ6YO3Q!#fc9Q7}!sF$!sZ$!#f44~!sc%!#ey480!s]/0Q7{Q!#\y,8=!s^%!zC&!#\n&8>!s=&FQ8?!#}}'97Q1FQ1ZO!t&+A!sM$S98!#\Z%98!sY$C!sY'g02Id!#\SC!&'S&99!tV&97!yK$4!s+$3S9:Q8G!t#$HO1!#z;=!#nDMGO2S9;O2S9<!#nJJ8K!#n5'S9=O4S9>!#n;S!tE$?!#n>B7m!#{cM!$],=!s%$7c!#xE0O1S9@!s95A!#{=%9AO2O3S9Bg02JES9C!$\q%!$\F%4!$\F%S9D!#{$+!sv$!#{H+!sA+!#zc$!$@4&!#Lj%!$@9%!$lD+S9EO4S9F!$0e/!vzUQ2Wf!$nM-2S9G!$'D<9HO4S9I!$1@9!#{>+O2S9J!#{&E9BO2S9KO!#{&1mO2Q9K!#{&29B!#{&@!v&$O4O2S9!#rq%!#{&$!s^$9L!su$!$SA%!#{$8!{pOHO2S9M!#w9Z8R!#wu&!|#&N!#w9I6g!wa<O!{m&!w?;!#Uj%!$S6&9?Q!$;\'9EO3O3S9PQ9Gg02K1S9QQ1;Q9P!y;+!#u4%!}<$!yD-!sW&OS9RQ9?Q6x!sr$Q5k!yk06O5!#4-0!yY&!ty9!}hCI!}e6!s>6I!s%7!~4&S9!$9'+9T!~//UO!~B4V!s95W!~U'W!}A%XQ!~P/!$gC'1HQ!sd$!~C,!sA0U!sA-!~:$9TO1S9Y!~K&9Y!t'%ZO4S9[!$<,6!znC2WQ9;!$Rg+O2S9\!zo09=!z6%!~6%]!$_t=IQ6Q!ur%!$2''S9_O2S9`!~FGXO2S9a!~F29JO2Q9a!~F4X!~FB[!~F+b!~F0XO1Q9b!~FZ6g!$;3&9c!v9$N!$%\TQ2WfH!#6K0d!#6K=e!}h'`!}hI<!}h-Z!}h%fQ9\Q!}c&f!}c4<O2!xl/!sR$RQ9<!yt$Z!}^$!y71!}_5]!tp>!$9-BI!}e:!#<s7!s2$!}M%S9g!s,%h!}&/i!};1!s$5S9j!}M'j!|H%kQ7ag02M:!#<y,IQ16O1!$8x-!t$$!#<v51HQ!tP$!sA&!$93-1IQ!tr%!tF%l!$95%9l!tF%mO4S9n!}h&!|e'!$95%MlS9o!$-a%5rQ9GO3O1S9pQ5}!#<A5!||/qO2S9r!$8Y19s!}5GkO2S9t!}53`O2Q9t!}54k!}5Bn!}5+u!}50kO1Q9uO3dQ!$8T=!#4bGM!zt/!#4_0!}L&!|J'!$8^I9p!$8E%9`!$8^+9mO!$8^+9`!$8^69sQ7sQ9pQ9_Q5|Q9q!$8Y%9!$dG&5|O!$8Y&9q!$8Y%9pQ2PQ!$8O'!x\0dO3!&f%&P!sF6!#3L'J!#3L0v!s]+!$8^_2W!#@Q-K!~|1!#@XYs!#@X/!#62XK!ud,S9wO2S9x!$8{J5}Q!{z3!$8{<h4HendpB112h!$8|'!wF8I!wF/!}X%y!$74-!$8u%rO2S9z!#PD+9o!$7B$!#6~%xO2S9{O2O1S9|!$7O/p,1lQ81!s,%2!s,$!#o%1L!~S%}!#xf&JO2S9~!#o41L!#o4/9~O3S:0!#o4J9}!#o44!tD%:1!#o4VLO1Q:1!#o4AL!u,+!#o4&L!w'$<O<Q9~Q9~!|\'~O2O<fHO4Q:0Q3=fM!#o<-MO!$7Hz!$6YD!$5[$89Q13Q1dO1O3S:2!#`RJ!#cp?E!$88/!$+M+;!#_7D!ud$Df0Q1iO!&8x/1!#]y%CQ1Df2!$6g2!$6m,!$nX$3LH!&6^$!$+STO2O2S:3!#Xr'!{r$!{@$!{t&v!|Z$1S:4!|X/9{Q!|M1!{T$0!sP%5!$@l09wQ81!s+$2Q9w!|@3M!zz%6!|@'KO2S:7!|@2M!|@0:7O3S:8!|@K:6!|@5!tD&9!|@WMO1Q:9!|@BM!u,+!|@'M!|@+:7Q:7!s?&:7!|@$IO4Q:8Q3=fN!|@/N!|@E!#e50!#qo1!#u831y!#s/$::O!&SF4!#ql1!#q=&!s632Q4vO!#qME!#k=a!#k/%!%u$'7!$xX,!#k:W87Q2MO!%PadLQ!#3@5!$DR[5!%wN':;!#l%DLQ!$C;,!#k|Y;!yI1C!|x+f3!#=h,:<Q1>!'2X%!%QH$C!#k]$Df4!#4^%!%Z}'Wf!%N~,S:=!sM$Q:=!#4g8!#j{B;!#j]$!%IF%Q1=fUO1!~z$Sf6f7fP!#5G$O8!#5BX>!#5B59w!#4h$?!#5:$5<!sH42WfL!#Cd/:@O1S:A!$EH'2P!sQ-M!sQ1B!#hd%100!&vd$PQ:@!#gt$:C!t9,:BO1S:D!#6<%!#gy%NJQ:@O1f0O4Q:CQ99Q9!$=l%Q2WfN!w>/Ef1O3S:FQ1F!xB%!sL$:EO3S:GO1!%0++!%/|$!#E'+Q2WfO!u%1H!#EM1O!#EM-S:IQ!%0<4!#Vh$:J!#7p&OO2S:K!#7p1Q!#7p0KO3S:L!#7pKJ!#7p4!tD&M!#7pVQO1Q:M!#7pAQ!u,+!#7p&Q!#7p+KQ:K!#7p&KO2O<fMO4Q:LQ3=fR!#7p-R!#A2d!#3R?BQ11Q6pQ53!%06-!s=+47O3S:NQ6p!%/vI!wS+!y=/38!%/j$!y--0!#KU/!%/f%f0fW!&EQ%!%/RV!#IF$:HO2Q1;e!s5'I!s5%S:O!%/R'!#f^2Q2WfP!{x/PO2!s\$!#N??!#\$$!#MRK!#wo$QO2S:!s'$RO2S:S!#MbaQ!u+/TO2S:U!#Mb=S:Vp,1FQ!%N}&!$nZ9`fQQ:P!u58PO2S:W!v<%!}|1R!|^%X!}|'!sP$Y!}|2R!}|1YO3S:Z!}|LX!}|5!tD&[!}|WRO1Q:[!}|BR!u,+!}|'R!}|,YQ:Y!}|'Y!}|$NO4Q:ZQ3=fS!}|/S!uf$!tj+20!%:o7!#AE94!$'$H!&9k/D!~#'!&9n%:\!}v+!%hJY!x4$38!&~9$2!#=s$<Q!&+T$>f2Q:<O!$%R-!%:l4S!#RV$=fUO1f2!&E,/!%bt'!t9%!$SCRg02NkS:]!#B%UDQ2A!#B%+O6!#CkB!$T6,!#CA9!#BlH!'PQ,!#BhJ!wO/f1Q38O3Q4N!#>[%8Q!#B5/!$M?-:^!#B5%^f3O!%lz=!$UI%Qf2fN!wd'!$Lz&0Q1NQ:WO1S:_!$Q4+Q:!~C$`O1S:aO3S:b!y='YQ1BQ:WO2S:c!s4'`O2S:dO3!'-/?3\Q:_Q:c!$J2I:WQ:!']X&:WO2O<Q:aQ:d!seK`Q:`!se'`!~4&!$Fv$:`!$Fl1!s7$!uU%:dQ:`!$ES,:`!$Fa-:d!$Fa2!vL'TO2S:e!~g%!$H+-RO2S:fO2S:g!tA1fO!$H/0!sK%hQ:f!tL/f!tL0h!tL+S:i!'%X/SO2S:jO2S:kQ!~6,!s%%!$Dp:~O3Q::!#OX%S:l!sP&5V!s/&:lQ5W!$BZ=!&H{$!#Og$O4!%xV%!&Hsq!#MBA2L!&T+0yQ!'AM+:mO!$>gF!#6Y$!sS+!$@&Y:m!$@&04{!$BDt!v'L4yQ:\O3S:n!uxH!#6#$!sS+!ux[n!&8mND!$B|<4E!$>tVQ!{Y/!|w/!&Xx$!#Q|,f!|M$!%&+%11f0Q:o!}%/o!}%%54O2!#3,11>f4Q:<O2S:p!se+2Q:p!se/p!}h-f2!#35+!s7&f3!$>c3!$>K7!#7X%Uf3f1f2f4!'FX&i2i2z!#Gm$ii2j2H!s2%ji2k2z!&09$ki2l2H!s2%lO4Q:b!'@`%1NQ:QO1S:q!s4$F!&EF$!$bY'!&EO'O3O!'aU$!u+$!$e>;:q!$e|&:r!$cL%:R!$cL3Q!%}T/S:!sV$tO3S:ug02OOS:v!$CW$i2m1A!us$mQ8]!s:%g02P>S:wQ:wO4S:xQ1Fg02PWS:y!sJ+Q:wg02QI!$DH'g02QgS:zO4S:{O4S:|Q2Gg02RE!sW+!sZ%S8!s4%O2!s9${g02Se!s9%!sP'z!$jy$!v+$!$<T%g02TGO4O8S:}!v`2!w$$fO1S:~!v9';0O3!sL3:~!vf1!sS,!&o$%!#Hg':fO2S;2!vs4R!vs1;!s'$4O3S;5O3g02U=S;6!so$!x'&-!z#%FS;7!#<~'!$gG+p-0Q8^!w'%;8!t}%O1Q8!ts$;7!zh%S;9Q8]!s8%!sj+;8O4S;:Q8`Q;9Q;:Q8a!sH&;8Q!$gj+!wm+V8O4O4!v1'O1O4S;;Q1LQ!$gU$1LO2S;<Q;0Q;5Q;6Q10!$hU'!sq'!u>&=!#?I'!$i_,!s-'8^Q8^O4S;>!vY%!uC&0Q;=!uC'?!uC$0Q!so-;>O4S;@!uC$?Q;@!uC$!sH$;>!uC-!t40!&t&'O1!uP'!t?%O4Q:~!uM$0Q:~!&s5&;4f0O;O;O!#4k$ff!&tm/!y+%!y;&qQ:rO3S;A!s7&3TQ:q!$H8%:rO2S;BO2Q:s!#=6'1O1!~3/f0!}~+F!t3/!&&F%!st$:qO!ys'!~+,;C!sw9!tm%!$qk'3TQ:~!t^&;1O2O2Q!zF%D!#3H,FS;!$k|%Q1U!#3|2!{k-f0Q!|8$!sc02!u,/!'Nb%Q!sv+8e!v-$_O2!s~9!sW'!t|-f0!ts&!t30!#G-+U!v5&8m!t%'S;FO2S;GO3S;H!#Be%1B!#BY+!#CB%QO2S;IQ8iQ;I!$bm$;JO2O2S;K!#G;D!'J}&Q;GQ;K!&i?8!'Lb0Q3bQ:qQ;I!#G2JQQ:!&K9&:QO2O<S;LQ;FQ;J!t=9!$lA0Q8n!t=&;L!$k^-BO<!#]T%:gQ:iQ!#ER$8uQ8wQ!$ee$!#G0&f2f0O2S;M!#<@1!s7$!#G+-;MO2S;NQ;M!#<B,;M!#G+-;N!#HR4f3!'H9'!#8U'!$flJ1{O3S;O!#G+$;P!sH&!s/+!$e#/{!#GT&;Q!sN'Q!sN,90!sC&R!sb6!$du'S;S!sb'!s/+!sW4!$e\+!#qe-!$gi%!sm&T!sd'T!t=4yQ;OO!$f4A8|Q4t!#rP5!s$9!}>$!#Ix83!$e=-1f3!#J2+!#J,~!#J,?46Q4?O3S;U!#IzM!sS+O7Q4|O!$dR~!$dR54?Q2AQ46!#HT`2DQ4:!sl,!tAG!#WU-!ujs!$&eB6!uj$!&p3E=Q4C!$fBG!sf950!tWBy!&HU1!t6C!&VPJ2@Q!&JM-S;V!$dG{B012S!#5TA!#6z-4L!#Lq,4LO3O2Q55!$dC,!sB%6!$du/2!$du,6f2!$du/!'A3,>!#MB$!#N2+5O2!sl&f;!$e1&1@Q4KQ1D!t1$2O2Q5!+&W'Bf5!$dzE!$dtU!s+$S!'%B%>Q2hfYO2S;W!&XI-;W!s1$f5!$z<%AQ1>f5f!u5$BO2f3f5fY!#vk$a!#N[$f6fV!$e+0i2n2z!%@6$ni2o2H!s2%o!#Nw$!#Nq$!#Nk$!#Ne$!s+$JO4Q;H!#Nk&U!#@eEf0!#JO2jO2S;X!#JO3S!#JO,S;YO3S;Z!#A=1!t6+!#CL$[!xD$!#<`$XQ1L!#L5-;YO3Q4Nf!%0C'!tL&!$hT$LO3!z<&!#j&,!$6oeA!%EF&LO!$&J&S;\!}`C!#ga9;\!#g7-!&~J83!'<`%!}^E!$%u'!|]&!vM%!s3$!t~$!#fL+f!#UT:;f0Q4N!#qI1VO2O2f1f?!#jq+!&iM+!#Q13!xZ&T!#P'/fQ!'=I$!&_M-1!$AZ%!&_J$0000S;]!sI$lQ1FQ;[O1e!#GxC1U!#Gq,e!#J,%8mQ:~Q2_!u-$!%se+;BQ!$m%$!#K+'O6!'ED'Q;CO3g02Vh!z'$CO2O6Q3a!#Kf&g02WEQ:qO1O6Q;Ag02Wj!sq%!st+4O6!#ML,t!st$XP!s6'rQ:!sI$O2Q1NQ:e!'rj$!th%O5!$G77PO!$G7/S;^!sY,!s+$h!s24!s++012hQ!$'F%y!$mk-!$DM/|!$mk/!#gj$!$;x+:4!s_0!$;_,:5!$nL09wQ!$-<,:?!s^%!$-'':!$mw$!s4'B!$+v,!s:'@!%Ku$;_!s7'D!$,p,g02Xn!$,C+;_Q8DQ8EQ:FQ:G!$+k<p!&M1$;`Q!$+D%1Q!~m1!%FsE!~mE!#u]%D!#u]$;a!#A''!#=0F:N!$%I52DO3!$%F-!#qtU0Q2W!'<G-!#{l'!yu-1!$%i$6q!$%]1!#ql3fP!~0$!$Bb'!$%E1;`O2S;bQ1;eQ!$%9,!s8$!$$m3!#~^%9r!#~^@!xC2!#rj%Q6kf1!tL+5r!$&c-!|;$!&34,!sD$!$QUZ;b!$Q4P;!$Q&4!$iv+!uaBp,2NFQ:SQ2^!#Yy2!#5@$!#;w'c!#W,+!x:$8X!#7%$B!sq&c!$ye%8X!sa'O!y%$5!#aj$EQ1_Q8XQ;cO1g02YP!t/0Q:uQ!#d3&!xg$mQ:xQ1FQ:yQ:|Q2GQ!#bG,!ta&!#<z,4O3Q!#`{$!#_~/!#`T'!#_F$;<!#\o/!#\m+!#XL-:qO3S;d!zo'BQ;I!#WeM!#Uy&!#vf+Q!#vf2!+K|%11Q;IQ:Q!#jV-Q!#U:/I!#U:+:h!#U+'!|w'!#u'=zO3!#TU+!$E]5!$&rD!#QIzxQ2D!$6#,MO!'m?R6O6!#s^I!tcAEQ2AQ!#6+4!#Ka$!$C~SB!+8E4!#q734G!+OS%!#Iy%4!#pl&!#61$3Q:^!#5}+Bf2!#p1G!+8r,AQ95!#q,-1Q95O3!#AC$f1f2f5O7!#Av&!#HB+O4Q;d!#H<A!#b{%!}+'!#G[%!#GY3!%TT/U!sT+3O3O3S;eQ!#B</eO1S;feQ;fe!#br$!#?r&2O3O6!sc$g02[U!&p0,6O2Q:U!#B/-!#?wQn0112`!'Zi$01!'Zc'!sJ%`OBOBOB!s2$!%09A!sn:d!sn'Q5fQ2YQ76O2g02\3Q75f6!&fv$!#8^-7RO3eOBi2p3sfE!sc$p!#Bg+5]Q!&PP$!v:-!tl%!+WU$g!tr-gi2q2C!zo%qi2r4BYT'!s4$ri2s2R!'g=$si2t2BS!s2$!+X2$tQ1S!'^E$A!s+$B!s+$!+U$/i2u2I!+=K$u!x_%f0O!#7w$2o").
Qed.
End Scan.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells psegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at psegs m A p.
Proof.
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Theorem fwritex_stdout_proof : fwritex_stdout_stmt.
Proof.
  unfold fwritex_stdout_stmt, out_stmt. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3 S47.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUF & BUFP & BUFL).
  unfold OUT_DEPTH, GLOBALS_TOP, STDOUT_BUFSIZ in *.
  change psegs with psegs in *.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD]. change psegs with psegs in GOT, GUARD. unfold got_ssp, ssp_guard in GOT, GUARD.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUF as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec i 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at psegs m RSTDOUT_BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at; [exact BUF|]. rewrite LTB. exact BUFP. }
  unfold zlength in *. unfold file_cells in FC.
  unfold stdout_fwritex, stdout_towrite.
  apply (implM_updso psegs get_so set_so). rewrite <- ESO, ACT.
  apply (implM_rdso psegs get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  - (* [comment removed for export] *)
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply implM_evt.
    { eapply fwx_nofit with (lo := lo); [exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia
        | destruct (so_first so); lia | destruct (so_first so); reflexivity | exact ST | lia | lia | exact MI | lia]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call psegs m m1 MU1 WM1.
    replace (Z_to_bv 64 (if so_first so then 112596 else 112188) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implM_mono.
    { eapply (stdout_writefn_spec get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | unfold STDOUT_WRITE_DEPTH; lia | unfold GLOBALS_TOP in *; lia
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | unfold zlength; lia
        | lia | unfold zlength in *; lia
        | right; unfold zlength; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport psegs _ m1 m2 _ _ BUF MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport psegs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post, SR. do 16 eexists. split; [reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    { (* [comment removed for export] *)
      unfold SINK_stdout. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [unfold stdout_cells, wfn_of, lbf_of in FC2; cbn [so_after so_buf so_first so_lbf_nl] in FC2; exact FC2|].
      split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia. }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    (* [comment removed for export] *)
    pose proof BUF as BUF0.
    apply (rw_cells_split_CB psegs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUF; [| cbn; lia].
    cbn [mk_CB_cells app] in BUF. rewrite BUFP in BUF.
    apply (proj1 (rw_cells_app psegs _ _ [_] _)) in BUF. destruct BUF as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb. rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: { (* [comment removed for export] *)
      apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evt_mono.
      { eapply (fwx_fit_plain ra sp gp tp t0 t1 t2 s0 s1 a0) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := RSTDOUT) (wend := RSTDOUT_BUF + 1024) (wpos := RSTDOUT_BUF + Z.of_nat (length buf)) (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity | try lia .. ];
          [exact ST | exact MI]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells psegs m2 138416 [C8 (Z_to_bv 64 602776)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells psegs m2 602776 [C8 canary]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }


    pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
    pose proof BUFa as BUFam. change (rw_cells psegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)]) with (boxed (rw_cells psegs m RSTDOUT_BUF [CB (length buf) (to_bytes buf)])) in BUFam.
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: { (* [comment removed for export] *)
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      apply implM_retb. apply implM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      replace (after_last_nl bs) with 0 by (clear - CI' IR; lia). change (skipn (Z.to_nat 0) bs) with bs.
      pose proof (munch_refl [(lo, bv_unsigned sp); (RSTDOUT + 40, RSTDOUT + 48); (RSTDOUT_BUF + Z.of_nat (length buf), RSTDOUT_BUF + Z.of_nat (length buf) + Z.of_nat (length bs))] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      do 13 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{ (* [comment removed for export] *)
        eapply evt_mono.
        { eapply fwx_tail with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
            [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
            | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
            | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
        cbv beta. intros ms' PO.
        destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
        unfold out_post, SR. do 16 eexists.
        split. { reflexivity. }
        split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
        split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
        destruct SSP0 as [GOTm GUARDm]. change psegs with psegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
        assert (GOT2 : rw_cells psegs m2 138416 [C8 (Z_to_bv 64 602776)]).
        { eapply (rw_cells_transport psegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (GUARD2 : rw_cells psegs m2 602776 [C8 canary]).
        { eapply (rw_cells_transport psegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
        assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
        { unfold boxed in BUFam. eapply (rw_cells_transport psegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
        split.
        { (* [comment removed for export] *)
          unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
          exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
          split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
          split; [exact FL104|].
          split.
          { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
              cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
            apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
            rewrite LSB in J |- *.
            replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
          split.
          { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
            rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
          change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ Hz. lia. }
        split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
      (* [comment removed for export] *)
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      2:{ intros k a3x Hk Hanl. exfalso. clear - Hk Hanl CI'. lia. }
      cbv beta. intros a3x _.
      step. step.
      eapply evt_mono.
      { eapply fwx_tail with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (i := 0) (m0 := m);
          [ exact FR | exact FC | exact BUFb | clear - LSB CMP'; lia | exact SRC | rewrite LSB; reflexivity | exact ST
          | clear - LO GLO; lia | clear - SPHI; lia | exact MU | exact WM | exact MI
          | try (cbn in RA0; clear - RA0 Hz LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post, SR. do 16 eexists.
      split. { reflexivity. }
      split. { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      destruct SSP0 as [GOTm GUARDm]. change psegs with psegs in GOTm, GUARDm. unfold got_ssp, ssp_guard in GOTm, GUARDm.
      assert (GOT2 : rw_cells psegs m2 138416 [C8 (Z_to_bv 64 602776)]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GOTm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells psegs m2 602776 [C8 canary]).
      { eapply (rw_cells_transport psegs _ m m2); [exact GUARDm | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells psegs m2 RSTDOUT_BUF [CB (length buf) (to_bytes buf)]).
      { unfold boxed in BUFam. eapply (rw_cells_transport psegs _ m m2); [exact BUFam | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { (* [comment removed for export] *)
        unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split. { unfold zlength, file_cells. change (so_buf so) with buf. rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells psegs m2 RSTDOUT_BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs); CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++ [])).
          { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia. exact J. }
        split.
        { change (so_buf so) with buf. rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. clear - CMP' LZ. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    (* [comment removed for export] *)
    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply (implM_evt psegs) with (P := fun ms1 => exists (k : Z) (a3x : word) (j8 : list byte) (m1 : mem),
        0 <= k < Z.of_nat (length bs) /\ i = Z.of_nat (length bs) - k /\
        ms1 = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RSTDOUT) (Z_to_bv 64 (Z.of_nat (length bs))) (Z_to_bv 64 (RSTDOUT_BUF + Z.of_nat (length buf)))
                (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3x a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 (S + Z.of_nat (length bs)))
                s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b2b8) fc None m1 (seg_rom psegs) /\
        rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\
        munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono psegs m m1 /\ mem_inv psegs m1 /\
        stk psegs m1 lo (bv_unsigned sp + -64)).
    { pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
      pose proof (wmono_refl psegs m) as WM.
      rewrite EA0.
      carve_frame 64%nat ST.
      do 13 step.
      if_cases Hw; zify_cond Hw. 1:{ exfalso. clear - Hw. lia. }
      do 3 step.
      if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite land_W64, Z.mod_small in Hr by lia. clear - Hr CMP'. lia. }
      do 3 step.
      if_cases Hl; zify_cond Hl.
      1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. lia. }
      step. if_cases Hz; zify_cond Hz.
      1:{ exfalso. clear - Hz CI' IR. lia. }
      do 4 step.
      replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
      eapply (scan_loop _ sp) with (bs := bs) (n := length bs);
        [ exact SRC | reflexivity | exact BYT | clear - Hz LS; lia | clear - BSL; lia | | | clear - Hz; lia | clear - Hz LS; lia | ].
      3:{ rewrite Z.sub_0_r, Nat2Z.id, skipn_all. intros H; exact H. }
      1:{ intros a3x Hanl. exfalso. clear - Hanl CI'. subst i. lia. }
      cbv beta. intros k a3x Hk Hanl.
      apply evt_done. exists k, a3x. eexists. exists m0.
      split; [exact Hk|]. split; [subst i; exact Hanl|]. split; [reflexivity|].
      split; [exact FR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. exact ST. }
    intros ms1 (k & a3x & j8 & m1 & Hk & Hik & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    transport_after_call psegs m m1 MU1 WM1.
    eapply (implM_evt psegs). 2:{ intros ms' H; exact H. } cbv beta.
    do 5 step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (Z.of_nat (length bs)) k).
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = Z.of_nat (length bs) - k).
    { unfold zlength. rewrite length_firstn. clear - Hk Hik IR. lia. }
    rewrite <- LFI.
    rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
    replace (Z_to_bv 64 (if so_first so then 112596 else 112188) : word) with (Z_to_bv 64 (wfn_of (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at psegs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    apply evt_done.
    eapply implM_bind.
    { eapply (stdout_writefn_spec get_so set_so GS SS) with (lo := lo) (S := S) (flags := flags) (mode := mode) (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | unfold GLOBALS_TOP in *; exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | cbn in RA0; clear - RA0; lia | clear - LFI BS Hk; lia
        | rewrite ESP; clear - SPHI RSP; lia | clear - LFI BS Hk S47; unfold zlength in *; lia
        | right; rewrite ESP; clear - LFI Hk SEPS1 SEPS2; split; lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    unfold STDOUT_WRITE_DEPTH in MU2.
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS. cbn [so_active so_buf so_lbf_nl so_first so_after].
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport psegs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; clear - LO GLO RSP; lia]. }
    assert (BUF2 : rw_cells psegs m2 RSTDOUT_BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport psegs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; clear - GLO LO; lia]. }
    assert (SRC2 : bytes_at psegs m2 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; clear - SEPS1 SEPS2 GLO LO; lia]. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC GOT GUARD.
    unfold stdout_cells, file_cells, wfn_of, lbf_of in FC2. cbn [so_active so_buf so_lbf_nl so_first so_after zlength length Z.of_nat] in FC2.
    rewrite Z.add_0_r, LBF in FC2.
    rewrite (ret_pc_even 111312) by (cbn; lia).
    step. if_cases Hn; zify_cond Hn. 1:{ exfalso. clear - Hn. lia. }
    step. step. step.
    rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit k) by (clear - Hk BSL; lia).
    try rewrite (Z.add_opp_r (S + Z.of_nat (length bs)) k).
    set (S2 := (S + Z.of_nat (length bs) - k) mod 2^64).
    replace (Z_to_bv 64 (S + Z.of_nat (length bs) - k) : word) with (Z_to_bv 64 S2 : word) by (subst S2; apply ZBridge.Z_to_bv_mod64).
    assert (HS2 : 0 <= S2 < 2^64) by (subst S2; apply Z.mod_pos_bound; reflexivity).
    assert (HS2c : S2 = S + Z.of_nat (length bs) - k \/ (S2 = 0 /\ k = 0 /\ S + Z.of_nat (length bs) = 2^64)).
    { subst S2. cbn in RA0. destruct (Z.eq_dec (S + Z.of_nat (length bs) - k) (2^64)) as [E|E].
      - right. rewrite E. rewrite Z_mod_same_full. clear - E Hk BS RA0. lia.
      - left. rewrite Z.mod_small; [clear; lia|]. clear - BS Hk E RA0. lia. }
    assert (SRCk : bytes_at psegs m2 S2 (zb (skipn (Z.to_nat i) bs))).
    { destruct (Z.eq_dec k 0) as [K0|K0].
      - replace (skipn (Z.to_nat i) bs) with (@nil Z) by (symmetry; apply skipn_all2; clear - Hik K0 IR; lia).
        apply bytes_at_nil. clear - HS2; lia.
      - destruct HS2c as [E|[_ [E _]]]; [| exfalso; exact (K0 E)]. rewrite E.
        pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
        apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
        replace (S + Z.of_nat (length bs) - k) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by (clear - Hik Hk IR; lia). exact X. }
    eapply evt_mono.
    { eapply fwx_tail with (lo := lo) (cap := 1024%nat) (src := zb (skipn (Z.to_nat i) bs)) (m0 := m2) (S := S2);
        [ exact FR2 | exact FC2 | exact BUF2
        | rewrite zb_length, length_skipn; clear - CMP' LZ; lia
        | exact SRCk
        | rewrite zb_length, length_skipn; clear - Hik Hk IR; lia
        | exact ST2
        | clear - LO GLO; lia | clear - SPHI; lia | apply munch_refl | apply wmono_refl | exact MI2
        | try (cbn in RA0; clear - RA0 HS2 HS2c LFI Hik Hk IR LSB CMP' BUFL LZ LS SEPF SEPB SEPS1 SEPS2 SEPS3 BS GLO LO SPHI; lia) .. ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3 & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post, SR. do 16 eexists.
    split. { reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_weaken; [| exact MU1]. unfold sub_fp; cbn [outside]; intros; lia.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia.
               + eapply munch_weaken; [| exact MU3]. unfold sub_fp; cbn [outside]; intros; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at psegs m3 S (zb bs)).
    { eapply (bytes_at_transport psegs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; clear - SEPS1 SEPS2 SEPS3 GLO LO Hk CMP'; lia]. }
    destruct SSP2 as [GOT2 GUARD2]. change psegs with psegs in GOT2, GUARD2. unfold got_ssp, ssp_guard in GOT2, GUARD2.
    assert (GOT3 : rw_cells psegs m3 138416 [C8 (Z_to_bv 64 602776)]).
    { eapply (rw_cells_transport psegs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    assert (GUARD3 : rw_cells psegs m3 602776 [C8 canary]).
    { eapply (rw_cells_transport psegs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; clear - GLO LO Hk; lia]. }
    split.
    { unfold SINK_stdout. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split. { unfold zlength, file_cells. rewrite length_skipn, LBF.
               replace (603904 + Z.of_nat (length bs - Z.to_nat i)) with (603904 + k) by (clear - Hik Hk IR; lia). exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells psegs m3 RSTDOUT_BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs)); CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)] ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat with 1024%nat in J
          by (rewrite zb_length, length_skipn; clear - Hik Hk IR CMP' LZ; lia).
        exact J. }
      split. { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. }
      unfold zlength. rewrite length_skipn. clear - CMP' LZ Hik IR Hk; lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
