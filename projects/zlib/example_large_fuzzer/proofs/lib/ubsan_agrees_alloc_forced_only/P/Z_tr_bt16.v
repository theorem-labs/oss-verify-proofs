(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_bt_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_tr_scan1 Z_tr_cb3 Z_tr_bt1 Z_tr_bt2 Z_tr_bt10 Z_tr_bt12 Z_tr_bt13 Z_tr_bt14.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel TreeModel BuildTreeModel GenBitlenModel GenCodesModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_tr_bt16 () := KReplay.lz_vm "#$AwI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!vX<6option00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem7mem_inv!t-w5Image5psegs!uX25Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_nat!sF<3sub!x`>Z02!tC83and!tD>2le!s{@1!s`>t!vds1P9Z_tr_bt166res_ok!wow4Exec3ev!u6~16;gc_brl_pos!t6uZ=GenCodesModel3brl!vGw6MState2MS!vH~63gcRC!#5D?7Z_to_bv!|&=addK!#3[B2!u;s6Common8PropExec7seg_romK!#8g?1C4!u<&9micromega;ZifyClasses7rew_iff!sMB5mkrelC!~Q78iff_refl!siEappK!#4Y:1!u><4list02I!t,5:ZM!t8,!wj$!w-$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!ua/!#5Z53!t6K2!xhA2!u{N!wCC!#<2<!sF%!w776VarMap1!x%9!sD,!sb75Tauto8GFormula08I!v2C7!sQ'0C!su;5eK!#A>/!u@3uni!t\?4kind01!t|F4K!t|L1!yB>5PExpr!sI8!st13Op2!spG4!sIE!yj=!v=%!uuG5!u#I3!sqF3!x;<8B!sJ&!sH6!{L-CZ!sT$Checker_sou!xp?bool!#Fg-!sF81!t@A=!t@0!sR6!{`&4find!#6O8eq_ind_r!#;M~:!#A#$_lor!}r@!#Bp<3lor!#E5<modulo!sc=pow!uU~6<!uU&bound!wK69SatDivModCZ_mod_nonneg!s,&!u,<>pow_pos!sN&!#G%74True!#G&=:pow!sf9!z$,:comparison!sp>7!sL%e!#?P~Exec6v_andi!#Al@9bv_signedK!#PZC1!sqAD!#B_%_obligation_!#9x=prod!}l?!sF$!{-=4land!t_A;bv_un!uT%!#Fxv7ZBridgeBinr64!t9+_lit!t=~e6zr_lit!#7UH5!#93D7!#Ti@3Sem5alu64K!sN@5Instr5aluop0:!#UeH4sext!{n~!{n$8alu!{p%!w[v8StepFast;sf_evt_step!#V7wFrame3mkR!wMHinstr08K!wMItree02!sSO1!#M`C1!xq;?!s<2>!t,$!sE+:fetch_word!#=iA2!t0Z8is_ecallI!vhM0!{7BDecodeC:d!s-$_any!z+~st8sf_congTK!uyY>machine_result01I!snY=!sn'state!#cV=3s!#Am3!sC-fs!~d~!~d%7v_srliw!#9%@8bv_swrap!#AY<shiftr!#W2Abv_!sl$!#6XG32!#6XM!#7TFlow32!#7$Iz!#7$~!#7$%7w!wB%!#4hM<!#EZ<div!u#~!u#$4v_or!#=Z~;zr_land!#=_$!xkL9!#Db~Exec6alu_or!woN:!}o~!}o'add!ySJ!vE%1!{7~!{7'!tbM!vF%;!#Ie~!#Ie%slli!#4gAl!#Ep~6zr!#QP$!wpL3!#D'~!#D''slli!wqN9!sRN5!sRG;branch_cond05!#7?H6bv_ltu!#?+~!#?+'!#O?A6b!}9$!tY~st<sf_!vD&pc!#YV76!#YV$!#X#=tb!tqw!#oF%<!#OE-!#Yr?!#^`F:!#c6A2!sjF!#Rz<6ltb_lt!ve89False_!#e%4!sE%5!sE$!#yx>ltb_ge!w0w4!}g$evt_done!#n19x!#iL3!s@,0!#N7|5munch!t-}3ivl!u4~wmono!vp83and!#;wt!tI,:!vW$!#sp$!t3}!uV$!t3x!#|528brl_las!$&b<8lor_comm!tY~!tY$9land1_mo!#7As!$&B/srliw!#3s34Znat5Nat2Z8inj_succ!sJ>9i!#eT&!tz~6;!#gf%step!#^7D3!#9B<mu!y_~!y_-step!#i^Bdiv!#i^I9add_assoc!#hK<add_0_rC3!#>0$7tactics<f_equal_help!#8'~t_mon!#mx<7div!{8$!#4Z7no!},==mod_pos!#mS%!sM@neg!sM25!w>$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#egC!#~?%5!sOK7K!#ta?!#~I/!#?[F7!{yE5!vV<?!#J]$_mul_pow!$/Ns1P6Z_dkit=!#Yy&32_id!u%E6!}|=opp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma gc2_model : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = (if arr_get DL n =? 0 then gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc (n + 1)
       else gen_codes_loop2 f (bt_upd s t (arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
              (arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1)).
Proof.
  intros until R. intros ER Hn.
  rewrite <- (bt_set_tree_fc s t FC DL HP HL HM DP BC OL SL MC FC) in ER. rewrite loop2_S in ER.
  rewrite (proj2 (Z.leb_le n mc) Hn) in ER. cbv zeta in ER. rewrite !bt_Len in ER. rewrite !bt_set_tree_fc in ER. exact ER.
Qed.

Lemma gc2_out : forall f X t nc mc n, mc < n -> gen_codes_loop2 f X t nc mc n = X.
Proof. intros. apply loop2_out. assumption. Qed.

(* [comment removed for export] *)
Definition res_ok (r l : Z) : Prop := 0 <= r < 2 ^ (16 - l).
Lemma res_ok_0 : forall l, 1 <= l <= 15 -> res_ok 0 l.
Proof. intros l H. unfold res_ok. split; [lia|]. apply Z.pow_pos_nonneg; lia. Qed.
Lemma res_ok_lor : forall c r l, 1 <= l <= 15 -> res_ok r l -> 0 <= Z.lor (c mod 2 ^ 1) r < 2 ^ 31.
Proof.
  intros c r l Hl H. unfold res_ok in H.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  assert (2 ^ (16 - l) <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia). lia.
Qed.
Lemma res_ok_step : forall c r l, 2 <= l <= 15 -> res_ok r l -> res_ok (Z.lor (c mod 2 ^ 1) r * 2 ^ 1) (l - 1).
Proof.
  intros c r l Hl H. unfold res_ok in *.
  assert (B : 1 < 2 ^ (16 - l)) by (apply (Z.pow_gt_1 2); lia).
  pose proof (lor_bit_bound r c (16 - l) ltac:(lia) H B) as X.
  replace (16 - (l - 1)) with (16 - l + 1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma res_ok_bound : forall r l, 1 <= l <= 15 -> res_ok r l -> 0 <= r < 65536.
Proof. intros r l Hl H. unfold res_ok in H. assert (2 ^ (16 - l) <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia). lia. Qed.
Lemma srliw1 : forall c, 0 <= c < 65536 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1) = c / 2 ^ 1.
Proof.
  intros c Hc. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply bv_swrap32_id. change (2 ^ 1) with 2. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Definition gcR (T n mc1 : Z) (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp t0 t1 t2 s0 s1 (wz n) (wz (bv_unsigned sp + 8)) (wz mc1) (wz 1) a4 a5 a6 a7
      (wz T) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

(* [comment removed for export] *)
Definition gc_brl_post (T n mc1 v : Z) (a4 : word)
    (ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a5 a6 a7 m',
    ms' = MS (gcR T n mc1 ra sp gp tp (wz v) t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c4d0) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma gc_brl : forall (d : nat) (T n mc1 c r l : Z) (a4 t0 : word)
    (ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m -> Z.of_nat d = l - 1 -> 1 <= l <= 15 -> 0 <= c < 65536 -> res_ok r l ->
  evt psegs (gc_brl_post T n mc1 (brl c r l) a4 ra sp gp tp t1 t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (gcR T n mc1 ra sp gp tp t0 t1 t2 s0 s1 a4 (wz c) (wz r) (wz (l + 1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c4b8) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_tr_bt16 ()) [] "#,Hdp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000OQ!s-$10S11Q!s%1g001NS12g0021S13g002OS14Q!s%1g0034S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<Q!s%dg003YQ!t\$4ES1=!tS$!tK&>O1S1?Q1<O2S1@Q12Q13Q!tR%AO1S1B!sf%4jS1C!sD'7O1O1O1pB1!v3$Dg005LS1Eg006lS1Ff0O2S1Gg008LS1H!v6%8fS1IfQO1g009FS1JfKg009cS1K!t[%2S1LO3g00:AS1Mg00:\S1NQ!sE&fLO2Q1NfL!s7$=!s%'!u<&OO1S1PO1S1QO2O2S1RQ1MQ1Ng00;8S1SfOO2g00;VS1TfO!si$4!s%@:!uY%!s$3S1U!t-%Vg00<2S1WfOfNO2S1Xg00=US1YQ1Fg00?2S1ZfTfSfRg00@ZS1[fQfPfOO3fNfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5OMg00B>S1\g00C\S1]!t$%!sn+M!sp+Ng00E<S1^Q1;fQO2Q!s0%P!s0'g00EbS1_!u{&!w>$O2!tO=OMf7!s`%!vS1!wG+4!s+'!s//4Q1O!vW3`!s1,a!s1,bO2S1cf6g00F?S1dQ1<O1S1ef5g00FaS1fQ1FO1O7O3!z,%!s+;i201mpB1120i212fc!s2$1i221F!s1$2i232t6!s2$3i242t5!s2$4i252t4!s2$5i262t3!s2$6i273s11!s3$7i283s10!s3$8i292s9!s2$9i2:2s8!s2$:i2;2s7!s2$;i2<2s!t<%<i2=2s!t<%=i2>2s!t<%>i2?2s!t<%?i2@2s!t;%@i2A2s!t:%Ai2B2t2!s2$Bi2C2t!sJ%Ci2D2tp!s2$Di2E2g!s2%Ei2F2s!s2%Fi2G2ra!s2$Gi2H2t!sz%Hi2I2a!tR%Ii2J1l!s1$Ji2K1r!s1$Ki2L1!v`%Li2M3mc!tD%Mi2N1n!s1$Ni2O1T!s1$OS1gi2P1dpB012PQ!#5l3!#4aU!s%7@Q1BQ1DQ1GQ1H!s}$Ig00HIS1hO1Q1LO3Q1RQ1VQ!}C$HhS1i!sO+Q!sJ%J!{^/S1jO3!sH'SQ1jO3S1kg00IOS1l!u1'HQ11O1Q11f0i2Q1x!u[$Q!s>-!#55$J4!s9%f1f0O3O1i2R1y!sR$R!sX%S1m!tV,1f0!sn'SO1S1ng00JRS1oQ10!vU-I!s%$!sS-!s1-0g00K7S1p!sP%f0O1O2!t9'qQ1h!uJ$!sD%SO2O<S1rQ1j!s%$!s<%jO2S1sO<f3O4Q1kp-0!uA%KQS1tg00L1S1ug00L]S1vg00MIS1w!sI%N2S1x!s1&[!s-%O<S1y!vx+zg00OZS1{!sC%PCS1|Q1|!uu$O1S1}O2S1~O3Q!sH$Q1hO2S20O3g00PbS21O2g00QNS22Q1uO1O3S23g00QnS24!s8$g00RNS25!w9$O2S26g00RlS27!w^$g00SJS28g00SnS29!s;'TYS2:g00U8S2;Q2;g00UXS2<g00V8S2=Q!sQ&Q2:Q!sG$Q!sB%\S2>!uA%WGS2?!vt'S2@g00WjS2Ag00XQS2B!sL%Y4S2C!sL$5O2S2DQ!sZ&!z:+2EO3S2FO4g00YWS2GO7Q1dQ2;O1Q28!tU:Z7S2H!sB7Q!u09Q!u'$Q2Eg00Z[S2IQ2DO4Q2GO7S2Jg00[BS2K!s`7f3O6S2L!tc/!t0@DQ2AQ2E!t'&O8O8g00[f!sY,<O2S2Mg00\Hf0f2Q1pg00]:S2Ng00]ZS2OO2Q1HQ!s6$^:f0f2O2Q2OO3dg00^f!w8%f1O3O4S2Pi2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x1!|-$Vi2W4__p!s4%W!{^%!~f-Jf0!wo/QO3!#?3$!#?q'!s=$R!to$!~R%2!sV+!#:D212V!s+$Wf0Q1NfQQ1QO2fQf1f4O4i2X7__arith!tu$Xi2Y3Ed0!s3$Y!t&&!#4_+3g00_ES2S!y`-!u0-!#3b%!t~'2RQ1Nf1!t?$S2TO2S2UQ1WfT!u-%YQ1FQ1ZfYfXfWQ1[fVfUf3O3fS!#@6$fNfM!#@6HOMQ1\Q1]!sq%!sd+R!sf+S!#?k%VO2S2V!s3&UO2S2W!#?A&_f3!w9/XO2!tD=OMf<Q1cf;Q1ef:Q!#>`,i2Z2RO!w6$Zi2[2R!#:w$[i2\2Ed!s2$\!xb$J!#8f3!vn,!tT,YO3S2Z!xj1!sF/[!s>0!#EO$2\Q1WfS!sM,g00_cS2]fUfT!sS,iQ2Z!z0,!t8%^Q!#9k7!#9f2!#9<,nQ1rQ2YQ2Y!#7y%2Y!zQ'!s=%O3eO<S2_f2O4Q2^Q!#6L%Q!#6B+aJS2`!}Y&!#68$Q!#3hXQ2I!~^,!sSH!#5g$!z\$a!#3>&7Q2MQ2P!~4%!~$%!}w%Q2\f!{~%XS2b!|/%f0O5!wd'Sg00ahS2cg00bES2dfUg00beS2e!#F7&!#JI$2f!x1/gO2f!|%$hO2Q1TQ2hQ2eQ!sJ&=Q1PO1S2iO1S2jO2S2kO2!x@$cBS2lfU!x>22^Q2_f3!w1$g00dkS2mfWQ2gO2S2n!tu%fWO2!s0%!s>&o!s4'dfY!s9$O2!#3I-S2pg00e\S2qQ!u11rQ1T!s_$fO2S2s!sm&!sG-t!sG'!t6$u!sv'v!s/'w!tH'!sg$xg00fDS2yg00f`S2z!t=-f1O3pB0000i2]2Ha!zQ$]S2{Q2xQ2yQ2o!#5F,]S2|Q!t|%!vS%}Q!tl+2j!w,%1SQ2k!u_'S2~!s/&30!sw'!tL$2j!tG,!tA&31!sH&!sv&k!vL-!sF$2f1!#9Q$gDS33g00gjS34!u]'O2Q2seS35O1S36Q2~f4Q!s3%7Q2vQ2bi2^7__sat15!yz$^i2_!s7&3!s7$_i2`!s7&2!s7$`!s='a!s=&4!s7$a!se'b!s=&6!s7$!zx'1O4!zx+fUO2S38Q1TfUQ!#Pn$Q2S!#S}$hKS39!#60%WO2S3:g00j2S3;Q13!#N5,!{B%3<!s,%=g00jZS3>Q3=!x2'g00k=S3?!s9-O2O3S3@O2S3AO2Q1<Q1Hg00l0S3B!#HB$O2S3Cg00lPS3D!s9%f0!#7Z'!#5j4O2S3EO4Q!sS'!#Q&'m0S3FfX!z]-3GO2S3H!ss&!zB$3IO4S3JO3i2c1b!x`$c!v$$1fW!#5l%3C!t&2Q3F!#=D-O2S3KQ3IO4Q!so%d1z!so$dQ1p!sd9W!tc/LO2S3M!sg$S3N!~J$mNS3O!sR$:O2S3Pg00n8S3QfWg00ogS3RfW!~_04!#6j%mfX!}2%3S!xW&XO2Q!~O/Z!~O73TQ!~J,:O1S3!y6$V!|T,3U!|T,eQ2f!s7$S3W!|_+3X!s/'Y!|_03U!|_5Z!|_0!sk,!|_'[Q2rQ2wQ2{Q2|Q2}Q30Q31Q32Q!|O$Q!|H$f7!|U&\Q3XQ11!#9_2Q26!#9U+!#F[7!#9lX@Q!#FQ/3]!#E|Bg011JS3^!#9t&!vW$_!#9t'S3`!#Fn+!t_9!t2EQ3^g0121S3a!s7$!t8$!{G%bQ1;O3S3c!t@-dO8!#;;:!#F+$S3e!tz$!#35&0O2S3fQ1Tf0!#35%S3g!sE,!{-$hQ1Tf1!x=$O2S3i!#Ef-S3jf0fcfCO2S3k!#<B$i2e!#4V%7!s7$e!#4m$!#52$!#5>-!#53-!#5$,ei2f!sg&8!s7$!#Hg$YO2O2O6!}p;Q3P!}q/!}n&NO3eg012TS3lg013<S3mQ3:g013hS3nQ3=!sd$@O3S3oO3S3pg014SS3qQ3:Q3=!sA$!tC53pQ!#4J$NQ3CeO3g016<S3r!#G-%[fZfYQ1[!#G5$!tc&3fUfSfR!#G8NOMg017eS3s!s`+T!sb'!#7o%ZO2S3t!#6E+3OQ1;fRO!#Jd$7O1S3u!w~%v!sX&YO2S3w!#_n,!#4]%xfU!sH&XO2S3y!uw$E!s9&[O2S3z!t~=OOf>Q1cf=Q1ef<!#Gn&Q3>Q1A!t3$=!#`i6!#a%4!s%2>O1S3{!#:#$|O1S3}O!#a@03~!s71O1S40Q3?Q1AQ40O2O3S41g019CQ3m!t]$?!t]$>O1S42!sO$!s7$!sn$2O3!sI'Q!sA-|!#:|%43Q3@O4S44!si$6O1S45Q1\g019oS46Q1<Q!s+@g01:\!#bs$47g01;IS48Q1<f?O2Q47O4S49Q!s8$Q3yO2S4:!s<$!s9%fNO2S4;!sv'7!s<&G!sa+<!sP+QO2S4=!tN1!sV'KO2S4>!sY&?!t<'vO2!sO3C!t#+!uj$A!t++SO2S4B!uZ7!sa&Q3I!sb+C!s[&LO2S4D!t23E!sN+E!t,'Q3HO2S4F!u49!t#,G!sU'xO2S4H!sO3A!sO+IO4S4JO4O4Q1e!wf=!u2+:O2S4K!w?/MO2S4L!t03F!t0+M!sP+PO2S4N!u19JO2S4O!sY&P!t<'wO2S4Q!sR3B!t&+R!u/$!s<%RO2S4S!u3@zO2S4T!sb&U!s<'tO2S4V!t33D!t3+W!t1+OO2S4X!u79H!sV+Y!s8&UO2S4Z!sN3@!sN+[O4O4O4S4\O4f>!#3x,!~M+!#l''O2S4]!#3D1O7Q1pQ1CQ1BO1S4^!t-$BQ4!sS$_!#QS$4^g01;kS4`Q1FQ1cO2Q4_O3dS4aQ1pQ2Ng01<mS4bO2S4c!#[Z&1=MS4dQ41O1Q4b!sU$e!t:&3Bg01>MS4fQ1!t7$gO1S4hQ48Q4gQ3DQ!s?$Q44Q45O4O2S4i!tX&hg01?9S4j!s~&i!s~$kg01?jS4lQ3CQ3Cg01APS4mg01BXS4nQ1\!zR=!s+%[Q4Q!zM&XQ4YO4Q!xs37Q4D!w9&o!xb&!#8^1SO2Q!#8V$O2Q4WO4S4pO4S4q!wz&TO2S4r!yq>g01C_Q!#I'%O3O2S4s!tA&tQ4LQ!{k,g01D<!sP1u!ss'PQ4HQ4RO4S4v!}HG!#5V&;Q4<O4S4wQ!#5,+?Q4VQ4@!|-%!#4=?!#:`$\O2S4xO2S4y!u/&zQ4TQ!#4$$!}j+!#3]%fVO2S4{Q4I!{%'|O4f?Q4]f>Q1ef=!#[p,2i2g1tpB012g!#>`,lQ3mQ3yQ3oO3!#>k%Jf0O5!#NM&1DYS4}!sH$OQ1?!#::,5O1!#9t+!#Mr'4~O2S50!#Mr&Q!#MT+g01FAS51Q1Ag01FhS52g01GHS53Q1AfYO2!#LB/54O2S55O3!#M'/X!#[q&!yR'!sv$Q52Q!sl%0!sl1O2S56Q!sl+d!|L$!sa:X!sa57O2!zX%!#;/$58Q3QfXQ3RfX!#Lm/5!#Lm'!#Wv$S59!#Ep%Y!#Lm1[!#Lm65:Q3VQ3YQ3ZQ!#KCHQ!#K<$3eQ3jf0fdfDO!#TI$XS5;!#FLX!#FA8!vK:Q58!vL3Q57O3eQ3nQ1A!x\%GnS5<g01HVS5=g01IBS5>Q3yO1g01IjS5!yS%AQ4~O3S5@O3O3S5Ag01JUS5BQ3yQ4~!tW-5AQ57Q1<eO3Q!#FB'\f[fZQ1[fY!#Sq,3fV!#~l%!#FDKOM!}L1qQ!#3o2C!#3G0!#ST+Y!#Eu,5CO2S5DO2Q4vO4S5E!#3D%!}N:!#EP6=!#EA9!#EY&!#E335F!#E335G!#E3%5G!}L$5Hg01L=Q5=!#Dh5!sf$2O3Q43Q4~O4S5IQ45!#8AH!v$$55!#<:%!#8I/pO4Q4rQ!uy2!#<L2!s%/=Q!$%h$S5JO1S5KO1S5L!uL+2S5M!#5,3Q1pQ!#<a'5HO2S5N!#<a&Q!#<\$4]O2Q5NO3dS5OQ!#<L&Q4dQ5H!#<G'5P!sp$!#</3!v%$O4O2S5Q!#</&Q4j!sa%5Q!sa$RQ4l!y#$<Q4mQ!#;sGI!#7f%0O2S5S!vZ&NQ4G!#8t57!z6$7O4S5T!#;}8T!#;}/EO4S5UO4Q!#A&+!{#+!#:@%5V!{&3Z!{&/WO2S5X!#H:+?Q4HQ4@O4S5YO4S5Z!#;YD!#>I$S5[!y%'S5\!#>O,oQ4T!#=w$5]!y=%!sm9!#;_,]!#79$^!vK&y!}A&!#<W'!#F&%f!u3$_Q!#Ei$S5`O4S5aO4f@Q5Mf?Q1ef>!#;\-!#;W&!#4e%Q5<Q5=Q5>Q3wO1Q!#4C$Q55!#;Y'1g01LiS5b!#89'cQ11!#sb+]f\f[Q1!#Sa%!#4>'WfU!#4@POMS5d!y`M!vC&!yf$eO2S5f!yk4!y&'!x,'!v4>!#;t&!#>B&MFS5gQ3yQ5D!#=o'!#Vf,!#dN'5b!#`n'S5h!#dC3Q2cfYQ!yu%iO2S5j!s^0f!s^%kO4S5l!#>69!#YI42cf0!#=;%5X!#:%&kO4Q!sj+!u>%1Q5C!sk?Yf0!sb8!#dr72cfXQ!#8:$mO2S5n!u?,Y!u?+oO4S5p!#?%'5DO2S5qQ3QQ5Cg01NkS5r!y;,!#?7/6O4S5s!#?:%!vq%S5t!#?:%Z!#?:1\!#?:7u!#?:Y!#cM3!#v%f@!#v%/S5v!#v+C3^Q!#ai,!#uy;1MQ!#rS%!#Eh&!#a5$5w!#v9'5x!#AGXS5y!#AJ/3O2O6Q!#D2/!wi%5tQ!w4\!#CH+>!#CH&!t|Y!ty0!#b`=2cQ58Q5q!{R$!zs&cO2S5zO4Q5pO3eQ3lg01PSS5{!~Q&3S5|g01Q?S5}!~d'!t-55|Q!sk&!#bK$!#C&%5d!#4qJ5h!#?,'!#4dT!#`R<!#`L-=!#?T0!s5/4Q!#`P$!#?g$!#`>460!s95!#Lo$AQ6!#Lj$62g01RfQ5{!#BD%!#`I-!sf$!#`I,KQ18O1S63!#Bg,!#`l0!sd+42O2O3O4S64!#BwH!vp+k!vp:S65!#>]+!#>L'5jO2S66Q5Y!#RT&!w4&!#C;2=Q!#Bv/67!#993!#Bv/62O2S68!#Bv15MO2Q68O3dS69!#Bv/62!#Bv'6:!#Bv86!#X#'6;!#Bv-!sa$6;!sa$<Q!#Wu&!#BvKRQ!#V-%Q4=Q4P!#@%57Q4;!#@j$6=!#Bl8U!#Bl/MO4S6>O4Q4{!so1C!#AP'6?Q!#Vz+oQ4H!#AP$6@!#VzFV!t[&A!#Dn45TQ4y!#D>$6B!#D>5!sj+!#?#,^O!wr$C!u{%5^Q!#f-$!#C?'!#ea%fXO2S6D!#X#%S6!t2$FO4fAQ67f@Q1ef?!#BD6!#Vu,5{Q3wQ5XO3Q5hO4Q5l!#Vu/SRS6GQ3IQ3;Q3=Q!#}n+!#kD4=Q2i!}H'H!}S,IO1S6JQ!#~=$6J!}X%KO2S6L!#WD03x!#?S'!#Uu$3x!yi%!s1$!sE$e!#DO-g01U:S6MQ5>Q3IO1Q!#qW%AQ6KO3S6NO3O3S6Og01UfS6PQ3IQ6K!#R#,6OQ3x!#R#2^f]f\Q1[!#R-$!#Dg'XfV!#DiP!#R#2!s+5R!zv05bf[!#@A%!#33'!{b,6>O4S6Q!z|,6?!sd02cfZQ3Ff[!#J^,6RO2S6SO2S6TO2S6UQ!{1,!y;;!#RgE4!s2E6I!#7D-VO!#7W3W!s95X!#7j&X!y8%Yg01WN!#7L,=!$Z[%S6Z!#7t,W!#7Q/!sA0V!sA&!x|%[!#7Y5!vo/!}C3H!~/&\!#SS'!v_7!#782!#7;$KO1S6]!uT+2S6^!}C4!#7@0YO2S6_!#7@167O2Q6_O3dS6`!#7@0Y!#7@+a!#7@9[!#7@'b!#7@/YO1Q6!sa%c!#S8T@!zs3\!zs3SQ4?!#5<57!vf$!vq$d!#7W8V!#7W/<!#5$$eQ5_!wh9!#T^%S6f!#6q+!{x1[Q3Ff\!{x,O2S6gO2S6hO2S6i!sq&5T!x[$EO4S6j!#89=U!#:&46=Q5^!#9R%k!#9R5!up+!#8$,_O2S6lO2S6m!u6&nQ6C!#ZM%!#Vq'!#k_%f!y-$oQ4W!v+%pO4S6qO4fBQ6^fAQ1ef@!#8-56OQ3x!#7m/X:S6rQ6T!w1$3Q3<O1S6sQ3>Q6s!#I&+?!s4-!}<%tO2S6u!#gl8YaS6vQ6g!w#1w!#P@0Q6S!#gQ26v!$5M16xQ!s]+!#gA06v!sf$!sR/y!#O/'!#5+$zQ3QQ6Sg01ZAS6{fZQ6RQ3RfZ!#O//8O4S6|!#O/%!#Ng$S6}!#O/%\!#O/1^!sF&~!#O2170!#J|aff@!#J|nQ5r!#8?+Q!uU%6}Q70Q!#MI34!#go36vQ6z!vy071Q6y!#K?'[dS72Q6TQ5!y+%;Q6tO3S73O3S74g01\PS75Q6TQ6t!t'-74Q6y!#<B2_f^f]Q1[!#Z2$!#<B'YfW!#<DPOMS76!|k0!~~56\!~m+6iQ!~0%S77Q1eQ!|H;!$,NB4!#;/0!sG2=Q16!#:c%78!#:v379!s95:!#;1%7:!|s$7;g01^9Q72!#:d&!#KR,!sf$!#KR51KQ!t<$2O3Q6tO4S7<!#;#/!uh%!#4<5!#4B06w!#?S6!#4z%6p!v[%=fB!#KA5!#;#+S7>O2S7?!#4?3!#;&/7;O2S7@!#;&2^O2Q7@O3dS7A!#;&/7;!#;&'7B!#;&8!uj$O4O2S7C!#;&-!sa$7C!sa$D!#;&TW!#;&2]!#;&2BQ4o!#8>57!z9$7O4S7E!#;&8W!#;&/!#OF$6D!{#4!wR'!#:n0\Q3Ff]!}j1F!sp%!s`%=Q4HQ4M!#y{%7G!xq96f!#=;46dQ6C!#hc$7HO4!#<c;!#:h-`O2S7IO2S7J!uk&KQ6m!#<x%!#;i&!#jJ&fZO2S7LQ4E!tj%!ts$fCQ7?fBQ1efA!#Km6lQ72Q6hQ73O3Q6wf0O5!#3[%76Q!zU$!z34!~&:!}p+!#FQ7!s>5!s_-6HO1S7N!{Q'!$r{,S7P!~;3!s$3S7Q!~K'Q!~K%Rg01^eg01_Q!#F[/3<O1S7S!#}c-!t,$!#F[8!tU$!sA'3Q7SO1S7T!}V01=Q!u+'!tX%UQ3?Q7TQ7U!tX%VO4S7W!#3<%!vl$2N!#>l$`CS7XQ1;!#N5&S7YQ1c!#Fk6!#Fn$J!ui1!xY$[n010!s#$20000S7\!~}BRO2S7]!~}27?O2Q7]!~$$^!~}1R!~},_!~}:W!~}+`!~}0RO1Q7`!sa$ag01a0S7bQ!#3#4!|O;!{t7Q6vQ7F!}R/!#G75!|i'!{d'f0!{c;R!wR%Q7Yg01bVS7cQ1;Q7?Q3nQ7T!s2$VO3O3S7dQ!sB+!tW%45!xM%e!wG-101Q7\g01c;S7fQ7YQ7>Q1bQ7ZQ45!y&$VQ!$ph%bO2S7g!s4&!x9%hO9O4Q7Y!tb$pQ2Nf0O2S7i!wS&7Yf0O3S7j!s3$j!#q:+cfbfaQ1[f`f_!#>5,]!$F/$fX!#>=J!$e|$!wN<!s+%<!#7[2`!#7[2{Q6dO4Q6o!x54B!#4n%k!#7[8Z!#7[/?O!$;j+[O2S7l!sv06\Q4rQ5T!#7e4_Q3Ff`!#7e0m!#7e,!t^,=!t^&nQ4HQ4G!#7v$!zJRm!zJ8ZQ6=!#9i447!zd$!tB$!$7y/fa!tu%pQ4P!tR$7L!tLDfcO2S7qO2S7r!tD&!sC-b!sw%s!#</$!#9]'!#;v&f]O2S7t!#;a%!|4$F!{q%f1Q1cQ!#3]4ufEQ1efD!#v5-i2h1KpB112hf1!zd+Q2OO3g01deS7vQ11!$2q&xO2S7w!#Kl%2Ng01eAS7xf0!{M%y!s^$S7!$Z'%!#L&+g01e^S7{!s6'!#K7/<O4S7!#K7&`!#Jo$7!#K7&`O2S7~!#K:/b!sI%80!#K:181!#K:X!$rx%!$jT31gFS82Q11Q!s+%26f!#sb'O4!s2/!$XDAg01gd!s?6!#sV4g01hHS83!#s[&!#xM$6O2S84Q3^Q84!#sf%g01hh!sy583O5O6!$X'+L!$VtB!s+$!$ur&7zf!$[]-!$u%+5wQ7wf<O!$dK$!#rMh6!z''x!y',!}<'S85!y`$Q!$p6%M!sR+f1!z$$86!sF&Tf2f1!$^P'87Q1T!sI%!sX,!sG$S88!zZ%89!sR%Q89Q1Tf3f!#y|'g01iL!sc%f1n20!|K'1!|L$!$_2&!s+%NS8:!tk&8!%2$$!vQ%NS8;!{\,!s-'f1O3S8<!#xB-!ua-=g01ilS8>!#8\+efdfcQ1[!#8c$!#8\&S8?f_!$'4$!#8cLOMS8@!#8bEG!#8b2b!$]c$8AO2S8!$Le&Q6DQ7nO4Q!#7p147Q4Z!#5l$8C!#8h8\!#8h'S8DO2Q5TO4O4S8EQ7t!sr06\!#9v&S8F!#8g2aQ3Ffb!v]/GO2S8H!#8j,7kQ4HQ4?O4S8I!#8\T8H!#8\65_Q7E!#7{57Q4!#7`$S8JQ7rQ4oO4S8K!#;<'\O2S8!#8WEeO2S8MO2S8N!#8W4dO2S8OO2S8P!#:2%!#=-&!#9y&f_O2S8Q!#9q%S8RO4O4fHQ1cfGQ1efF!#8A-!#6{/!vE$S!#6{%c!#6X%T!#6{%cO2S8U!#6{/e!$'@68V!#6lFp-0!$'1D8!$z4W3^!$z4,!#5T'!%-q82O6!#5lAWp-0Q8=f1!#5c,Wf0g01jKS8Wf9!#]0/!#5YLY!s^&hi2i1H!s1$i!s7%!tE$h!#<m+4bO3Q!#<h$!#<],Q7y!s@$!#<L2Q!#<G,!#<7$7}Q81!#]q2!#6r+85!t0%!#6]186!s=&Nf1!#5n+S8XQ1Nf0f1!#6T'88!sO$S8Y!#6K&YQ1Nf2f3!#6K,jh!#6KC!%;:&8Z!#6K&X!w3$R!s+$QS8[Q8<Q2[!#dN%8!%18$!#5|&ffefdQ1[fc!~p-3S8\f`!#tI$!#5~LOMS8]!#5|EP!#5|2c!#5|%^O2S8_!#5|'oQ7oO4Q8!#344{!#34%`!#5|8]!#5|,aO2!~M$O4S8b!~F&!t6$c!s|06\!#4L&S8d!#6-2b!#;u$e!#5v,8JQ4H!#4W%f!#5vUe!#5v6!#8f38CQ8PQ5TO4S8gO4!#832!t+7f!vh$hO2S8i!s|%8N!#KN$!#6t'!#K=&f`O2S8j!#K$%S8kO4O4fIQ7[fHQ1efG!$=p91Q2cQ80faO2S8l!yd,!xk58bQ!w-+8dQ5fQ!vKN6x!v66!u}'!t{GS8m!~]&8?Q8mg01kH!tv$!#=a3!#<--!#;u18?O2S8nO2Q!#;NW!$X3-2S8o!#;Q58K!{K%!#9f'7[!#9f3S8pg01ljS8q!t-$<g01mDS8r!s4%Q!s/0D!s%$MQ1H!#b]G!$J<15bff!}F&s!zY,8LQ8CO4Q8Q!uh36o!#<Z3!}@,`!}@-tO2!x5$!#=m'!yV$u!sv06\Q7LQ7k!sv3[fffe!#4M-vO2S8w!#R%45_!~y&xQ4H!{^$!w{Vv!}S77lQ8JO4Q!#3?147Q6!$b|%8y!}?0gO2S8zO2S8{!xZ$O4Q8j!tODfiO2S8|!#SG'!s@-!~3$}O2S8~!#5p$!zr,!#5_%fc!#5D'!yb$LQ7[fKQ1efJ!#^D-\Q3sfaf`f_f^Q8w!#84&Q8}Q8tQ8zQ3xfcf3f2f1Q8|!#8K<OO!t0-0!#AT0Mg01m^S90Q22g01o>S91O1fJf0!sD&20\S92Q1F!s:'G!w4%i2j2m'!}x$jO2i2k2a7!s4$kO2i2l2a6!s4$lO2i2m2a5!s4$mQ8BQ!|&'!{t`!$h115bfe!$Hg&93!xz<!xi1!{f,_!{f,94O2!xv:6\!#;3'!{\2efd!{\-95O2S96!#9{+`!{K$=!{KW95!{K8!}3&!yp,xQ8i!|V&!~[4!t%'8~!#3'%{!#7N$!#=H'!#L5&fb!#Kr'!zV$KQ7[fJQ1efI!zV4`!#wd%96!#?b&Q8zQ94Q8hQ3xfbQ9!zW&}!#?z<OO!t1-!zW3Q!zR$Q!zM$I!zM&Q!zH%I!zH0!zB'!z<'!z6%Q8o!z$1!ywS?!yw3d!#6m$97O2S98!wQ?!yz8^!yz-9O2!ws:6\!#<5'!yz2dfc!yz/:O2S9;!yz,CQ4H!x&+!yzR:!#;D/9<!#Ca;8`Q8N!{0&!#6`3!t+'8!#C}$Q8i!#<&%!#A]'JQ8uQ4o!yv+JQ7[fIQ1efH!yv4_!$;x%9;!#FX&Q8hQ99Q8MQ3xfaQ98Q9<f1Q8z!#Fq<OO!t2-!yw?H!yw1H!yw>Q3x!yo$!yf@!#B01!w7/8\O2S9=O2Q!#EhW!$3~09>!#B[Y!w+&!#JY%Q9=!#J\&Q8MQ8aQ8OQ3xf`Q8_Q9>!ui$h!#Jv<OO!t3-!w,?G!w,1G!w,6fFg022<S9?!vx&8p!tz&!#;E'n!#;1&Q8OQ8DQ7qQ3xf_Q8BQ8o!tz$M!#Lp<OO!#CA99@!t}4FfFO3S9A!u$,!s8&BQ1E!s5$O2S9CO2S9DO2Q1pQ4nQ9@O2Q9?Q9AQ9Dg022W!sv,!s@&BQ9Cg024<!sj&fE!{y'!}u'!#^U&!#^DVQ8pONeO4Q8lg025afbfaQ!#XE$8TQ!#WeL!%@Bn3]Q!%^x/3]!#f'HS9E!%\z&MQ3ff1O2Q3h!#f64S9Ff0Q1TfkQ1UO2fkfK!#f?/!#W^M!vISQ9EQ!tL'j!tL%jfD!tL~!tL0!wos2L!%CREQ!%CM$3bQ13!$N[$3S9G!$a4&9H!xW-9H!xWKI!xW+f1!%CP$!%VZ$!%C=$!%R51!xe+Jf0!#`>&cQ2dfk!#`d$9KfjO2S9LO2Q9LfE!wU[O5O6!#ea$80O2g027JS9M!s5&O6Q8Gg027lS9NfbO1O!%R0$!%c@$!#^+/n0112c01!#|b$f0O1!sP-cOBOBi2n3sfE!s7$nOB!s-1Q54g029VS9OfY!$bu/!z_G!y6X!%Im,3`!%H^C9P!y#$g!}]$!%H8%!%HW$!w{/S9Qf0fbfB!#b2\O6!v:4!#^b'!#>d$1[fWfV!#Aa+fT!%F+Pf;!%f<'!#6q$!sd'S!sf+TQ3:Q2VQ3E!$r?>f=Q1cf<Q1ef;!#;Z-ei2o2Rr!u4$oi2p2R!u@%p!vj$Z!s+$[!s+$\fPf0f4f3f1O9!sJ$i!sJ%i2q2Rc!s2$q!sV/i2r2MI!s2$r!s+$!#bY$!%lD$!#<O$!#Yk$4!s+$!#NS$!#Ng$!#N{$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$!tp%J!s+$K!s+$L!s+$M!s+$N!s+$OQ10Q1g!#dZ%!s%0<!s%g!%|$5Q1|fRO1O!%|#1Q2]!xp%Q!%|'/|fVO1O1S9RQ!%{{-_Q1IfV!#uL-!%|4$9S!%iBJ9R!%z~0Q1_!$LG-S9T!sA%S9U!t:&O1S9!tA$!%{rMq!u8&Q9V!s^'!sa+|!sa&9Ug02;9S9!|_$!uM&!%|K&!$XU$<O<!%|0&!%{}&9Sg02;]S9XfWO1!#7D%1IfW!v'%!#:KnJ!%w%DIQ!%ji'S9YO7S9Z!#:;+Z!#5/D[!ue$!%uB/0O2Q1Nf0!%oG&9\Q2U!#5>0]f0fRf5!#5>&i2s4cst!~R%s!#4z$!%kq/!#:\%QQ2gO2fPO2S9^O2Q1TQ9^!#;N&2lfQfP!zC3W!xm%_Q1Jf!%V9,S9`!zR2W!zR09`O3S9a!zRL_!s?/!z7%!tH&b!z7WWO1Q9b!z7>Q9WfW!u,+!z2'W!z2+9`Q9`!s?&9`O2O<f4O4Q9aQ9XfX!z5/X!uf$2mfT!v{$!#x<%T!$TJ1V!#x95!#D+H[Q!x\$Zf=!#:tY!x~'!%iw/Q!#A/$Q!#<4%g02<B!#Ik$!xo3X!wM%cQ1JfQ!xo/d!xo2X!xo1dO3S9e!xoLc!xo5!tH&f!xoWXO1Q9f!xoBX!u,+!xo'X!xo,dQ9d!xo'd!xo$5O4Q9eQ9XfY!xo/Y!xo'U!xo%38!xh0W!xhZp-0!#F0&!s%%tQ1uQ1vQ1!#zc${!uG'|Q1}O1S9gO1S9hO2S9i!sJ09gO2S9jQ20O3O3Q2!t|$!&1Z&!#5{'!$6U%5Q11f2O2S9kf!s;13O2S9lf3!$6h+S9mO4S9n!$#W`!%'b$!$6[$>O2S9o!#6M'p!&0mA!t$@g02=jS9q!uy$oQ2EO3Q2AQ2F!t,+r!t,DH!uFb4!|;+s!$&/&!$&#95O6S9tO7S9u!td[!t#96O6S9vQ9Y!$'S-!uNV3b!%lg09w!sz$O8!s$%!#;,@i2t4__x!#DP$ti2u4__x!#DX$u!s+$Wi2v4__p!sH%!{b5NQ1S!zU%x!#3z%2XQ1Jf!$7c-9yO3S9z!#5:+!zp${f5O2S9|Q1Mf7Q1Nf3!#<E%!sN&2ff4!#<^$4!s?&!}_/!s+2!#P#&t!s+$u!#P3$!s+$v!#P6%!#=Y%[!#6]$]!%oU$9}Q1IfbO1f]f[f8f9f=f>!#H@%!#7tZ2O5Q1Wg02>MS9~!#=v%!&#`$fRO2!#49$9dO2g02>j!#Zp$!#8%2YO1O1S:0Q1JfR!vh-:1!#8%1Y!#8%/:1O3S:2!#8%J:0!#8%4!tH&3!#8%VYO1Q:3!#8%AY!u,+!#8%&Y!#8%':1Q:!s?':!s;$f6O4S:4Q:2Q9XfZ!#8+-Z!v0%5Q2m!#=[%S:6!yw&V!#={1X!$766:7!#Y^M1!#8969j!#7v&~!#7kA!#72D!#6RD!#5mD!#4Q,9w!~]G!~U%!~M/!ue09xQ9zQ9|!}E&3!}9:!}38!#^V$^!|v%:8Q1IfcO1f^f\!|v$>O7!|t_Q!y&0:5Q:6Q!x>I!#`D':8f^f>!#[fY!tUm9}f]f;!tU~!tUBIQ!#_106~f]O2S:9O2Q:9!$L=1!thTO7!#4]&[!#5@$O3Q1[Q5b!#Hc&!#5x'!s6%fS!#5x&:1!|^%SQ1<Q39Q2WQ!&0h+!%Jz-3F!#[;,2O2S::!%JB1UQ!#5a%<Q3KQ!sE+!$xh03F!&9z+!sm%;!$xg'2WO2S:<Q3QfUQ3RfU!#7V2Z!#64$=Q1J!&@>-S:>!#7V1Z!#7V0>O3S:?!#7VK=!#7V4!tH&@!#7VV!yC$@!#7VAZ!u,+!#7V&Z!#7V+>Q:>!#7V&>O2O<f7O4Q:?Q9Xf[!#7S-[!#HY$nQ2p!$V}G2mf^!#|d$:A!#7z%^O2Q2x!#7z+!$_u&!#7z0Bg02@SS:Cf_!sf&D!sf&_O2S:E!si,5bfa!sI&F!sl3Gf3!&1;$:HQ2~f6!s3&IQ2vf9!s3&JQ3XQ5;i2w!&'s%!#>u$w!s+$!$UN-!$UHLwi2x!ss%2!%Kk$x!|Z02!$|b33FQ:<!zt/Q:;!$|_$Q3m!|A$oO3S:KQ3q!s4$!&+>-1<Q:KQ:;!$|J2!&L3/T!&L3Y3s!s[+!&L&'Q3y!$%Q2P!$%Q+:LQ3:Q3xfSQ2VQ!&L<-T!}M1MQ3w!%f,=O!&L?6Q4!%uI%!$+,E!#|n/f=!$7O02VO2S:!$Q4&D!%q5%!%yh'!$Uv&:LO2!%q3%Q!&$X2!#}v0:M!t/+OQ4@!t7+::!$;B+<Q4HQ49!$'hM2W!s|+>Q!%{f$!&&X'YQ4KQ!%zz$Q!%~'15[Q4:Q4RO4Q!%~o+M!%2d,!v4'!$#c&S:O!$'Z'<Q4]!&PV3Q4aQ4eQ4k!${{S:OQ!&$U'!%j}&!t|+P!$088Q!$jv/RO4S:PO4S:QQ!&#^@!z%+!#8P/!va2S:RQ5S!vd-H!vd$S:S!w]F!yI@:!yA:6AQ4Q!y'&!x,+<Q4r!x{+S:TO4f=Q4]!#n,4!${;,3mQ2V!%wp$::!%7,+Q4}Q2VQ!%w;7!%u[2WO!%w+0:UO2S:V!#<X1V!#<X+56Q!sE+!%v]?VO!%v]2:W!#<h+!|~$XQ3QfVQ3RfV!#<h2[!#;F$YQ1J!#3/-S:Z!#<h1[!#<h0ZO3S:[!#<hKY!#<h4!tH&\!#<hV[O1Q:\!#<hA[!u,+!#<h&[!#<h+ZQ:Z!#<h&ZO2O<f8O4Q:[Q9Xf\!#<h-\!uf$3SQ3T!#<hJ!#<$$Q!#;s-2d!#;s']!#^p1:C!#<y%Q7~!sW,8A!sM3HQ2~Q:IQ2vQ!#<&$!%9{&efE!#do/!#<0_!#;}G!%zR1:!%}x3Q:W!%OB1!%lk%2V!%lk'S:^Q5BQ2V!%z'0:^Q:W!#<B2!#z?-fU!#z9Y!#5t/!#5%,:!%Nv&3MO2Q:SO4S:_!#4@$!~};Q5HQ!%wsI:O!#:0&V!#5g'!#76+:PO4Q4SQ!t?25M!#4>3Q5OQ5PQ!%ukV9!%H%&!%tV&Q4=Q!&=$$!&/_DQ1_!#J>-S:`O2S:a!uB+!#77$S:bQ4FQ4JO4S:c!#7u%!&7]$5M!&7>3O!%r|=:!%r|+:V!%r|+Q5b!&]U&:d!~,$!$$K&!&GS-fV!&GMXS:e!vfIf!vf<!ulF!%r\/Q5gQ2V!z2%1!%rW>!#Yr&S:f!%rW7WQ3G!sF%g!s[0!$NR$:hO4S:i!#9^9!%rT?3H!~''hO4Q!sj+!$]z&3L!sk?W!%rT%!sb3!%rT:VQ3L!sW$!u9+W!%+]&4S:j!#:o'3MO2S:kQ3QQ3LQ5r!&M7+!#:x2\!#9V$lQ1J!#?~-S:m!#:x1\!#:x0mO3S:n!#:xKl!#:x4!tH&o!#:xV\O1Q:o!#:xA\!u,+!#:x&\!#:x+mQ:m!#:x&mO2O<f9O4S:pQ:nQ9Xf]!#:{-]!v0%qQ59Q!&5CI!%%t$fO2S:r!#:P/!%%j$!s?$s!#Ov2tQ:C!#;G'u!#P_%aO2S:v!#;9,^!s]3w!#;<5!%s|%!#;'/S:x!#;-e!%t6$!#Ac/!vT0!vEP:rQ:tQ:uQ!u;8!#=Q+C!#=Q~!#=Q+!%t^7:XQ:k!}'-:dO2S:yO4Q:j!#Rd%5{!#4S%3S:zQ5}!#4a&!s|5:zQ!sa&!%tT/:e!#6TD!#;f%f!#9J'!#6\TQ62Q!%q{J!t?+h!t?>!sR%:!$ox%Q:gO2Q!&Om,!tU%67!&K9469Q6:Q!%p2V[!%p2+!&7T4!sV6!#==3!&gd-:{O2S:|!#?Y1S:}Q4uQ!&Gd,!&8K$67!&En5!#=:&!%mr1:Q3HO3Q:fO4Q:i!#L|,6GQ:aQ!%ls2!#D`-1_Q:{Q!'0h+:~O2S;0O2S;1!#:@0Q:`!#6z&!#EK0!$79$y!#EB-!sb+!#M=61_!sq$!sW/S;2!#9E':aO2S;3Q3QQ:`Q3R!sS$!#9>0]O1O1S;4Q1J!#A?/;5!#9>1]!#9>/;5O3S;6!#9>J;4!#9>4!tH&7!#9>V]O1Q;7!#9>A]!u,+!#9>&]!#9>';5Q;5!s?&;5O2O<f:O4Q;6Q9Xf^!#9;-^!uf$!&'3L2m!#8Y&;8Q!#8O-2d!${0&;9!#8Y1;:Q:C!#9V&;;!#98%b!#cY-97!sZ3<!#6x5!$;LW!$:X,!$%p\!$'7$2DQ2EO3S;=O!'$,F;=!&1#1!#t@BQ11Q9\!$:}+1_!$#1/;>!$:{$;>!&1G%!vP+12Vf0fefH!#PZ~!#PZ;1_Q;3!~632!#PR2!%xi$:aO1Q!%x[%;?Q6PQ:a!%xV0;?Q;2!&KW>fW!&KQf!#7i78Q1<Q5!$zf'!#7q1S;@!#7t+:}!sU'nO2S;A!#7>EQ6YQ!%uP7!s~/!#8t7;1!#Q52!t?8^!&I@46`Q6aQ!%sbC!&-x-!s8&f!#<H'!&-{66^!&C}H!xd&|!xd+Q;1!#P#,:~Q1!&Cn9fX!&ChY;B!uTE!v~+!#O{%S;C!ueT!#Ox06rQ5nQ!%qT,!#Ox61_Q1_!'$L-!#<>,;DO2S;!'%'4Q6vQ5i!~e/FO2S;GQ3yO4S;H!#<j&g02AD!#Mh-!t$&!#;-+fWQ1SO2Q:~!%8I'!t\%SO2S;I!s6$!#DF071Q5e!t`/6yQ3wO4S;J!uu'S;K!#QN%XQ!s1'!t~$!ss46x!sb$Q!sb,!#P_%;H!#=i'5jO2S;LQ3QQ5iQ6{fYQ5WQ3RfY!#=p2_!#<N$MQ1J!'+=/;N!#=p1_!#=p0NO3S;O!#=pKM!#=p4!tH&P!#=pV_O1Q;P!#=pA!u,,!#=p&_!#=p+NQ;N!#=p&NO2O<f<O4S;QQ;OQ9Xf`!#=s-`!v0%R!%t6%!#=vI!#=]&SQ8U!#=v/!$~j$S;T!#=B2UQ:C!$x7&;V!#=v%dO2S;W!#P0,!#Pg2;X!#Ms=hfF!#:j~!%wU$!&2q'Q!v^0!vOP;SQ;UQ;VQ;XQ!#R$i4!#O_<6vQ;L!#f,-!~d$Q;HO3eQ;Ig02AgfXO1O6Q;Df0!$e1%i!%l'%5nQ73O3S;YQ75Q5n!%x{,!t9/;Y!#Pb&~O2!#4>8!%]f/Q3:O4!#PG/;B!#6~J!#:~%E!#O42!#7'GQ7;Q!%vh1!t?6w!ss,S;Z!#y9G;G!#>A5!&YK&5`O4!t^$7?!&C$47AQ7BQ!%u>$!#PP=!&4Z5t!&4I8!tz?u!tr&!&@2+!&?y&6E!tr$AQ7?!&>wH72Q5j!%r9$;E!yh$!#=<,9~Q5i!$U^%!#=D,!&<K-fY!&<EY!v7>5\!v%,S;[!v+9;C!uvT!#9t&!zj2!y2J!{k%!v1&!%iJ0!yB;S;\!yE7Q7RQ!%rQ'!sI$!%m}%!%rL'yO3S;]!%eA7;!#?x4Q7^Q7_Q7aQ!%pO7!v`;!uV;6S!uV3!w-=f0!y};!%pJ&;]Q7dQ!%on3;^Q7f!sC$!%oi37gQ!%oS%;]Q2NQ!%oI+!v>+wO3f0O3!t1$!sA2z!sA&!zl+a!%o_$[!zu%O3f[!%o\NfCfB!%o`G!&#Q05b!$71%!vd-!%nN%!%k4+n!#[R1!$'W%X!$'W/G!~o$!%p=2z!%u#+!si-2cf]Q3Ff^!#7L-S;_!sp%!s`$6dQ4H!&=-%O4!y/Q;_!uI3!&&`27EQ6m!&&09!s|+7p!sd%7J!&&>%!&%5'=Q7l!&%p'O4fDQ7ufCQ1efB!}}1!%mj0!xj+tO3S;`!%f>$!%X15x!#p4'4xO2S;aO2S;b!sU$!~x%f!%XF7!#EW1b!#D5$cQ1J!&Hw/;!$ax2b!#EW0dO3S;!$axK;!$ax5!tH&!$axWbO1Q;!$axBb!u,+!#EW&b!#EW+dQ;!$ax&;!$ax$?O4Q;eQ9Xfc!#ET-cO!$ax%_!$Ek%E!$Pe/a!#x_$;g!#DE0!#E|J!%NE$!#EB%f!$@m1h!#Eb%hO!$'53g!s^/!tO$i!$@e/!#7{&!s^1!#C_f2S;j!%nR6!#ur%z!}[%k!zu/;a!zu/!sX'f0O2S;l!zo0f\Q7{f\!zc3c!yA%mQ1J!&Gb-S;n!zc2c!zc1nO3S;o!zcLm!zc5!tH&p!zcWcO1Q;p!zcBc!u,+!zc'c!zc,nQ;n!zc'n!zc$@O4Q;oQ9Xfd!zc/d!uf$!%cS$!z8J!yX&!yN/2d!yN:C!zI&!z-&hO2S;q!z-0j!s^8!#d%s!'ODDQ!#b[$!'Na0f0fkfN!#NH~O2S;r!{}6f\O2S;s!{t%8:Q!%uL-f^f1O3S;!&nb-!$LQ$S!x`$!%%6$!%uA6f`O3S;u!%u;W;v!#>=2!%s`47K!%s`';w!#=&2a!}o%xO2!%^oV9~Q;x!#<g1!%^g>!%qO7!#Fx%2!%c/&:]f`!#IL-!uZA;wQ5f!u0Wf0!u/ig02B!#4c$!t&&O1S;yQ;yQ1_Q1J!&4G,2S;!&L~,S;{f_!#3/&<!|s&;yO2!#6-2f!#4d$|Q;z!#5w1f!#5w0zO3S;}!#5wK|!#5w4!t9&~!#5wVfO1Q;~!#5wAf!u,+!#5w&f!#5w+zQ;z!#5w&zO2O<fCO4S<0Q;}Q9Xfg!#5z-g!va$<1!%AVA2m!#<f&<2Q!#5<-2d!#5<7S<3Q:C!#67%S<4!#5z%iO2S<5!#5z/k!sd86!#5}/!#5wA!#q^>!#r;%F!$vL+!$rn&!#60D!y9+2!%#+,f0!#Es%Vf0fk!%?\%X!#5d,!#66R!#6&&8!t>$!|f';{O2Q6l!#>l%!#J^,1J!&:8-S<7!s3,O2S<!}Q%!%u:6faO3!%u1V!#3;3b!%WN26f!~R+!#5l0Q;9fbO2S<9!tk%:!%TOT9~Q<9!y\&;!#3j+!%TJ9S<<O4fIQ1c!%p&:!$$U&1[Q8A!$e;%:sfaO2S<=!t6&>Q<7O3S<!'f<$!vj0f0!vay!ur8!x\%a!x\/@!x\/!#6o2!v~0!v$Ddg02Be!#<6/<!&2@X<AQ<A!#<-D!uZ2<!%a#'!&Cv&!ur/<=O2S<B!#<;V<>!#:&[!xS&cQ8AQ!xu$f_Q<B!v1SfE!#9q2gO1O1S<C!yo$!#9q/g!#9q/!z6%D!#9qJ<C!#9q4!t9&E!#9qVgO1Q<E!#9qAg!u,+!#9q&g!#9q'<7Q<!'Z;$1Q<7O2O<fDO4S<FQ<DQ9Xfh!#9q-h!{9%GQ2mfd!#P?$<HQ;W!#PX/f!$z?6<I!#:G>!#9k&JQ!#9a-!%R$$!#9a5KQ:C!#:b%S<L!#:G%j!#Q'-5bfl!sa8M!#:D-!$xo/2!%3m29kf1Q9l!&C3C!$,LC2AQ2B!sx$s!$-/$<N!&4$3!%2:y=!#45'O!%/z&<PQ9tO!+<nP!u4$<N!u4$!$/e&!$}#b!|a%9TQ9yO!%bR${!%/K$HQ!+;@$JQ1J!+7e-!#6F,!+;T:!$}L5n!%\|$nflQ1IfsO1f;fN!#q?%!#>BeQ!|70<GQ<HQ!{R><JQ<KQ<LQ!zG8!%J2U!&;,ED!z'bL!%7>d!+7@%F!$6fG2F!%Kw/!z%L!yu+!#Q;+0O2Q1Mf2Q2TO2!%L/0Q1J!+B=,2S<Q!#Um$<Q!%6`8!+BO0!t0+lO2flf=fOO4!yikg02DGS<R!$<Q%g02DhS<S!|?&2fQ1SO3S<TO!|R&fcQ1_Q9~Q2fQ8^O2Q;9!|1,g02EAS<U!$#,%Q2s!%N,,d!#~d&<V!$:%$<V!#63/g02EhS<W!sM&Q1T!tM&!vj%!s4$;!vx$NQ;T!+Ou$!sa,FOS<X!$$4%Q<T!u6&8s!u6$!sL+G5S<Y!#au&!sL+2d!#Zv%fg!sR'Q5b!#ad'1Q;hQ11Q<Rf!#u_%!v>,g!v>&Z!v>+j!v>'g!#[$%gO2O2!#Lv%!s2$!t2+<U!s:&Q2u!vG,9K!us%9K!#:y/Q<W!%eA%!v&$g!v80gQ2dfl!#;j%[!yr&[!vB0Q<X!sH&Q<!+C<&5bfm!sy&!vD+Q<Y!s;'!sN+2dfn!s9$fn!v?/n!#xe'2dfo!s3'f5Q1pQ33Q!+:P%!uv&ueO!%mi%!%h9%!s>$f=Q3!|-$!%@0&8!uV$f8!y1&!#A_2w!#@L$\Q1Jfp!|_/]!#An1w!#An0]O3S<!+ErK<\!#An4!tH&_!#AnVwO1Q<_!#AnAw!u,+!#An&w!#An+]Q<]!#An&]O2O<fTO4Q<^Q9Xfx!#Ak-x!uf$!%4/F!u6,!%M]99h!#;O$!s<%x!s+$zQ9jO3!%N/3!#C1%`g02G!+Y@$2HDQ1!+38$!%=8%!%=<+!t?$g02Hm!%=e&i!%=n,~!sO$!t]+20Q<`!s`&!%=x-!%Ng3!#A~%m!%NN-f1Q9k!#B2E!#A0b7O2S<a!#9gG<aQ3^Q3b!#9g'!#;pC!s=8g02IY!u+U3bQ2AQ2@!tL'6!#BxH<OQ2A!#Xz$g02J=!sq'DO3Q<a!#C,,!#>5Y<P!tND3^Q!+;&,!#iR+`!%BMRQ!{_,MQ9xQ1Tf2!#3t&<TQ8W!#57%!#7u$3!#;5'f2O2f4!#7e,1MQ9{Q1Tf3!+:`&<bQ<b!#=a1!#Db7f0fBf{fCf9fHf[!#DO/^!#=X,!#=d:!#=R%i2y2H!%4^$yi2z2H!+Ie$zi2{2r!#\g${i2|2q!sJ%|i2}2H!+:x$}i2~2H!%D8$~i302H!tR$3!sP%zi312H4!s8$1i322r!s>$32i331q!s1$3i342H3!s2$4i352H2!s2$5i362H!tK$3!uM%!&U<$if>OUQ4n!#\d-Q8^Q<;Q<@!#\gVf0ON!#6e%ii373ms'pB0137O6Q;uf=O6Q7I!$:d,2cf`Q:]O2Q9M!s0&O6Q3F!#Y60cQ9Nfa!%yN:!&XZ3;`!&XZ:;b!&XZ8!#xU,;k!sc/!#x=-;l!sc0f\Q!#p5,;s!s]%8ZQ8[Q;tQ1N!$'s-Q!&f$-d!&V{$[!$/#$O3f^!#WPR!$-vGY!#YV/:!'-H%7!&bw68J!$-o8[!$-o/oO4O!&WF36n!&uL'!#pk1`Q<cO2S<dO!$-c+7!'Tf$P!$-cV<!#EY$!u=,!&yh37kQ7s!&y8&!&h<2!s|'8P!$-c%!$1l%!$/3'7nQ8c!&x]'O4fGQ7[fFQ1efE!#_n-Q!#kZ/!#kKC<2Q<3Q<4Q!#j=0!%deA!%SR-<`!%d?D!%d5-!#<V$f3Q9l!v$$!%c}kOO2S<e!#PZJ!#lOD<e!%cu4!s}`!%u?%E!srJ!%Uw-v!%aXH!#:R-!#Q%%B!%a@6!%V&$1N!#Po-!#Gv+4O2f6O2f8!#:57!#Ww=!s+$vf0Q8WQ1TfmQ1UO2Q1IfrO1fmfkf:f;f<fM!%`C/!#oH`!&hM%!s+$!#6r5!&1HBQ;Fg02J`!$X@,!$NZ9!$NN;8Q;:Q;;Q!$gh1!&m,B5v!'ou;2tf!'o]%!um-!v?[3!&0Z+Q;0g02KIQ:~!#M:2^!#Kp$fQ1J!$rx/<g!#M:1^!#M:0gO3S<h!#M:Kf!#M:4!tH&i!#M:V^O1Q<i!#M:A^!u,+!#M:&^!#M:+gQ<!'4\&<gO2O<f;O4Q<hQ9X!$X`$!#M:&_!#M:$m!+7b%!|8&[O!%cA0]!#T,/!#Cz%!#gq/!y\-!$~42v!yP$~Q1!$n4~!$n48g02M!v]$9GO2!$n>+;=!+[u&!$k2'3S<j!#KzHjQ3^Q!&>n'!$nKPg02MSQ2kO!z5$;>!$c=,<k!#Wt$<k!&&P%!#4A-f0fc!$Zg1!#3ea!&:$5:UQ9OfW!%'v9!%'j;AQ:BQ:DQ:G!#3-/9PQ9QQ!+\}&!u%z!#Cc'!&Mg$1[!#CK$O3fR!%V+Pf9!&;}'!#D;$!sd'Q!sf+R!%Uf'fTO!%+\&1_!%_Q-O2!%;f>f;Q1cf:Q1ef9!#@h-ei382E!yP$38i393RO'!s3$!#9D$o!s+$!&<M-!&;{/!s+$!&;u~!&;u~!&;u'i3:2I!sV$3!tX%Pf0O!u-%Po").
Qed.

(* [comment removed for export] *)
Definition ncl (w0 : word) (nc : arr) : list word := upd (av16 nc 16) 0 w0.
Lemma ncl_length : forall w0 nc, length (ncl w0 nc) = 16%nat.
Proof. intros. unfold ncl. rewrite upd_length, av16_length. reflexivity. Qed.
Lemma ncl_zlength : forall w0 nc, Z.of_nat (length (u16s (ncl w0 nc))) = 32.
Proof. intros. rewrite u16s_length, ncl_length. reflexivity. Qed.
Lemma ncl_nth : forall w0 nc i, 1 <= i < 16 -> nth_error (ncl w0 nc) (Z.to_nat i) = Some (wz (arr_get nc i)).
Proof. intros w0 nc i Hi. unfold ncl. rewrite nth_error_upd_other by lia. apply av16_nth. lia. Qed.
Lemma upd_comm : forall {X} (l : list X) i j (x y : X), i <> j -> upd (upd l i x) j y = upd (upd l j y) i x.
Proof. intros X l. induction l as [|h l IH]; intros [|i] [|j] x y H; cbn [upd]; try reflexivity; [lia|]. f_equal. apply IH. lia. Qed.
Lemma ncl_write : forall m A w0 nc i (w : word) v,
  u8arr psegs m A (u16s (ncl w0 nc)) -> 1 <= i < 16 -> arr_len nc = 16 -> le2 w = le2 (wz v) ->
  u8arr psegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (u16s (ncl w0 (arr_set nc i v))).
Proof.
  intros m A w0 nc i w v ARR Hi Hn E.
  assert (EQ : u16s (ncl w0 (arr_set nc i v)) = u16s (upd (ncl w0 nc) (Z.to_nat i) w)).
  { unfold ncl. rewrite <- av16_upd by lia. rewrite (upd_comm (av16 nc 16) (Z.to_nat i) 0%nat) by lia. apply u16s_upd_le2. symmetry. exact E. }
  rewrite EQ. apply (u16arr_write psegs); [exact ARR|]. rewrite ncl_length. lia.
Qed.

(* [comment removed for export] *)
Ltac nc_store ARR w0 nc A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (ncl w0 nc) idx (wa (A + 2 * idx)) ARR ltac:(rewrite ncl_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (ncl_write m0 A w0 nc idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "LNC" in pose proof (ncl_zlength w0 (arr_set nc idx v)) as LN;
      let LA := fresh "LNB" in pose proof (arr_len_set nc idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.

Notation Wgc T N sp := [(T%Z, (T + 4 * N)%Z); (bv_unsigned sp + 8, bv_unsigned sp + 40)] (only parsing).

(* [comment removed for export] *)
Definition gc_iter_post (T N n mc : Z) (w0 : word) (FC' DL nc' : arr)
    (ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a4 a5 a6 a7 pcx m',
    ms' = MS (gcR T (n + 1) (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (Wgc T N sp) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC' DL N)) /\ u8arr psegs m' (bv_unsigned sp + 8) (u16s (ncl w0 nc'))
    /\ ((pcx = 0x1c48c /\ n + 1 <= mc) \/ (pcx = 0x1c4d8 /\ n = mc)).

(* [comment removed for export] *)
Ltac gc_latch MU WM ARR NCA :=
  let K3 := fresh "K3" in
  zs2; zstep; br_cases K3;
  [ apply evt_done; unfold gc_iter_post, gcR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; right; split; [reflexivity| lia]
  | apply evt_done; unfold gc_iter_post, gcR; do 8 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; left; split; [reflexivity| lia] ].

Lemma gc_iter : forall (T N n mc : Z) (w0 : word) (FC DL nc : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m T (u16s (avct FC DL N)) -> u8arr psegs m (bv_unsigned sp + 8) (u16s (ncl w0 nc)) -> mem_inv psegs m ->
  0 < T -> T + 4 * N <= bv_unsigned sp -> bv_unsigned sp + 40 < 2^63 ->
  0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 <= n <= mc -> mc < N -> 0 <= arr_get DL n <= 15 -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  evt psegs (gc_iter_post T N n mc w0
               (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL
               (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1)))
               ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (gcR T n (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c48c) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ARR NCA MI RT0 SEP RSP RN LFC LDL LNC Rn Rmc Rl RNC.
  pose proof (munch_refl (Wgc T N sp) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  pose proof (u16arr_read psegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  unfold gcR. zs2. shl_norm. zs2. zs2. rewrite zx16_small by lia. zstep. br_cases K.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.eqb_eq _ 0) K).
    gc_latch MU WM ARR NCA.
  - rewrite (proj2 (Z.eqb_neq _ 0) K).
    set (len := arr_get DL n) in *.
    pose proof (RNC len ltac:(lia)) as Rc.
    pose proof (u16arr_read psegs m _ (ncl w0 nc) len _ (wa (bv_unsigned sp + 8 + len * 2)) NCA (ncl_nth w0 nc len ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDc.
    zs2. zs2. shl_norm. zs2. zs2. rewrite zx16_small by lia. zs2.
    nc_store NCA w0 nc (bv_unsigned sp + 8) len (wrap16 (arr_get nc len + 1)) ltac:(apply le2_wrap16; reflexivity).
    zs2.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (gc_brl (Z.to_nat (len - 1)) T n (mc + 1) (arr_get nc len) 0 len) end.
    1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ exact Rc. } 1:{ apply res_ok_0. lia. }
    rewrite <- bi_reverse_brl by lia.
    unfold gcR.
    ct_store_fc ARR FC DL N T n (wrap16 (bi_reverse (arr_get nc len) len)) ltac:(apply le2_wrap16; reflexivity).
    zs2.
    gc_latch MU WM ARR NCA.
Qed.

Lemma gc2_model' : forall s t FC DL HP HL HM DP BC OL SL MC f nc mc n R,
  R = gen_codes_loop2 (S f) (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n -> n <= mc ->
  R = gen_codes_loop2 f (bt_upd s t (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL HP HL HM DP BC OL SL MC) t
        (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) mc (n + 1).
Proof. intros until R. intros ER Hn. pose proof (gc2_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER Hn) as E. destruct (arr_get DL n =? 0); exact E. Qed.

(* [comment removed for export] *)
Definition gc_loop_post (s : deflate_state) (t : tree_id) (T N mc : Z) (w0 : word) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a4 a5 a6 a7 FC' nc' m',
    ms' = MS (gcR T (mc + 1) (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c4d8) fc None m' (seg_rom psegs)
    /\ munch (Wgc T N sp) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ u8arr psegs m' T (u16s (avct FC' DL N)) /\ u8arr psegs m' (bv_unsigned sp + 8) (u16s (ncl w0 nc'))
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N.

Lemma gc_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N n mc : Z) (w0 : word) (FC DL nc HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (m0 : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr psegs m T (u16s (avct FC DL N)) -> u8arr psegs m (bv_unsigned sp + 8) (u16s (ncl w0 nc)) -> mem_inv psegs m ->
  munch (Wgc T N sp) m0 m -> wmono psegs m0 m ->
  0 < T -> T + 4 * N <= bv_unsigned sp -> bv_unsigned sp + 40 < 2^63 ->
  0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  Z.of_nat f = mc + 1 - n -> 0 <= n <= mc -> mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  R = gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n ->
  evt psegs (gc_loop_post s t T N mc w0 DL HP HL HM DP BC OL SL MC R ra sp gp tp t2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (gcR T n (mc + 1) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x1c48c) fc None m (seg_rom psegs)).
Proof.
  induction f as [|f IH]; intros until m; intros ARR NCA MI MU WM RT0 SEP RSP RN LFC LDL LNC Ef Rn Rmc RDL RNC ER.
  { exfalso. lia. }
  pose proof (gc2_model' s t FC DL HP HL HM DP BC OL SL MC f nc mc n R ER ltac:(lia)) as ER'. clear ER.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  set (FC' := if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) in *.
  set (nc' := if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) in *.
  assert (LFC' : arr_len FC' = N) by (subst FC'; destruct (arr_get DL n =? 0); [exact LFC| rewrite arr_len_set; exact LFC]).
  assert (LNC' : arr_len nc' = 16) by (subst nc'; destruct (arr_get DL n =? 0); [exact LNC| rewrite arr_len_set; exact LNC]).
  assert (RNC' : forall k, 1 <= k <= 15 -> 0 <= arr_get nc' k < 65536).
  { intros k Hk. subst nc'. destruct (arr_get DL n =? 0); [apply RNC; exact Hk|].
    destruct (Z.eq_dec (arr_get DL n) k) as [<-|NE]; [rewrite arr_get_set_same by (pose proof (RDL n ltac:(lia)); lia); apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RNC; exact Hk]. }
  pose proof (avct_zlength FC' DL N ltac:(lia)) as LCT'. pose proof (ncl_zlength w0 nc') as LNCZ'.
  call (gc_iter T N n mc w0 FC DL nc).
  1:{ exact ARR. } 1:{ exact NCA. } 1:{ exact MI. } 1:{ exact RT0. } 1:{ exact SEP. } 1:{ exact RSP. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
  1:{ exact Rn. } 1:{ exact Rmc. } 1:{ apply RDL. lia. } 1:{ exact RNC. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - eapply (IH s t T N (n + 1) mc w0 FC' DL nc' HP HL HM DP BC OL SL MC R m0);
      [eassumption| eassumption| eassumption| exact MU| exact WM| exact RT0| exact SEP| exact RSP| exact RN| exact LFC'| exact LDL| exact LNC'| lia| lia| exact Rmc| exact RDL| exact RNC'| exact ER'].
  - rewrite gc2_out in ER' by lia. subst n.
    apply evt_done. unfold gc_loop_post. do 6 eexists. exists FC', nc'. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [exact ER'| exact LFC'].
Qed.
